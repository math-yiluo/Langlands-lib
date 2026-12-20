import Langlands.Covering.KazhdanPatterson.KPLeviRootGroup

/-! # Proper Levi parameters from compact integrated action -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 60000
set_option maxRecDepth 8192
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory _root_.MeasureTheory.Measure Global GeneralLinear NumberField
open IsDedekindDomain Covering.GenuineAutomorphic Global.LeftCosetSpace KTheory
open GlobalClassFieldTheory.Reciprocity Langlands.Unramified
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

namespace BlockQuotientMeasure
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- Distinguishable left cosets admit disjoint neighborhoods. -/
theorem r1Space_leftCoset (Δ : Subgroup H) : R1Space (LeftCosetSpace Δ) := by
  constructor
  intro x y
  obtain ⟨a,rfl⟩ := mk_surjective Δ x
  obtain ⟨b,rfl⟩ := mk_surjective Δ y
  refine or_iff_not_imp_right.mpr fun h => specializes_iff_forall_open.mpr ?_
  intro s hs hb
  have hc : Continuous (fun t : H × H => LeftCosetSpace.mk Δ (t.2 * t.1⁻¹ * a)) :=
    (continuous_mk Δ).comp ((continuous_snd.mul continuous_fst.inv).mul_const a)
  obtain ⟨U,hU,V,hV,hsub⟩ := mem_nhds_prod_iff.mp ((hs.preimage hc).mem_nhds
    (show (a,b) ∈ _ from (show LeftCosetSpace.mk Δ (b * a⁻¹ * a) ∈ s by simpa)))
  have ho := (isOpenQuotientMap_mk Δ).isOpenMap
  have hd : ¬ Disjoint (LeftCosetSpace.mk Δ '' U) (LeftCosetSpace.mk Δ '' V) :=
    fun hd => h (Filter.disjoint_iff.mpr ⟨_,ho.image_mem_nhds hU,_,ho.image_mem_nhds hV,hd⟩)
  obtain ⟨_,⟨u,hu,rfl⟩,v,hv,he⟩ := Set.not_disjoint_iff.mp hd
  have hm : LeftCosetSpace.mk Δ (v * u⁻¹ * a) ∈ s := hsub (a := (u,v)) ⟨hu,hv⟩
  rwa [mk_subgroup_mul Δ ⟨_,(mk_eq_mk_iff Δ _ _).mp he.symm⟩] at hm

/-- Strong continuity for a finite invariant quotient measure. -/
theorem continuous_orbit_of_finite [LocallyCompactSpace H] [SecondCountableTopology H]
    {Δ : Subgroup H} [MeasurableSpace (LeftCosetSpace Δ)] [BorelSpace (LeftCosetSpace Δ)]
    (D : BlockQuotientMeasure Δ) (v : Lp ℂ 2 D.ν) :
    Continuous fun g => blockQuotientL2Action D.ν D.hν g v := by
  have := D.hfin
  have := r1Space_leftCoset Δ
  let t : C(H × LeftCosetSpace Δ, LeftCosetSpace Δ) := ⟨fun p => rightTranslate Δ p.1 p.2, by
    have h := isOpenQuotientMap_mk Δ
    rw [← (IsOpenQuotientMap.id.prodMap h).continuous_comp_iff]
    exact h.continuous.comp (continuous_snd.mul continuous_fst)⟩
  exact (continuous_const (y := v)).compMeasurePreservingLp t.curry.continuous D.hν (by norm_num)

theorem continuous_restriction [LocallyCompactSpace H] [SecondCountableTopology H]
    {Δ : Subgroup H} [MeasurableSpace (LeftCosetSpace Δ)] [BorelSpace (LeftCosetSpace Δ)]
    (D : BlockQuotientMeasure Δ) (W : Submodule ℂ (Lp ℂ 2 D.ν)) (ρ : Representation ℂ H W)
    (he : ∀ g x, (ρ g x).val = blockQuotientL2Action D.ν D.hν g x.val) (x : W) :
    Continuous fun g => ρ g x := by
  apply continuous_induced_rng.mpr
  exact (D.continuous_orbit_of_finite x.val).congr fun g => (he g x).symm

end BlockQuotientMeasure

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r k : ℕ} {c : ℤ}
  {C : KPTraceCoverData hζ (r+1) c} {B : BlockShape (r+1)}
local notation "P" => kpNumberFieldAdelicProjection C.datum
local notation "M" => coveredLevi P B
local notation "Λ" => C.coveredLeviAutomorphicSubgroup B

namespace KPTraceCoverData.LeviSummand
variable {Q : C.LeviQuotientData B} (S : C.LeviSummand B Q)

def IsContinuousAction : Prop :=
  letI := C.topology
  letI := C.datum.adelicTopology
  ∀ x : S.val, Continuous fun g => S.action g x

theorem continuous_action : S.IsContinuousAction := by
  let := C.topology
  let := C.group
  let := C.datum.adelicTopology
  let := C.datum.adelic_isTopologicalGroup C.levels
  have hl := (C.coveredLevi_topology B (Nat.succ_pos r)).2.1
  have hs := (C.coveredLevi_topology B (Nat.succ_pos r)).2.2
  let : MeasurableSpace (LeftCosetSpace Λ) := borel _
  have : BorelSpace (LeftCosetSpace Λ) := ⟨rfl⟩
  exact BlockQuotientMeasure.continuous_restriction (Δ := Λ) Q.2.2.val S.val S.action
    (fun _ _ => rfl)

theorem stronglyMeasurable_action (x : S.val) :
    letI := C.topology
    letI := C.datum.adelicTopology
    letI : MeasurableSpace M := borel _
    StronglyMeasurable fun g => S.action g x := by
  let := C.topology
  let := C.datum.adelicTopology
  let : MeasurableSpace M := borel _
  have : BorelSpace M := ⟨rfl⟩
  have hs := (C.coveredLevi_topology B (Nat.succ_pos r)).2.2
  have : SecondCountableTopologyEither M S.val := ⟨Or.inl hs⟩
  exact (S.continuous_action x).stronglyMeasurable

/-- The integrated representation on the summand takes continuous compactly
supported functions to compact operators for some Haar measure. -/
def HasCompactAction : Prop :=
  letI := C.topology
  letI := C.datum.adelicTopology
  letI : MeasurableSpace M := borel _
  letI := S.completeSpace
  ∃ μ : Measure M, IsHaarMeasure μ ∧
    HasCompactIntegratedAction S.action S.norm_action S.stronglyMeasurable_action μ

theorem compactBlockTest (h1 : KPMezoAssumptionOne n (r+1) c) (ht : S.HasCompactAction) :
    HasCompactBlockTest (fun i => S.action.comp (C.powerBlockInclusion B i)) := by
  let := C.topology
  let := C.datum.adelicTopology
  let : MeasurableSpace M := borel _
  have := S.completeSpace
  have := S.nontrivial
  obtain ⟨μ,hμ,hT⟩ := ht
  exact C.compactBlockTest_of_integrated B (Nat.succ_pos r) h1 hT S.continuous_action

end KPTraceCoverData.LeviSummand

/-- A genuine irreducible Levi summand with compact integrated action and
the specified local inductions yields a genuine proper Levi parameter. -/
theorem KPLeviParameter.of_integratedLevi [CompactSpace (AdeleQuotient K)]
    {l : Fin k → ℕ} {hs : ∑ i, (l i + 1) = r+1}
    {V : Finset (Global.FinitePlace K)} {u : {v // v ∉ V} → Eigenvalues (r+1)}
    (h1 : KPMezoAssumptionOne n (r+1) c) (hk : 1 < k)
    (e : ∀ w : Global.FinitePlace K, FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)
    (he : ∀ w, Continuous (e w) ∧ Continuous (e w).symm)
    (Q : C.LeviQuotientData (kpLeviShape l hs))
    (S : C.LeviSummand (kpLeviShape l hs) Q) (hl : S.Induces V u) (ht : S.HasCompactAction) :
    KPLeviParameter (V := V) (KPGenuineBlockSystem hζ c) u :=
  .of_compactLeviTest h1 hk e he Q S hl (S.compactBlockTest h1 ht)

end Langlands.KazhdanPatterson
