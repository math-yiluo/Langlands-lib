import Langlands.Covering.KazhdanPatterson.KPUniformPowerShift
import Langlands.Covering.KazhdanPatterson.KPTorsionPowerGerm

/-! # Simultaneous power transfer near a root of one -/


noncomputable section
namespace Langlands.KazhdanPatterson

open MeasureTheory QuotientIntegration Filter _root_.Topology HarmonicAnalysis UnitConjugation
open BaseChange (unitConjugationAlgEquiv)
open Module _root_.Polynomial
section AlgebraTransfer


variable {F A : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  [Ring A] [Algebra F A] [FiniteDimensional F A] [TopologicalSpace A] [IsModuleTopology F A]
  [IsTopologicalRing A] [MeasurableSpace Aˣ] [BorelSpace Aˣ] [IsSemisimpleRing A]

local notation "C(" F "," S ")" => Subalgebra.centralizer F {S}

section Slice
variable {S : A} [IsTopologicalRing (C(F, S))] [MeasurableSpace (C(F, S))ˣ]
  [BorelSpace (C(F, S))ˣ] {U : Set (C(F, S))}

set_option maxHeartbeats 1000000 in
private theorem uniform_slice [Nontrivial A]
    (hs : (_root_.Algebra.lmul F A S).IsSemisimple)
    (μA : Measure Aˣ) [μA.IsHaarMeasure] (μB : Measure (C(F, S))ˣ) [μB.IsHaarMeasure] :
    let s : C(F, S) := ⟨S, by simp [Subalgebra.mem_centralizer_iff]⟩
    ∃ V ∈ 𝓝 s, let P := fun g f => ∀ x ∈ V,
      (x.val ∈ regularSet F A ↔ x ∈ regularSet F (C(F, S))) ∧
      (x.val ∈ regularSet F A → KPOrbitalMatchVia (C(F, S)).val μA μB g f x x.val)
    (∀ g, ∃ f, P g f) ∧ (∀ f, ∃ g, P g f) := by
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  let : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  let : NormedRing A := BaseChange.finiteAlgebraNormedRing F A
  let : NormedAlgebra F A := BaseChange.finiteAlgebraNormedAlgebra F A
  obtain ⟨U, h⟩ := kpSemisimpleSlice_exists F S hs
  let B := C(F, S)
  let : T2Space F := LocalFieldTopology.t2Space F
  let : T2Space A := t2Space_of_finiteDimensional F A
  let : LocallyCompactSpace A := locallyCompactSpace_of_finiteDimensional F A
  let : SecondCountableTopology A := secondCountableTopology_of_finiteDimensional F A
  let : TotallyDisconnectedSpace F := LocalFieldTopology.totallyDisconnectedSpace F
  let : TotallyDisconnectedSpace A :=
    (finiteDimensionalCoordinates F A).toHomeomorph.isEmbedding.isTotallyDisconnected_range.mp
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  have hB : IsClosed (B : Set A) := Set.isClosed_centralizer {S}
  let : IsSemisimpleRing B := isSemisimpleRing_centralizer_of_isSemisimple hs
  let : IsModuleTopology F B := UnitConjugation.isModuleTopology_submodule B.toSubmodule
  let : LocallyCompactSpace B := hB.locallyCompactSpace
  let : SecondCountableTopology B := inferInstanceAs (SecondCountableTopology ↥(B : Set A))
  let : LocallyCompactSpace U := h.clopen.2.locallyCompactSpace
  have hValA := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := A)
  have hValB := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := B)
  let : LocallyCompactSpace Aˣ := hValA.locallyCompactSpace
  let : LocallyCompactSpace Bˣ := hValB.locallyCompactSpace
  let : SecondCountableTopology Aˣ := hValA.isEmbedding.secondCountableTopology
  let : SecondCountableTopology Bˣ := hValB.isEmbedding.secondCountableTopology
  let : TotallyDisconnectedSpace Aˣ := hValA.isEmbedding.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  let : μA.IsMulRightInvariant := unitGroupUnimodularity F A μA
  let : μA.IsInvInvariant := Langlands.isInvInvariant_of_isMulRightInvariant μA
  obtain ⟨c, hc, hδ⟩ := h.delta hs
  obtain ⟨ha, hb⟩ := kpPrincipalSliceMatch_both hB h.clopen h.saturation h.openMap h.invariant
    h.transport μA μB
  have hh := Filter.Eventually.and (show ∀ᶠ x in 𝓝 (⟨S, by simp [B, Subalgebra.mem_centralizer_iff]⟩ : B), x ∈ U from
    h.clopen.2.mem_nhds h.center) hδ
  refine ⟨_, hh, ?_⟩
  intro P
  have hP (g : SchwartzBruhat A) (f : SchwartzBruhat B) (hm : KPPrincipalSliceMatch U μA μB g f) :
      P g ((c : ℂ) • f) := by
    rintro x ⟨hx, hd⟩
    refine ⟨hd.1, fun hX => ?_⟩
    have ht : ∀ γ ∈ conjugationCentralizer x.val, (γ : A) ∈ B := fun γ hγ =>
      h.transport γ x x hx hx ((mem_conjugationCentralizer_iff_smul _ _).mp hγ)
    let E := sliceConjugationCentralizerEquiv B x ht
    refine ⟨E, fun _ => rfl, KPOrbitalMatchAt.of_compatible (hd.1.mp hX) ?_⟩
    intro _ _ _ _ μH _ _ μJ _ _ νA νB hp hA hB' hconvA hconvB
    let : LocallyCompactSpace (conjugationCentralizer x.val) :=
      (isClosed_conjugationCentralizer x.val).locallyCompactSpace
    let : SecondCountableTopology (conjugationCentralizer x.val) :=
      inferInstanceAs (SecondCountableTopology ↥(conjugationCentralizer x.val : Set Aˣ))
    have he : μH.map Subtype.val = μJ.map (fun t => Units.map B.val.toMonoidHom t.val) := by
      rw [← hp.map_eq, Measure.map_map measurable_subtype_coe hp.measurable]
      rfl
    have hi : orbitalDistribution x.val νA hconvA g = orbitalDistribution x νB hconvB f :=
      (hm.orbital h.clopen.2 x hx μH μJ νA νB hA hB' he hconvB).2
    rw [map_smul, hi, hd.2 hX, mul_smul]
    simp only [Complex.real_smul, smul_eq_mul]
  constructor
  · intro g
    obtain ⟨f, -, hf⟩ := ha g
    exact ⟨_, hP g f hf⟩
  · intro f
    obtain ⟨g, -, hg⟩ := hb ((c : ℂ)⁻¹ • f)
    have hne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    exact ⟨g, by simpa only [smul_inv_smul₀ hne] using hP g _ hg⟩

end Slice

/-- The two directions of slice matching work on the same neighborhood for all tests. -/
theorem kpUniformUnitSliceMatch [Nontrivial A] (s : Aˣ)
    [IsTopologicalRing (C(F, s.val))] [MeasurableSpace (C(F, s.val))ˣ]
    [BorelSpace (C(F, s.val))ˣ] (hs : (_root_.Algebra.lmul F A s.val).IsSemisimple)
    (μA : Measure Aˣ) [μA.IsHaarMeasure] (μB : Measure (C(F, s.val))ˣ) [μB.IsHaarMeasure] :
    ∃ V ∈ 𝓝 (0 : C(F, s.val)), let P := fun g f => ∀ x ∈ V,
      (kpUnitChart s x.val ∈ regularSet F A ↔ x ∈ regularSet F (C(F, s.val))) ∧
      (kpUnitChart s x.val ∈ regularSet F A →
        KPOrbitalMatchVia (C(F, s.val)).val μA μB g f x (kpUnitChart s x.val))
    (∀ g, ∃ f, P g f) ∧ (∀ f, ∃ g, P g f) := by
  let B := C(F, s.val)
  let t : Bˣ :=
    { val := ⟨s.val, by simp [B, Subalgebra.mem_centralizer_iff]⟩
      inv := ⟨↑s⁻¹, by simp [B, Subalgebra.mem_centralizer_iff]⟩
      val_inv := Subtype.ext (Units.mul_inv s)
      inv_val := Subtype.ext (Units.inv_mul s) }
  have hz (x : B) : Commute t.val x :=
    Subtype.ext ((Subalgebra.mem_centralizer_iff F).mp x.property s.val (Set.mem_singleton _))
  have hB : B.toSubmodule ∈ (_root_.Algebra.lmul F A s.val).invtSubmodule :=
    fun _ hx => B.mul_mem t.val.property hx
  have ht : (_root_.Algebra.lmul F B t.val).IsSemisimple := hs.restrict hB
  let : T2Space F := LocalFieldTopology.t2Space F
  let : IsModuleTopology F B := UnitConjugation.isModuleTopology_submodule B.toSubmodule
  let : IsSemisimpleRing B := isSemisimpleRing_centralizer_of_isSemisimple hs
  have hlim : Tendsto (kpUnitChart t) (𝓝 0) (𝓝 t.val) := by
    simpa only [show kpUnitChart t 0 = t.val from by change t.val * (1 + 0) = _; simp] using
      (kpUnitChart t).continuous.tendsto 0
  obtain ⟨U, hU, ha, hb⟩ := uniform_slice hs μA μB
  refine ⟨(kpUnitChart t) ⁻¹' U, hlim hU, ?_⟩
  intro P
  let Q := fun g b => ∀ x ∈ U,
    (x.val ∈ regularSet F A ↔ x ∈ regularSet F B) ∧
    (x.val ∈ regularSet F A → KPOrbitalMatchVia B.val μA μB g b x x.val)
  let R := fun b f => ∀ x : B, (kpUnitChart t x ∈ regularSet F B ↔ x ∈ regularSet F B) ∧
    (x ∈ regularSet F B → KPOrbitalMatchVia (AlgHom.id F B) μB μB b f x (kpUnitChart t x))
  have hcomp (g b f) (hq : Q g b) (hr : R b f) : P g f := by
    intro x h
    have hx := hq (kpUnitChart t x) h
    exact ⟨hx.1.trans (hr x).1, fun hX => (hx.2 hX).trans
      ((hr x).2 ((hr x).1.mp (hx.1.mp hX)))⟩
  obtain ⟨hc, hd⟩ := kpCentralChartMatch F t hz ht μB
  constructor
  · intro g
    obtain ⟨b, hq⟩ := ha g
    obtain ⟨f, hr⟩ := hc b
    exact ⟨f, hcomp g b f hq hr⟩
  · intro f
    obtain ⟨b, hr⟩ := hd f
    obtain ⟨g, hq⟩ := hb b
    exact ⟨g, hcomp g b f hq hr⟩

omit [IsModuleTopology F A] [MeasurableSpace Aˣ] [BorelSpace Aˣ] [IsSemisimpleRing A]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem regular_inner_iff (u : Aˣ) (x : A) :
    conjugationHomeomorph u x ∈ regularSet F A ↔ x ∈ regularSet F A := by
  let i := unitConjugationAlgEquiv (F := F) u
  change i x ∈ regularSet F A ↔ _
  rw [mem_regularSet_iff, charpoly_adjointEndomorphism_algEquiv i x,
    lieAlgebraRank_algEquiv i, mem_regularSet_iff]

set_option maxHeartbeats 1200000 in
/-- Transfer over the full ambient neighborhood, simultaneously for all tests. -/
theorem kpUniformPowerGerm_of_descent [Nontrivial A] {n : ℕ} (hn : n ≠ 0) (s : Aˣ)
    (hs : (_root_.Algebra.lmul F A s.val).IsSemisimple)
    (h : KPEmbeddedDescent (C(F, (s ^ n).val)) (C(F, s.val)))
    (μ : Measure Aˣ) [μ.IsHaarMeasure] :
    ∃ T : SchwartzBruhat A → SchwartzBruhat A, ∀ᶠ x in 𝓝 s.val, ∀ g,
      x ^ n ∈ regularSet F A → x ∈ regularSet F A ∧
        KPOrbitalMatchVia (AlgHom.id F A) μ μ g (T g) x (x ^ n) := by
  let t := s ^ n
  let R := C(F, s.val)
  let T := C(F, t.val)
  let : T2Space F := LocalFieldTopology.t2Space F
  let : IsModuleTopology F R := UnitConjugation.isModuleTopology_submodule R.toSubmodule
  let : IsModuleTopology F T := UnitConjugation.isModuleTopology_submodule T.toSubmodule
  let : IsTopologicalRing R := IsModuleTopology.isTopologicalRing F R
  let : IsTopologicalRing T := IsModuleTopology.isTopologicalRing F T
  let : MeasurableSpace Rˣ := borel _
  let : BorelSpace Rˣ := ⟨rfl⟩
  let : MeasurableSpace Tˣ := borel _
  let : BorelSpace Tˣ := ⟨rfl⟩
  have ht : (_root_.Algebra.lmul F A t.val).IsSemisimple := by
    change (_root_.Algebra.lmul F A (s.val ^ n)).IsSemisimple
    rw [map_pow]
    exact hs.pow n
  obtain ⟨hr, hRT, hd⟩ := h
  let i : R →ₐ[F] T := Subalgebra.inclusion hRT
  let : LocallyCompactSpace T := locallyCompactSpace_of_finiteDimensional F T
  let : LocallyCompactSpace Tˣ :=
    (BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := T)).locallyCompactSpace
  let ν : Measure Tˣ := Measure.haar
  obtain ⟨U, hU, hu, -⟩ := kpUniformUnitSliceMatch t ht μ ν
  obtain ⟨ρ, hρ, H, ha⟩ := hd.uniformPowerShift hn ν
  obtain ⟨V, hV, -, hv⟩ := kpUniformUnitSliceMatch s hs μ ρ
  choose G hG using hu
  choose J hJ using hv
  let P (X : R) := i ((1 + X) ^ n - 1)
  have hi : Continuous i := IsModuleTopology.continuous_of_linearMap i.toLinearMap
  have hc : Continuous P := hi.comp (((continuous_const.add continuous_id).pow n).sub continuous_const)
  have hp : Tendsto P (𝓝 0) (𝓝 0) := by simpa [P] using hc.tendsto 0
  refine ⟨J ∘ H ∘ G, kpEventuallyOfSlice s hs ?_ ?_⟩
  · intro u z hz g hu
    have he : (conjugationHomeomorph u z) ^ n = conjugationHomeomorph u (z ^ n) :=
      (map_pow (unitConjugationAlgEquiv (F := F) u) z n).symm
    rw [he] at hu ⊢
    have hp := (regular_inner_iff u _).mp hu
    obtain ⟨hr, hm⟩ := hz g hp
    exact ⟨(regular_inner_iff u _).mpr hr, hm.conjugate hr hp u⟩
  filter_upwards [hp hU, ha, hV] with X hu' hP hv' g
  let b := G g
  let a := H b
  have hX := hG g (P X) hu'
  have hY := hJ a X hv'
  intro hreg
  have he : kpUnitChart t (P X).val = (kpUnitChart s X.val) ^ n := by
    have hz : Commute s.val X.val :=
      (Subalgebra.mem_centralizer_iff F).mp X.property s.val (Set.mem_singleton _)
    change s.val ^ n * (1 + ((1 + X.val) ^ n - 1)) = (s.val * (1 + X.val)) ^ n
    rw [add_comm 1 (_ - 1), sub_add_cancel, ((Commute.one_right _).add_right hz).mul_pow]
  rw [← he] at hreg ⊢
  obtain ⟨hx, hmatch⟩ := hP b (hX.1.mp hreg)
  have hz := hY.1.mpr hx
  have hP' : KPOrbitalMatchVia i ν ρ b a X (P X) := hmatch
  have htotal : KPOrbitalMatchVia R.val μ ρ g a X (kpUnitChart t (P X).val) :=
    (hX.2 hreg).trans hP'
  exact ⟨hz, htotal.cancel (hY.2 hz) hz⟩

end AlgebraTransfer

namespace KPInvariantSection

open Set Filter _root_.Topology HarmonicAnalysis UnitConjugation
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

variable {A R : Type*} [CommGroup A] [Ring R] [TopologicalSpace R] [IsTopologicalRing R]
  {τ : CentralTwoCocycle Rˣ A} {D : LocalSplitData (projection τ)}
  (L : KPInvariantSection τ D)


theorem uniform_test [T2Space R] (hv : IsOpenEmbedding (Units.val : Rˣ → R))
    (y : τ.Extension)
    (hy : (projection τ y : R) ∈ L.domain) :
    let := D.topology
    ∃ T : SchwartzBruhat τ.Extension → SchwartzBruhat R,
      ∀ᶠ z in 𝓝 y, ∀ f, ∀ u : τ.Extension,
      T f (conjugationHomeomorph (projection τ u) (projection τ z : R)) = f (u * z * u⁻¹) := by
  let := D.topology
  let x : L.domain := ⟨_, hy⟩
  let k := y * (L.lift x)⁻¹
  have hk : projection τ k = 1 := by
    dsimp only [k]
    rw [map_mul, map_inv, show projection τ (L.lift x) = projection τ y
      from Units.ext (L.projects x), mul_inv_cancel]
  let S := L.translate k hk
  have hS : IsOpenEmbedding S.lift := by
    apply D.isLocalHomeomorph_projection.isOpenEmbedding_of_comp _ S.continuous
    apply hv.isLocalHomeomorph.isOpenEmbedding_of_comp _ (D.continuous_projection.comp S.continuous)
    rw [show (Units.val : Rˣ → R) ∘ (projection τ ∘ S.lift) = Subtype.val from funext S.projects]
    exact S.clopen.2.isOpenEmbedding_subtypeVal
  have hym : y ∈ range S.lift := ⟨x, inv_mul_cancel_right y (L.lift x)⟩
  refine ⟨S.test, ?_⟩
  filter_upwards [hS.isOpen_range.mem_nhds hym] with z hz
  obtain ⟨a, rfl⟩ := hz
  intro f u
  rw [S.projects, ← S.conjugate]
  exact S.test_apply f ⟨_, S.stable _ _ a.property⟩

end KPInvariantSection

attribute [local instance] trivialCoefficientAction

open NormalizedTwoCocycle.Extension (projection)
open _root_.Algebra

/-- A common neighborhood of a root of one suffices for all covering tests. -/
def KPUniformTorsionGermStatement : Prop :=
  ∀ {F R A : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Ring R] [Algebra F R] [FiniteDimensional F R]
    [TopologicalSpace R] [IsModuleTopology F R] [IsTopologicalRing R] [Nontrivial R]
    [IsSemisimpleRing R] [MeasurableSpace Rˣ] [BorelSpace Rˣ] [CommGroup A]
    {τ : CentralTwoCocycle Rˣ A} (D : LocalSplitData (projection τ))
    {n : ℕ} {ζ : F}, IsPrimitiveRoot ζ n → (n : F) ≠ 0 →
    (∀ a : A, a ^ n = 1) → ∀ s : Rˣ, s ^ n = 1 →
    letI := D.topology
    ∀ (μ : Measure Rˣ) [μ.IsHaarMeasure] (p : Rˣ → τ.Extension),
    (∀ z, projection τ (p z) = z ^ n) →
    (∃ y, projection τ y = 1 ∧ Tendsto p (𝓝[{z : Rˣ | z.val ^ n ∈ regularSet F R}] s) (𝓝 y)) →
    ∃ T : SchwartzBruhat τ.Extension → SchwartzBruhat R,
      ∀ᶠ x in 𝓝 s.val, ∀ φ, KPCoverPowerMatch F (D := D) n p μ φ x (T φ)

set_option maxHeartbeats 800000 in
theorem kpUniformTorsionGerm : KPUniformTorsionGermStatement := by
  intro F R A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ τ D n ζ hζ hn hA s hs
  let := D.topology
  let : T2Space F := LocalFieldTopology.t2Space F
  let : T2Space R := t2Space_of_finiteDimensional F R
  intro μ _ p hπ hp
  obtain ⟨y,hy,ht⟩ := hp
  have hs' : s.val ^ n = 1 := by rw [← Units.val_pow_eq_pow_val, hs, Units.val_one]
  have hS : (_root_.Algebra.lmul F R s.val).IsSemisimple := by
    apply End.isSemisimple_of_squarefree_aeval_eq_zero (separable_X_pow_sub_C 1 hn one_ne_zero).squarefree
    rw [map_sub, map_pow, aeval_X, aeval_C, ← map_pow, hs', map_one, map_one, sub_self]
  have : IsSemisimpleRing (Subalgebra.centralizer F ({s.val ^ n} : Set R)) := by
    apply isSemisimpleRing_centralizer_of_isSemisimple
    rw [map_pow]
    exact hS.pow n
  have hd := kpTorsionCentralizer_induction hζ hn hs' (KPEmbeddedDescent _)
    (KPEmbeddedDescent.refl _) (fun _ a ha h => h.step a ha)
  obtain ⟨L,hL⟩ := kpInvariantSection_one F τ D hn hA
  have hv := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := R)
  obtain ⟨G,hg⟩ := L.uniform_test hv y (by rwa [hy, Units.val_one])
  obtain ⟨T,hf⟩ := kpUniformPowerGerm_of_descent (by exact_mod_cast hn : n ≠ 0) s hS hd μ
  refine ⟨T ∘ G, ?_⟩
  have ha := eventually_nhdsWithin_iff.mp (ht.eventually hg)
  filter_upwards [hv.isOpenMap.image_mem_nhds (show _ ∈ 𝓝 s from ha), hf] with x hx hmatch
  obtain ⟨w,hw,rfl⟩ := hx
  intro φ z hz _ hreg
  obtain rfl : z = w := Units.ext hz
  refine ⟨G φ, ?_, (hmatch (G φ) hreg).2⟩
  have h := hw hreg φ
  rwa [hπ, Units.val_pow_eq_pow_val] at h

#check KPUniformTorsionGermStatement
end Langlands.KazhdanPatterson
