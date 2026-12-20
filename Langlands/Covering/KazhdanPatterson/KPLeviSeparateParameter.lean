import Langlands.Covering.KazhdanPatterson.KPLeviIntegratedParameter
import Langlands.Covering.KazhdanPatterson.KPLeviSeparateCoefficients
import Langlands.TraceFormula.IsotypicTrace.RestrictAction

/-! # Proper Levi parameters from separate block conditions -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 30000
set_option maxRecDepth 8192
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Global GeneralLinear NumberField IsDedekindDomain KTheory
open Covering.GenuineAutomorphic GlobalClassFieldTheory.Reciprocity Langlands.Unramified
open Langlands.Analysis TraceFormula.IsotypicTrace
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

theorem IsCentralizerFactor.of_blocks {M : Type} [Group M] {k : ℕ}
    {G : Fin k → Type} [∀ i, Group (G i)] (α : (∀ i, G i) →* M)
    (hs : Function.Surjective (blockCentralizerProduct α))
    (i : Fin k) (j : G i →* M) (hj : ∀ g, α (Pi.mulSingle i g) = j g) :
    IsCentralizerFactor j := by
  intro m
  obtain ⟨⟨z,p⟩,rfl⟩ := hs m
  let t : ∀ i, G i := p * (Pi.mulSingle i (p i))⁻¹
  have ht : t i = 1 := by simp [t]
  refine ⟨z.val * α t, fun g => ?_, p i, ?_⟩
  · rw [← hj]
    refine Commute.mul_left (Subgroup.mem_centralizer_iff.mp z.property _ ⟨_,rfl⟩).symm
      (Commute.map ?_ α)
    change t * Pi.mulSingle i g = Pi.mulSingle i g * t
    ext l
    by_cases h : l = i
    · subst l; simp [ht]
    · simp [Pi.mulSingle_eq_of_ne h]
  · change z.val * α p = _
    rw [mul_assoc, ← hj, ← map_mul, show t * Pi.mulSingle i (p i) = p from inv_mul_cancel_right _ _]

theorem commute_of_blocks {M : Type} [Group M] {k : ℕ}
    {G : Fin k → Type} [∀ i, Group (G i)] (α : (∀ i, G i) →* M)
    (a : ∀ i, G i →* M) (ha : ∀ i g, α (Pi.mulSingle i g) = a i g)
    (i j : Fin k) (hij : i ≠ j) (g h) : Commute (a i g) (a j h) := by
  rw [← ha, ← ha]
  exact (Pi.mulSingle_commute (f := G) hij g h).map α

def IsIrreducibleAction {M E : Type} [Group M] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ρ : Representation ℂ M E) : Prop :=
  ∀ T : Submodule ℂ E, IsClosed (T : Set E) → (∀ m, ∀ y ∈ T, ρ m y ∈ T) → T = ⊥ ∨ T = ⊤

theorem BlockQuotientMeasure.restricted_irreducible {H : Type} [Group H]
    {Δ : Subgroup H} [MeasurableSpace (LeftCosetSpace Δ)] (D : BlockQuotientMeasure Δ)
    (W : Submodule ℂ (Lp ℂ 2 D.ν)) (σ : Representation ℂ H W)
    (he : ∀ g x, (σ g x).val = blockQuotientL2Action D.ν D.hν g x.val)
    (hi : IsIrreducibleSubrepresentation (blockQuotientL2Action D.ν D.hν) W) :
    IsIrreducibleAction σ := by
  have := hi.1.completeSpace_coe
  let ρ := blockQuotientL2Action D.ν D.hν
  let π := boundedAction ρ (fun g x => Lp.norm_compMeasurePreserving x (D.hν g))
  intro T ht hT
  apply restrictAction_irreducible π W hi.2.2.1 hi.2.2.2 T ht
  intro g x hx
  have h : restrictAction π W hi.2.2.1 g x = σ g x := Subtype.ext (he g x).symm
  exact h.symm ▸ hT g x hx

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r k : ℕ} {c : ℤ}
  (C : KPTraceCoverData hζ (r+1) c) (B : BlockShape (r+1))
local notation "P" => kpNumberFieldAdelicProjection C.datum
local notation "Λ" => C.coveredLeviAutomorphicSubgroup B

namespace KPTraceCoverData

theorem powerBlockFactor (h1 : KPMezoAssumptionOne n (r+1) c) (i : Fin B.length) :
    IsCentralizerFactor (C.powerBlockInclusion B i) :=
  .of_blocks (C.powerBlockProduct B) (C.surjective_enlargedPowerProduct B (Nat.succ_pos r) h1)
    i _ (C.powerBlockProduct_mulSingle B i)

theorem powerBlockCommute (i j : Fin B.length) (hij : i ≠ j) (g h) :
    Commute (C.powerBlockInclusion B i g) (C.powerBlockInclusion B j h) :=
  commute_of_blocks (C.powerBlockProduct B) (C.powerBlockInclusion B)
    (C.powerBlockProduct_mulSingle B) i j hij g h

namespace LeviSummand
variable {C B} {Q : C.LeviQuotientData B} (S : C.LeviSummand B Q)

theorem irreducible_action : IsIrreducibleAction S.action := by
  let := C.topology
  let := C.datum.adelicTopology
  let : MeasurableSpace (LeftCosetSpace Λ) := borel _
  exact BlockQuotientMeasure.restricted_irreducible (Δ := Λ) Q.2.2.val S.val S.action
    (fun _ _ => rfl) S.property.1

/-- Each block is tested on its own nonzero vector of the summand. -/
def HasSeparateCoefficients : Prop :=
  ∀ i, ∃ x : S.val, x ≠ 0 ∧ HasFiniteCyclicCoefficients (S.action.comp (C.powerBlockInclusion B i)) x

theorem cyclicLine_of_separate {V : Finset (Global.FinitePlace K)}
    {u : {v // v ∉ V} → Eigenvalues (r+1)} (h1 : KPMezoAssumptionOne n (r+1) c)
    (hl : S.Induces V u) (hf : S.HasSeparateCoefficients) : C.HasCyclicLeviLine B Q V u := by
  let := C.topology
  let := C.datum.adelicTopology
  let : MeasurableSpace (LeftCosetSpace Λ) := borel _
  have := S.completeSpace
  have := S.nontrivial
  obtain ⟨v,hv,hw⟩ := HasFiniteCyclicCoefficients.exists_simultaneous (ρ := S.action)
    (C.powerBlockInclusion B)
    S.norm_action S.irreducible_action (C.powerBlockFactor B h1) (C.powerBlockCommute B) hf
  refine ⟨S.val,S.property.1,S.property.2,hl,v.val,v.property,fun h => hv (Subtype.ext h),?_⟩
  intro i
  exact (hw i).map (fun g x => S.norm_action _ x)
    (fun g x => Lp.norm_compMeasurePreserving x (Q.2.2.val.hν (C.powerBlockInclusion B i g)))
    S.val.subtypeL (fun _ _ => rfl)

end LeviSummand
end KPTraceCoverData

/-- Proper Levi parameter using a possibly different vector for each block. -/
theorem KPLeviParameter.of_separateCoefficients [CompactSpace (AdeleQuotient K)]
    {C : KPTraceCoverData hζ (r+1) c}
    {l : Fin k → ℕ} {hs : ∑ i, (l i + 1) = r+1}
    {V : Finset (Global.FinitePlace K)} {u : {v // v ∉ V} → Eigenvalues (r+1)}
    (h1 : KPMezoAssumptionOne n (r+1) c) (hk : 1 < k)
    (e : ∀ w : Global.FinitePlace K, FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)
    (he : ∀ w, Continuous (e w) ∧ Continuous (e w).symm)
    (Q : C.LeviQuotientData (kpLeviShape l hs))
    (S : C.LeviSummand (kpLeviShape l hs) Q) (hl : S.Induces V u) (hf : S.HasSeparateCoefficients) :
    KPLeviParameter (V := V) (KPGenuineBlockSystem hζ c) u :=
  .of_cyclicLeviLine h1 hk e he Q (S.cyclicLine_of_separate h1 hl hf)

end Langlands.KazhdanPatterson
