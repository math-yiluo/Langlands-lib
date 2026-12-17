import Langlands.Covering.KazhdanPatterson.KPTraceArchBlockProjection
import Langlands.Covering.KazhdanPatterson.KPTraceBlockScale
import Langlands.Covering.KazhdanPatterson.KPTraceWeightFactor

/-! # Realizing archimedean block values along a splitting -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8192
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson.KPTraceCoverData
open _root_.MeasureTheory Langlands.Global NumberField
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Global.ArchimedeanGL
open Langlands.TraceFormula Langlands.TraceFormula.ArchimedeanUnitary
open Langlands.TraceFormula.IsotypicTrace Langlands.UnitaryOccurrence Langlands.Archimedean
open NormalizedTwoCocycle.Extension (inl)
open scoped Classical
attribute [local instance] trivialCoefficientAction
open private complexSection from Langlands.Covering.KazhdanPatterson.KPTraceInfiniteSection

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
local notation "D" => C.datum
local notation "B" => fun i => NormalizedTwoCocycle.Extension ((D).localCocycle i)
local notation "S" => kpArchimedeanPlaces K
local notation "P" => ∀ i : ↥(kpArchimedeanPlaces K), (B) i.val
local notation "Q" => KPAutomorphicQuotient D C.rationalLift
local notation "M" => InfiniteAdelicGL K (r+1)
local notation "T" => SmoothCompactKernel K (r+1)
local notation "G" => kpPureArchimedeanSubgroup D
local notation "p" => kpNumberFieldAdelicProjection D
local notation "q" => kpArchBlockProjection D

/-- In the totally complex case the section needs no additional arithmetic hypothesis. -/
theorem exists_complexBlockSection [IsTotallyComplex K] :
    letI := C.topology
    letI := (D).adelicTopology
    ∃ j : M →* (D).cocycle.Extension, Continuous j ∧
      ∀ a, p (j a) = AdelicGL.ofInfinite K (r+1) a := complexSection C

variable (j : InfiniteAdelicGL K (r+1) →* C.datum.cocycle.Extension)
  (hj : ∀ a, kpNumberFieldAdelicProjection C.datum (j a) = AdelicGL.ofInfinite K (r+1) a)

/-- Recover the linear test by cancelling the coefficient of the assembled block. -/
def ArchBlockPullback [Fintype ↥(kpArchimedeanPlaces K)] (F : ∀ i, B i → ℂ) (g : T) : Prop :=
  ∀ (y : P) (z : rootsOfUnity n K), (D).kpSecondBlock S y = inl (D).cocycle z * j (q y) →
    (∏ i : ↥(kpArchimedeanPlaces K), F i.val (y i)) * (C.ε.val z : ℂ) = g.val.val (q y)

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (R : C.datum.cocycle.Extension →* (E →L[ℂ] E))
  (hg : ∀ (z : rootsOfUnity n K) (x : E), R (inl C.datum.cocycle z) x = (C.ε.val z : ℂ) • x)
  (W : Submodule ℂ E) [CompleteSpace W]
local notation "π" => R.comp (G).subtype

include hj hg in
theorem exists_sectionFactor (hu : IsUnitaryRepresentation (R.comp j))
    (hW : IsIrreducibleInvariantSubspace π W) :
    ∃ τ : M →* (W →L[ℂ] W), IsIrreducibleUnitaryRepresentation (H := W) τ ∧
      ∀ a (x : W), (τ a x : E) = R (j a) x := by
  let k : M →* G := j.codRestrict (G) fun a => by
    change AdelicGL.finite K (r+1) (p (j a)) = 1
    rw [hj, AdelicGL.finite_ofInfinite]
  let τ := (restrictAction π W hW.2.2.1).comp k
  refine ⟨τ, ⟨⟨?_, ?_⟩, Submodule.nontrivial_iff_ne_bot.mpr hW.1, ?_⟩, fun _ _ => rfl⟩
  · exact (hu.1.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  · exact fun a x y => hu.2 a x.val y.val
  · intro U hU hi
    apply restrictAction_irreducible π W hW.2.2.1 hW.2.2.2 U hU
    intro b x hx
    let a := kpPureArchimedeanProjection D b
    have he : p (j a) = p b.val := (hj a).trans (ofInfinite_kpPureArchimedeanProjection D b)
    have hz := (kpNumberFieldAdelicProjection_eq_one_iff D (b.val * (j a)⁻¹)).mp
      (by rw [map_mul, map_inv, he, mul_inv_cancel])
    have heq : restrictAction π W hW.2.2.1 b x = (C.ε.val (b.val * (j a)⁻¹).left : ℂ) • τ a x := by
      apply Subtype.ext
      change R b.val x.val = _ • R (j a) x.val
      conv_lhs => rw [mul_inv_eq_iff_eq_mul.mp hz, map_mul, mul_apply_eq_comp, hg]
    rw [heq]
    exact U.smul_mem _ (hi _ x hx)

variable [CompleteSpace E] [Fintype ↥(kpArchimedeanPlaces K)]
  [MeasurableSpace (∀ i : ↥(kpArchimedeanPlaces K), (C.datum.localCocycle i.val).Extension)]
  [MeasurableSpace (InfiniteAdelicGL K (r+1))] [BorelSpace (InfiniteAdelicGL K (r+1))]

include hj hg in
theorem archBlockTrace_of_pullback (α : Measure (P))
    (τ : M →* (W →L[ℂ] W)) (hu : IsUnitaryRepresentation (H := W) τ)
    (hτ : ∀ a (x : W), (τ a x : E) = R (j a) x) (g : T) (Z : W →L[ℂ] W)
    (hZ : IsIntegratedOperator (H := W) (α.map q) τ g Z) (ht : IsTraceClass (E := W) Z) :
    letI := C.topology
    letI := C.group
    ∀ [BorelSpace (P)] [α.IsHaarMeasure] (F : ∀ i, B i → ℂ),
    (∀ i, Continuous (F i)) → C.ArchBlockPullback j F g →
    HasKPArchBlockTrace D R W S α F (operatorTrace (E := W) Z) := by
  let := C.topology
  have := C.group
  intro _ _ F hF h
  obtain ⟨_, hp, hm⟩ := kpArchBlockProjection_spec D C.levels C.proj
  have : (α.map q).IsHaarMeasure := hm α
  let b := fun y : P => ∏ i : ↥(kpArchimedeanPlaces K), F i.val (y i)
  have hc : Continuous b := continuous_finsetProd _ fun i _ => (hF i.val).comp (continuous_apply i)
  have hs : HasCompactSupport b := by
    apply (hp.isCompact_preimage g.property.isCompact).of_isClosed_subset isClosed_closure
    apply closure_minimal _ (isClosed_closure.preimage hp.continuous)
    intro y hy
    obtain ⟨z,hz⟩ := kpSecondBlock_eq_coefficient D j hj y
    apply subset_tsupport g.val.val
    change g.val.val (q y) ≠ 0
    rw [← h y z hz]
    exact mul_ne_zero hy (C.ε.val z).ne_zero
  refine ⟨hc.integrable_of_hasCompactSupport hs, Z, ht, ?_, rfl⟩
  intro w
  let f := fun a => g.val.val a • τ a w
  have hf : Continuous f := (Langlands.Global.ArchimedeanGL.continuous K (r+1) g.val).smul
    (hu.1.comp (continuous_id.prodMk continuous_const))
  have hi : Integrable f (α.map q) := hf.integrable_of_hasCompactSupport g.property.smul_right
  change W.subtypeL (Z w) = _
  rw [hZ w, ← W.subtypeL.integral_comp_comm hi]
  have hi' := (W.subtypeL.integrable_comp hi).aestronglyMeasurable
  rw [integral_map hp.continuous.measurable.aemeasurable hi']
  apply integral_congr_ae
  filter_upwards with y
  obtain ⟨z,hz⟩ := kpSecondBlock_eq_coefficient D j hj y
  change W.subtypeL (g.val.val (q y) • τ (q y) w) = b y • R ((D).kpSecondBlock S y) w.val
  rw [map_smul, Submodule.subtypeL_apply, hτ, hz, map_mul, mul_apply_eq_comp, hg, smul_smul,
    ← h y z hz]
end

/-- One infinite representation realizes all block traces for a fixed
splitting and a fixed genuine summand. -/
def RealizedArchBlockStatement : Prop :=
  ∀ [Fintype ↥(kpArchimedeanPlaces K)] [MeasurableSpace (P)] [MeasurableSpace M] [BorelSpace M],
  letI := C.topology
  letI := C.group
  letI := (D).adelicTopology
  ∀ [BorelSpace (P)] (α : Measure (P)) [α.IsHaarMeasure] (j : M →* (D).cocycle.Extension),
    Continuous j → (∀ a, p (j a) = AdelicGL.ofInfinite K (r+1) a) →
    ∀ {ν : Measure Q} (hν : IsKPQuotientRightInvariant D C.rationalLift ν) [IsFiniteMeasure ν]
      {X : Submodule ℂ (Lp ℂ 2 ν)} (hX : IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val X),
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (_ : CompleteSpace E)
      (τ : M →* (E →L[ℂ] E)) (Z : T → (E →L[ℂ] E)),
      IsIrreducibleUnitaryRepresentation τ ∧ ∀ g,
        IsIntegratedOperator (α.map q) τ g (Z g) ∧ IsTraceClass (Z g) ∧
        ∀ F : ∀ i, B i → ℂ, (∀ i, Continuous (F i)) → C.ArchBlockPullback j F g →
          C.ArchBlockValue α hν hX F (operatorTrace (Z g))

theorem realizedArchBlock : C.RealizedArchBlockStatement := by
  intro _ _ _ _
  let := C.topology
  have := C.group
  let := (D).adelicTopology
  intro _ α _ j hc hj ν hν hfin X hX
  have : CompleteSpace X := hX.2.1.completeSpace_coe
  let R := restrictAction (kpL2RightOperator ν hν) X hX.2.2.2.1
  have hg (z : rootsOfUnity n K) (x : X) : R (inl (D).cocycle z) x = (C.ε.val z : ℂ) • x :=
    Subtype.ext (hX.1 x.property z)
  have hu : IsUnitaryRepresentation (R.comp j) := kpInfiniteRestriction_unitary hν j (fun x =>
    (continuous_kpL2RightAction_orbit hν
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ C.s C.hs
        C.hcoeff C.hTor) C.levels C.proj (Nat.succ_ne_zero _) (fun a => Subtype.ext a.property) x).comp hc)
    X hX.2.2.2.1
  obtain ⟨W, hi, _, hlevel⟩ := kpGenuineArchimedeanFactor K n hζ r c C.hc C.ρ C.J C.hJ C.s C.hs C.hcoeff
    C.hTor C.levels C.proj ν hν hfin C.ε.val C.ε.property X hX
  have : CompleteSpace W := hi.2.1.completeSpace_coe
  obtain ⟨τ, hir, hτ⟩ := C.exists_sectionFactor j hj R hg W hu hi
  have : (α.map q).IsHaarMeasure := (kpArchBlockProjection_spec D C.levels C.proj).2.2 α
  choose Z hZ ht using archimedeanUnitaryTraceClass K (r+1) (α.map q) W τ hir
  refine ⟨W, inferInstance, inferInstance, inferInstance, τ, Z, hir, fun g => ⟨hZ g, ht g, ?_⟩⟩
  intro F hF h
  exact ⟨W,hi,hlevel,C.archBlockTrace_of_pullback j hj R hg W α τ hir.1 hτ g (Z g) (hZ g) (ht g) F hF h⟩

end Langlands.KazhdanPatterson.KPTraceCoverData
