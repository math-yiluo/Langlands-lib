import Langlands.Global.GeneralLinearResidualBlockSwapLocalIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Local fiber integrals in the adelic block-swap formula -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
open Langlands.GeneralLinear (twoBlockWeight)
open Langlands.Automorphic (CuspidalOperatorRealization CuspidalSpectralPresentation)
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.AdelicGroupPoints
open scoped CategoryTheory.MonObj ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u uQ

namespace Langlands.Global.GeneralLinearResidual

open CuspidalPairBoundaryNonvanishing (partialEulerFactor)
open CuspidalPairEisenstein (integralOutside)
open CuspidalPairEisenstein.OpenCellExhaustion
open RankinSelbergGlobal (rectangleMeasure)

variable {F : Type u} [Field F] [NumberField F] {r t : ℕ}

local notation "Mat" => Matrix (Fin (t + 1)) (Fin (r + 1)) (Adeles F)
local notation "LocalMat" v:max =>
  Matrix (Fin (t + 1)) (Fin (r + 1)) (FiniteCompletion F v)

private local instance : MeasurableSpace Mat := borel Mat
private local instance : BorelSpace Mat := ⟨rfl⟩

/-- Variation of an adelic block-matrix integrand at a single finite place,
with all other components held fixed. -/
def blockSwapLocalFiber (v : FinitePlace F) (f : Mat → ℂ) (Z : Mat) (X : LocalMat v) : ℂ :=
  f (localMatrix v X + Z)

set_option maxHeartbeats 600000 in
/-- Integrating in a local fiber can supply the one-place step of the adelic
exhaustion. The local integrand is constant on integral translation cosets,
and its integral multiplies the base value by `L`. -/
theorem setIntegral_integralOutside_cons_eq_mul_of_fiberIntegral
    (haar : Measure Mat) [haar.IsAddLeftInvariant]
    (A : Finset (FinitePlace F)) (v : FinitePlace F) (hv : v ∉ A)
    {f : Mat → ℂ} (hf : Integrable f haar) (L : ℂ)
    (hlocal : ∀ᵐ Z ∂haar.restrict (integralOutside F r t A),
      Integrable (blockSwapLocalFiber v f Z) (localBlockSwapMeasure r t v) ∧
      (∀ X Y : LocalMat v, (∀ i j, Y i j ∈ v.adicCompletionIntegers F) →
        blockSwapLocalFiber v f Z (X + Y) = blockSwapLocalFiber v f Z X) ∧
      (∫ X, blockSwapLocalFiber v f Z X ∂localBlockSwapMeasure r t v) = L * f Z) :
    ∫ Y in integralOutside F r t (Finset.cons v A hv), f Y ∂haar =
      L * ∫ Y in integralOutside F r t A, f Y ∂haar := by
  let U := integralOutside F r t A
  let translate (y : LocalQuotient r t v) (Z : Mat) := localMatrix v (Quotient.out y) + Z
  have hpres (y : LocalQuotient r t v) :
      MeasurePreserving (translate y) (haar.restrict U) (haar.restrict (cell r t A v y)) :=
    (measurePreserving_add_left haar _).restrict_image_emb (measurableEmbedding_addLeft _) U
  have hmeas (y : LocalQuotient r t v) :
      AEStronglyMeasurable (f ∘ translate y) (haar.restrict U) :=
    (hf.integrableOn (s := cell r t A v y)).aestronglyMeasurable.comp_measurePreserving (hpres y)
  have hnorm (y : LocalQuotient r t v) :
      ∫⁻ Z in U, ‖(f ∘ translate y) Z‖ₑ ∂haar =
        ∫⁻ Z in cell r t A v y, ‖f Z‖ₑ ∂haar :=
    (hpres y).lintegral_comp_emb (measurableEmbedding_addLeft _) fun Z => ‖f Z‖ₑ
  have hcover := iUnion_cell r t A v hv
  have hfinite : (∑' y, ∫⁻ Z in U, ‖(f ∘ translate y) Z‖ₑ ∂haar) ≠ ∞ := by
    simp_rw [hnorm]
    rw [← lintegral_iUnion (measurableSet_cell A v) (pairwise_disjoint_cell r t A v hv), hcover]
    exact (hf.integrableOn (s := integralOutside F r t (Finset.cons v A hv))).hasFiniteIntegral.ne
  have hvalue : ∀ᵐ Z ∂haar.restrict U, (∑' y, (f ∘ translate y) Z) = L * f Z := by
    filter_upwards [hlocal] with Z hZ
    rcases hZ with ⟨hInt, hInv, hValue⟩
    exact (hasSum_localBlockSwapCosets v hInt hInv).tsum_eq.trans hValue
  calc
    ∫ Y in integralOutside F r t (Finset.cons v A hv), f Y ∂haar =
        ∑' y, ∫ Y in cell r t A v y, f Y ∂haar := by
      rw [← hcover]
      exact integral_iUnion (measurableSet_cell A v) (pairwise_disjoint_cell r t A v hv) hf.integrableOn
    _ = ∑' y, ∫ Z in U, (f ∘ translate y) Z ∂haar :=
      congrArg tsum (funext fun y => setIntegral_cell haar A v y f)
    _ = ∫ Z in U, (∑' y, (f ∘ translate y) Z) ∂haar := (integral_tsum hmeas hfinite).symm
    _ = L * ∫ Z in U, f Z ∂haar := by
      rw [← integral_const_mul]
      exact integral_congr_ae hvalue

variable [CompactSpace (AdeleQuotient F)] {n : ℕ}
  {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}
  (D : CuspidalSpectralPresentation.{u, uQ} T) (D' : CuspidalSpectralPresentation.{u, uQ} T')
  {S : Finset (FinitePlace F)} (hD : D.exceptional ⊆ S) (hD' : D'.exceptional ⊆ S)

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)
private local instance : IsAffine (GLG).X.left := isAffine_groupScheme (Fin n) (CommRingCat.of F)
private local instance : Smooth (GLG).X.hom := smoothStatement (Fin n) (CommRingCat.of F)

set_option maxHeartbeats 850000 in
/-- On a right half-plane, local fiber integral laws give the partial pair-factor
quotient in the adelic block-swap integral. -/
theorem intertwiningIntegral_blockSwap_eq_partialBlockSwapScalar_mul_of_fiberIntegrals
    (hab : (r + 1) + (t + 1) = n) (hba : (t + 1) + (r + 1) = n)
    {P U V : GroupScheme (Spec (CommRingCat.of F))}
    {p : P ⟶ GLG} (iU : U ⟶ P) (j : V ⟶ GLG)
    [IsAffine P.X.left] [IsClosedImmersion p.hom.hom.left]
    [IsAffine V.X.left] [IsClosedImmersion j.hom.hom.left]
    {K : Subgroup (AdelicGroupPoints F GLG)} (hK : IsIwasawaCompact p K)
    (hU : SubgroupFunctor.range (iU ≫ p) =
      blockUnipotent (Fin n) (CommRingCat.of F) (twoBlockWeight hab))
    (hV : SubgroupFunctor.range j =
      blockUnipotent (Fin n) (CommRingCat.of F) (twoBlockWeight hba)) :
    ∃ σ : ℝ, ∀ s : ℂ, σ < s.re →
      ∀ (φ : AdelicGroupPoints F GLG → ℂ) (lam : ComplexCharacterParameter F P)
        (g : AdelicGroupPoints F GLG),
        let f := blockSwapMatrixIntegrand hab hK hba φ lam g
        let haar := rectangleMeasure F (t + 1) (r + 1)
        Integrable f haar →
        (∀ (A : Finset (FinitePlace F)), S ⊆ A → ∀ v : {v : FinitePlace F // v ∉ S},
          v.1 ∉ A → ∀ᵐ Z ∂haar.restrict (integralOutside F r t A),
          Integrable (blockSwapLocalFiber v.1 f Z) (localBlockSwapMeasure r t v.1) ∧
          (∀ X Y : LocalMat v.1, (∀ i j, Y i j ∈ v.1.adicCompletionIntegers F) →
            blockSwapLocalFiber v.1 f Z (X + Y) = blockSwapLocalFiber v.1 f Z X) ∧
          (∫ X, blockSwapLocalFiber v.1 f Z X ∂localBlockSwapMeasure r t v.1) =
            (partialEulerFactor D D' hD hD' v s / partialEulerFactor D D' hD hD' v (s + 1)) * f Z) →
        hK.intertwiningIntegral iU j (blockSwapPoint (F := F) hab) φ lam g =
          partialBlockSwapScalar D D' hD hD' s * ∫ X in integralOutside F r t S, f X ∂haar := by
  obtain ⟨σ, hσ⟩ := hasProd_partialBlockSwapScalar D D' hD hD'
  refine ⟨σ, ?_⟩
  intro s hs φ lam g f haar hf hlocal
  rw [intertwiningIntegral_blockSwap_matrix hab iU j hK hba hU hV]
  let _ : haar.IsAddLeftInvariant := inferInstanceAs
    (rectangleMeasure F (t + 1) (r + 1)).IsAddLeftInvariant
  refine integral_eq_hasProd_mul_setIntegral haar S hf (hσ s hs) fun A hA v hv => ?_
  exact setIntegral_integralOutside_cons_eq_mul_of_fiberIntegral haar A v.1 hv hf _
    (hlocal A hA v hv)

end Langlands.Global.GeneralLinearResidual
