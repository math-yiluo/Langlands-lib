import Langlands.Global.GeneralLinearResidualBlockSwapSemilocalIntegral
import Langlands.Global.Factors.CuspidalPairEisensteinSemilocalNumeratorReduction
import Langlands.Global.RankinSelberg.DualExpansionRectMeasure

/-! # The block-swap intertwining integral as an archimedean integral of semilocal integrals

On a right half-plane of the line `s λ₁`, the standard block-swap intertwining integral of a
spherical cuspidal-pair section at a point integral outside a finite set `S` of finite places,
with measurable integrable kernel, is the partial pair Euler-product quotient times a nonzero
constant times the integral, over the archimedean `(t + 1) × (r + 1)` matrices, of the
semilocal integral at `S` based at the archimedean matrix. The semilocal integral at a matrix
integral at every finite place depends only on its archimedean component, because the kernel
is invariant under adding matrices with vanishing archimedean component, vanishing components
at `S` and integral components outside `S`. See the paired Markdown. -/

noncomputable section

open MeasureTheory NumberField
open scoped NNReal ENNReal
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
open Langlands.Global.AdelicGroupPoints

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u uQ

namespace Langlands.Global.GeneralLinearResidual

open CuspidalPairEisenstein CuspidalPairEisenstein.OpenCellExhaustion
open CuspidalPairEisenstein.Oneplace
open CuspidalPairEisenstein.ArchimedeanMeasure
  (archimedeanPart exists_setIntegral_comp_archimedeanPart)
open CuspidalPairEisensteinSemilocalNumerator
  (matrixComponent_archimedeanMatrix isOpen_integralOutside)
open CuspidalPairEisenstein.FiniteTranslation
  (mul_invariant_of_components infinite_openCellUnipotent comp_openCellUnipotent_mem)
open PrimitiveAdelicHeight (mem_standardCompact_iff)
open Automorphic (CuspidalOperatorRealization CuspidalSpectralPresentation)
open FiniteAdelicGL (localIntegral)
open RankinSelbergGlobal (rectangleMeasure)

variable {F : Type u} [Field F] [NumberField F] {r t : ℕ}

local notation "N" => r + t + 2
local notation "Mat" => Matrix (Fin (t + 1)) (Fin (r + 1)) (Adeles F)
local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)
local notation "MatInf" => Matrix (Fin (t + 1)) (Fin (r + 1)) (InfiniteAdeles F)
local notation "LocalMat" v:max =>
  Matrix (Fin (t + 1)) (Fin (r + 1)) (FiniteCompletion F v)

private local instance : MeasurableSpace Mat := borel Mat
private local instance : BorelSpace Mat := ⟨rfl⟩
private local instance : MeasurableSpace MatInf := borel MatInf
private local instance : BorelSpace MatInf := ⟨rfl⟩
private local instance (v : FinitePlace F) : MeasurableSpace (FiniteCompletion F v) := borel _
private local instance (v : FinitePlace F) : BorelSpace (FiniteCompletion F v) := ⟨rfl⟩
private local instance (v : FinitePlace F) : SecondCountableTopology (FiniteCompletion F v) :=
  finiteCompletion_secondCountableTopology F v
private local instance (v : FinitePlace F) : LocallyCompactSpace (FiniteCompletion F v) :=
  (isCompact_adicCompletionIntegers F v).locallyCompactSpace_of_mem_nhds_of_addGroup
    ((Valued.isOpen_valuationSubring _).mem_nhds (v.adicCompletionIntegers F).zero_mem)
private local instance (v : FinitePlace F) : SecondCountableTopology (LocalMat v) :=
  inferInstanceAs (SecondCountableTopology (Fin (t + 1) → Fin (r + 1) → FiniteCompletion F v))
private local instance (v : FinitePlace F) : LocallyCompactSpace (LocalMat v) :=
  inferInstanceAs (LocallyCompactSpace (Fin (t + 1) → Fin (r + 1) → FiniteCompletion F v))
private local instance (v : FinitePlace F) : SigmaFinite (localBlockSwapMeasure r t v) := by
  unfold localBlockSwapMeasure
  infer_instance

/-- The ordinary twisted kernel of a section spherical outside `S`, at a point integral outside
`S`, is invariant under adding an adelic matrix with vanishing archimedean component, vanishing
components at the places of `S` and integral components at every finite place outside `S`. -/
theorem blockSwapTwistedKernel_add_of_integral
    [CompactSpace (AdeleQuotient F)]
    {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}
    {φ : AdelicGL F N → ℂ} {S : Finset (FinitePlace F)}
    (hφ : IsSection T T' φ) (hsph : IsSphericalOutside F r t S φ) (s : ℂ)
    {g : AdelicGL F N} (hg : ∀ w ∉ S, comp F N w g ∈ localIntegral F N w)
    (Y : Mat) {Z : Mat} (hZ : ∀ i j, (Z i j).1 = 0)
    (hZS : ∀ v ∈ S, matrixComponent v Z = 0)
    (hint : ∀ v ∉ S, ∀ i j, matrixComponent v Z i j ∈ v.adicCompletionIntegers F) :
    blockSwapTwistedKernel φ s g (Y + Z) = blockSwapTwistedKernel φ s g Y := by
  obtain ⟨J, hJ⟩ := hφ.2.1
  set a := g⁻¹ * openCellUnipotent F r t Z * g with ha
  have hUS : ∀ v ∈ S, comp F N v (openCellUnipotent F r t Z) = 1 := by
    intro v hv
    rw [comp_openCellUnipotent, hZS v hv, Shahidi.intertwiningUnipotent_zero, map_one]
  have hinf : AdelicGL.infinite F N a = 1 := by
    rw [ha, map_mul, map_mul, map_inv, infinite_openCellUnipotent hZ, mul_one, inv_mul_cancel]
  have hcompS : ∀ v ∈ S, comp F N v a = 1 := by
    intro v hv
    rw [ha, map_mul, map_mul, map_inv, hUS v hv, mul_one, inv_mul_cancel]
  have hcomp : ∀ v, comp F N v a ∈ localIntegral F N v := by
    intro v
    by_cases hv : v ∈ S
    · rw [hcompS v hv]
      exact one_mem _
    · rw [ha, map_mul, map_mul, map_inv]
      exact mul_mem (mul_mem (inv_mem (hg v hv)) (comp_openCellUnipotent_mem (hint v hv)))
        (hg v hv)
  have hS1 : ∀ v ∈ S, FiniteAdelicGL.localInclusion F N v (comp F N v a) ∈ J := by
    intro v hv
    rw [hcompS v hv, map_one]
    exact J.one_mem
  have hK : a ∈ PrimitiveAdelicHeight.standardCompact F N :=
    (mem_standardCompact_iff F N a).2 ⟨by rw [hinf]; exact one_mem _,
      (FiniteAdelicGL.mem_standardIntegral_iff_local F N _).2 hcomp⟩
  have key : openCellWeyl F r t * openCellUnipotent F r t (Y + Z) * g =
      openCellWeyl F r t * openCellUnipotent F r t Y * g * a := by
    rw [openCellUnipotent_add, ha]
    group
  unfold blockSwapTwistedKernel Oneplace.twisted
  rw [key, heightPower_mul_compact s _ a hK,
    mul_invariant_of_components J hJ hsph hinf hcomp hS1]

/-- The archimedean component of every entry of `localMatricesHom r t S X` is `0`. -/
theorem fst_localMatricesHom (S : Finset (FinitePlace F)) (X : Π v : S, LocalMat v.1)
    (i : Fin (t + 1)) (j : Fin (r + 1)) : (localMatricesHom r t S X i j).1 = 0 := by
  change ((∑ v : S, localMatrix v.1 (X v) : Mat) i j).1 = 0
  rw [Matrix.sum_apply, Prod.fst_sum]
  exact Finset.sum_eq_zero fun v _ => rfl

/-- For a section spherical outside `S` and a point integral outside `S`, the semilocal integral
at `S` based at a matrix integral at every finite place equals the semilocal integral based at
the adelic matrix with the same archimedean component and component `0` at every finite
place. -/
theorem blockSwapSemilocalIntegral_eq_archimedeanMatrix
    [CompactSpace (AdeleQuotient F)]
    {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}
    {φ : AdelicGL F N → ℂ} {S : Finset (FinitePlace F)}
    (hφ : IsSection T T' φ) (hsph : IsSphericalOutside F r t S φ) (s : ℂ)
    {g : AdelicGL F N} (hg : ∀ w ∉ S, comp F N w g ∈ localIntegral F N w)
    {Z : Mat} (hZ : Z ∈ integralOutside F r t ∅) :
    blockSwapSemilocalIntegral r t S φ s g Z =
      blockSwapSemilocalIntegral r t S φ s g
        (archimedeanMatrix F r t (archimedeanPart F r t Z)) := by
  set A := archimedeanMatrix F r t (archimedeanPart F r t Z) with hA
  set ZS : Π v : S, LocalMat v.1 := fun v => matrixComponent v.1 Z with hZS
  set Z' := Z - A - localMatricesHom r t S ZS with hZ'
  have hZ'1 : ∀ i j, (Z' i j).1 = 0 := by
    intro i j
    change (Z i j).1 - (Z i j).1 - (localMatricesHom r t S ZS i j).1 = 0
    rw [fst_localMatricesHom, sub_self, sub_zero]
  have hZ'S : ∀ v ∈ S, matrixComponent v Z' = 0 := by
    intro v hv
    rw [hZ', matrixComponent_sub, matrixComponent_sub, hA, matrixComponent_archimedeanMatrix,
      matrixComponent_localMatricesHom, dite_eq_left hv, sub_zero, hZS, sub_self]
  have hZ'int : ∀ v ∉ S, ∀ i j, matrixComponent v Z' i j ∈ v.adicCompletionIntegers F := by
    intro v hv i j
    rw [hZ', matrixComponent_sub, matrixComponent_sub, hA, matrixComponent_archimedeanMatrix,
      matrixComponent_localMatricesHom, dite_eq_right hv, sub_zero, sub_zero]
    exact (mem_integralOutside_iff r t ∅ Z).1 hZ v (by simp) i j
  have hfun : (fun X => blockSwapTwistedKernel φ s g (localMatricesHom r t S X + Z)) =
      fun X => blockSwapTwistedKernel φ s g (localMatricesHom r t S (X + ZS) + A) := by
    funext X
    have hdecomp : localMatricesHom r t S X + Z = localMatricesHom r t S (X + ZS) + A + Z' := by
      rw [map_add, hZ']
      abel
    rw [hdecomp, blockSwapTwistedKernel_add_of_integral hφ hsph s hg _ hZ'1 hZ'S hZ'int]
  unfold blockSwapSemilocalIntegral
  rw [hfun]
  exact integral_add_right_eq_self
    (fun X => blockSwapTwistedKernel φ s g (localMatricesHom r t S X + A)) ZS

/-- There is a constant `κ ≠ 0` such that, for every function `G` on the archimedean matrices
that is almost everywhere strongly measurable for `archimedeanOpenCellHaar`, the integral of
`G (Y_∞)` over the adelic matrices integral at every finite place, for the rectangular Haar
measure, is `κ` times the integral of `G`. -/
theorem exists_setIntegral_integralOutside_comp_archimedeanPart
    [CompactSpace (AdeleQuotient F)] :
    ∃ κ : ℝ≥0, κ ≠ 0 ∧ ∀ G : MatInf → ℂ,
      AEStronglyMeasurable G (archimedeanOpenCellHaar F r t) →
      ∫ Y in integralOutside F r t ∅, G (archimedeanPart F r t Y)
          ∂rectangleMeasure F (t + 1) (r + 1) =
        (κ : ℂ) * ∫ X, G X ∂archimedeanOpenCellHaar F r t := by
  have h0 : (0 : Mat) ∈ integralOutside F r t ∅ :=
    (mem_integralOutside_iff r t ∅ 0).2 fun v _ i j => by simp [matrixComponent]
  have hRadd : ∀ (X : MatInf) (Y : Mat), Y ∈ integralOutside F r t ∅ →
      archimedeanMatrix F r t X + Y ∈ integralOutside F r t ∅ := by
    intro X Y hY
    rw [mem_integralOutside_iff] at hY ⊢
    intro v hv i j
    rw [CuspidalPairEisensteinSemilocalNumerator.matrixComponent_archimedeanMatrix_add]
    exact hY v hv i j
  have hRint : ∀ Y ∈ integralOutside F r t ∅, ∀ i j, (Y i j).2 ∈ integralFiniteAdeles F := by
    intro Y hY i j
    rw [mem_integralFiniteAdeles]
    intro v
    exact hY v (by simp) i j
  obtain ⟨κ, hκ, hG⟩ :=
    exists_setIntegral_comp_archimedeanPart (isOpen_integralOutside ∅) h0 hRadd hRint
  have : LocallyCompactSpace (Adeles F) := adeles_locallyCompactSpace F
  have : LocallyCompactSpace Mat :=
    inferInstanceAs (LocallyCompactSpace (Fin (t + 1) → Fin (r + 1) → Adeles F))
  have : SecondCountableTopology (Adeles F) := adeles_secondCountableTopology F
  have : SecondCountableTopology Mat :=
    inferInstanceAs (SecondCountableTopology (Fin (t + 1) → Fin (r + 1) → Adeles F))
  have : (openCellHaar F r t).IsAddHaarMeasure := by
    unfold openCellHaar
    infer_instance
  obtain ⟨c, hc, hrect⟩ : ∃ c : ℝ≥0, 0 < c ∧
      rectangleMeasure F (t + 1) (r + 1) = c • openCellHaar F r t :=
    ⟨_, Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _,
      Measure.isAddLeftInvariant_eq_smul _ _⟩
  refine ⟨c * κ, mul_ne_zero hc.ne' hκ, fun G hGm => ?_⟩
  rw [hrect, Measure.restrict_smul, integral_smul_nnreal_measure, hG G hGm, NNReal.smul_def,
    Complex.real_smul]
  push_cast
  ring

/-- The embedding of archimedean matrices as adelic matrices with vanishing finite components is
continuous. -/
theorem continuous_archimedeanMatrix : Continuous (archimedeanMatrix F r t) :=
  continuous_pi fun i => continuous_pi fun j =>
    ((continuous_apply j).comp (continuous_apply i)).prodMk continuous_const

variable (r t) in
/-- The archimedean block-swap integral at `S` of the ordinary twisted kernel of `φ` at the
parameter `s` and the point `g`: the integral, over the archimedean `(t + 1) × (r + 1)` matrices
`X` for `archimedeanOpenCellHaar`, of the semilocal integral at `S` based at the adelic matrix
with archimedean component `X` and component `0` at every finite place. -/
def blockSwapArchimedeanIntegral (S : Finset (FinitePlace F)) (φ : AdelicGL F N → ℂ) (s : ℂ)
    (g : AdelicGL F N) : ℂ :=
  ∫ X, blockSwapSemilocalIntegral r t S φ s g (archimedeanMatrix F r t X)
    ∂archimedeanOpenCellHaar F r t

/-- On a right half-plane, the standard block-swap integral of the transported section on the
line `s λ₁` at a point integral outside `S` with measurable integrable kernel is the partial pair
Euler-product quotient times a nonzero constant `κ`, independent of `s` and of the point, times
the archimedean block-swap integral at `S`. -/
theorem blockSwapStandardIntegral_eq_partialBlockSwapScalar_mul_archimedean
    [CompactSpace (AdeleQuotient F)]
    {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}
    {φ : AdelicGL F N → ℂ}
    {D : CuspidalSpectralPresentation.{u, uQ} T} {D' : CuspidalSpectralPresentation.{u, uQ} T'}
    {S : Finset (FinitePlace F)} (hD : D.exceptional ⊆ S) (hD' : D'.exceptional ⊆ S)
    (Dd : CuspidalSpectralPresentation.{u, uQ} (dualRealization T')) (hDd : Dd.exceptional ⊆ S)
    (hφ : IsSection T T' φ) (hsph : IsSphericalSectionOutside T T' S φ) :
    ∃ κ : ℝ≥0, κ ≠ 0 ∧ ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → ∀ g : AdelicGroupPoints F GLG,
      (∀ w ∉ S, Oneplace.comp F N w (GeneralLinearGroupPoints.adelicHomeomorph F N g) ∈
        localIntegral F N w) →
      Measurable (blockSwapTwistedKernel φ s (GeneralLinearGroupPoints.adelicHomeomorph F N g)) →
      Integrable (blockSwapTwistedKernel φ s (GeneralLinearGroupPoints.adelicHomeomorph F N g))
        (rectangleMeasure F (t + 1) (r + 1)) →
      blockSwapStandardIntegral F r t (blockSwapSchemeSection F r t φ)
          (s • lineParameter F r t) g =
        partialBlockSwapScalar D D' hD hD' s * κ *
          blockSwapArchimedeanIntegral r t S φ s
            (GeneralLinearGroupPoints.adelicHomeomorph F N g) := by
  obtain ⟨κ, hκ, hG⟩ :=
    exists_setIntegral_integralOutside_comp_archimedeanPart (F := F) (r := r) (t := t)
  obtain ⟨σ, hσ⟩ :=
    blockSwapStandardIntegral_eq_partialBlockSwapScalar_mul_semilocal hD hD' Dd hDd hφ hsph
  refine ⟨κ, hκ, σ, fun s hs g hg hm hi => ?_⟩
  set g' := GeneralLinearGroupPoints.adelicHomeomorph F N g with hg'def
  have hg' : ∀ w ∉ S, comp F N w g' ∈ localIntegral F N w := hg
  have hc : Continuous (fun p : Mat × (Π v : S, LocalMat v.1) =>
      localMatricesHom r t S p.2 + p.1) :=
    ((continuous_localMatricesHom (r := r) (t := t) S).comp continuous_snd).add continuous_fst
  have hH : StronglyMeasurable (fun Z : Mat =>
      ∫ X, blockSwapTwistedKernel φ s g' (localMatricesHom r t S X + Z)
        ∂Measure.pi fun v : S => localBlockSwapMeasure r t v.1) :=
    StronglyMeasurable.integral_prod_right'
      (f := fun p : Mat × (Π v : S, LocalMat v.1) =>
        blockSwapTwistedKernel φ s g' (localMatricesHom r t S p.2 + p.1))
      (hm.comp hc.measurable).stronglyMeasurable
  have hGm : AEStronglyMeasurable
      (fun X => blockSwapSemilocalIntegral r t S φ s g' (archimedeanMatrix F r t X))
      (archimedeanOpenCellHaar F r t) :=
    (hH.comp_measurable continuous_archimedeanMatrix.measurable).aestronglyMeasurable
  rw [(hσ s hs g hg hm hi).2, mul_assoc]
  congr 1
  rw [setIntegral_congr_fun (measurableSet_integralOutside (r := r) (t := t) ∅)
    (fun Z hZ => blockSwapSemilocalIntegral_eq_archimedeanMatrix hφ hsph.1 s hg' hZ)]
  exact hG _ hGm

end Langlands.Global.GeneralLinearResidual
