import Langlands.Global.GeneralLinearResidualDatumSwapMeasures

/-! # Recovering the section value from the block swap source expansion -/

noncomputable section
open Filter Set Topology
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000
open scoped TensorProduct Classical ENNReal NNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.GeneralLinearResidual
open CuspidalPairEisenstein

open MeasureTheory NumberField Langlands.Automorphic InfinitePlaceFamily Langlands.Archimedean
open Langlands.NormalizedIntertwining.Archimedean GeneralLinearResidual Shahidi Semilocal Oneplace
open ArchimedeanPlaceModel ArchimedeanBridge ArchimedeanSection FiniteAdelicGL HarmonicAnalysis
  SmoothWeakIntegral OpenCellExhaustion FiniteTranslation

open private padicSmooth from Langlands.Global.Factors.CuspidalPairEisensteinPadicSemilocalIntertwining
variable {F : Type} [Field F] [NumberField F] {r t : ℕ}

local notation "N" => (r + t + 2)
local notation "Nv" => (r + 1 + (t + 1))
local notation "hm" => Nat.succ_pos r
local notation "hn" => Nat.succ_pos t
set_option quotPrecheck false in
local notation "padicData" v:max => (CompletionPadic.padicField v).canonicalTopologicalData
variable [CompactSpace (AdeleQuotient F)]
  {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}
  {π : ∀ i : Index F, Blocks (placeField i) (blockShape r t)}
  (e₀ : ∀ i, (π i (0 : Fin 2)).KFinite ≃ₗ[ℂ] T.placeDensityModels.subspace i)
  (e₁ : ∀ i, (π i (1 : Fin 2)).KFinite ≃ₗ[ℂ] (dualRealization T').placeDensityModels.subspace i)
  (D : CuspidalSpectralPresentation.{0, 0} T)
  (Dd : CuspidalSpectralPresentation.{0, 0} (dualRealization T'))

open private Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctions
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctions
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctionsFiniteSmoothRationalFunctions
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctionsFiniteSmoothRationalFunctionsAutomorphicForms
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctionsFiniteSmoothRationalFunctionsAutomorphicFormsSpace
  from Langlands.Global.Factors.CuspidalPairEisensteinPadicLocalSlice

attribute [local instance] Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctions
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctions
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctionsFiniteSmoothRationalFunctions
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctionsFiniteSmoothRationalFunctionsAutomorphicForms
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctionsFiniteSmoothRationalFunctionsAutomorphicFormsSpace

attribute [local instance] leviCoefficientsAddCommGroup jointFiniteGroup

set_option synthInstance.maxHeartbeats 100000

local notation "π₁" v:max => SmoothRep.representation (D.localFactor v)
local notation "π₂" v:max => SmoothRep.representation (Dd.localFactor v)

/-- Evaluating the semilocal variables at the components of `g` leaves only
an integral change away from `S`, invisible to a spherical section. -/
theorem section_blockSwapFiniteBase_input {S : Finset (FinitePlace F)}
    {φ : AdelicGL F N → ℂ} {g : AdelicGL F N} (hφ : IsSection T T' φ)
    (hsph : IsSphericalOutside F r t S φ) (hg : IsIntegralOutside S g) :
    φ (blockSemilocal r t S (fun v => padicBlockSwapPoint v.1 0 g) *
      jointInclusion N (fun i => (placeModel i).component g) * blockSwapFiniteBase r t S g) =
        φ g := by
  obtain ⟨J,hJ⟩ := hφ.2.1
  let y : ∀ v : S, FiniteLocalGL F Nv v.1 := fun v => padicBlockSwapPoint v.1 0 g
  let c := jointInclusion N (fun i => (placeModel i).component g)
  let a := g⁻¹ * (blockSemilocal r t S y * c * blockSwapFiniteBase r t S g)
  have hc : AdelicGL.infinite F N c = AdelicGL.infinite F N g := by
    have he := congrArg (AdelicGL.infinite F N) (jointInclusion_components_mul_ofFinite g)
    rwa [map_mul, AdelicGL.infinite_ofFinite, mul_one] at he
  have hcf (v : FinitePlace F) : comp F N v c = 1 := by
    change localProjection F N v (AdelicGL.finite F N (jointInclusion N _)) = 1
    rw [finite_jointInclusion, map_one]
  have hinf : AdelicGL.infinite F N a = 1 := by
    unfold a blockSemilocal
    rw [map_mul, map_inv, map_mul, map_mul, infinite_semilocalAt, hc,
      infinite_blockSwapFiniteBase, one_mul, mul_one, inv_mul_cancel]
  have hS : ∀ v ∈ S, comp F N v a = 1 := by
    intro v hv
    unfold a
    rw [map_mul, map_inv, map_mul, map_mul, hcf, comp_blockSwapFiniteBase g hv,
      mul_one, mul_one, comp_blockSemilocal S y ⟨v,hv⟩]
    simp only [y, padicBlockSwapPoint, Unfolding.openCellUnipotent_zero, one_mul,
      MulEquiv.apply_symm_apply, inv_mul_cancel]
  have hint : ∀ v, comp F N v a ∈ localIntegral F N v := by
    intro v
    by_cases hv : v ∈ S
    · rw [hS v hv]
      exact one_mem _
    · unfold a blockSemilocal
      rw [map_mul, map_inv, map_mul, map_mul, hcf, comp_semilocalAt_of_notMem N S _ hv,
        one_mul, one_mul, comp_blockSwapFiniteBase_of_notMem g hv, map_mul]
      exact mul_mem (inv_mem (hg v hv)) (mul_mem
        ((mem_standardIntegral_iff_local F N _).1 (ArchimedeanJacquet.cutoffWeyl_mem
          (F := F) (r := r) (t := t)) v) (hg v hv))
  have he := mul_invariant_of_components J hJ hsph hinf hint (by
    intro v hv
    rw [hS v hv, map_one]
    exact J.one_mem) g
  unfold a at he
  rwa [mul_inv_cancel_left] at he

/-- The input sum at `g` uses the same coefficient maps and flat vectors as
the normalized intertwining expansion, evaluated before applying the operators. -/
def swapInputSum (S : Finset (FinitePlace F)) (g : AdelicGL F N) {d : ℕ}
    (Λ : Fin d → (⨂[ℂ] v : S, PairSpace D Dd v.1) →ₗ[ℂ] PairFinite T (dualRealization T'))
    (f_fin : Fin d → ∀ v : S, (padicData v.1).ShahidiSourceSpace hm hn 0 (π₁ v.1) (π₂ v.1))
    (f_inf : Fin d → ∀ i, inducedKFinite (π i) (placeParameter r t 0)) : ℂ :=
  ∑ j, jointTransport (fun _ => placeParameter r t 0) (cuspidalJointRealization e₀ e₁)
    (Λ j (PiTensorProduct.tprod ℂ fun v =>
      (padicData v.1).shahidiSourceEval hm hn 0 (π₁ v.1) (π₂ v.1)
        (padicFlatShift D Dd v.1 0 0 (f_fin j v)) (padicBlockSwapPoint v.1 0 g)) ⊗ₜ
      PiTensorProduct.tprod ℂ fun i =>
        flatTransport (compactPictureParameterIndependenceFor (placeField i)) (π i)
          (placeParameter r t 0) (placeParameter r t 0) (f_inf j i)) (fun i => (placeModel i).component g)

/-- Specialization of the source expansion to the original section value. -/
theorem IsSwapSourceExpansion.input {S : Finset (FinitePlace F)} {φ : AdelicGL F N → ℂ}
    {g : AdelicGL F N} {d : ℕ}
    {Λ : Fin d → (⨂[ℂ] v : S, PairSpace D Dd v.1) →ₗ[ℂ] PairFinite T (dualRealization T')}
    {f_fin : Fin d → ∀ v : S, (padicData v.1).ShahidiSourceSpace hm hn 0 (π₁ v.1) (π₂ v.1)}
    {f_inf : Fin d → ∀ i, inducedKFinite (π i) (placeParameter r t 0)}
    (h : IsSwapSourceExpansion e₀ e₁ D Dd S φ g Λ f_fin f_inf)
    (hφ : IsSection T T' φ) (hsph : IsSphericalOutside F r t S φ) (hg : IsIntegralOutside S g) :
    φ g = swapInputSum e₀ e₁ D Dd S g Λ f_fin f_inf :=
  (section_blockSwapFiniteBase_input hφ hsph hg).symm.trans
    (h (fun v => padicBlockSwapPoint v.1 0 g) (fun i => (placeModel i).component g))

end Langlands.Global.GeneralLinearResidual
