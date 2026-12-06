import Langlands.Shimura.PEL.HarrisCMBettiSmoothLevelStatement
import Langlands.Shimura.PEL.HarrisTaylorCMFullCochainNaturality

/-! # The de Rham comparison at each small Harris CM level -/

noncomputable section

open CategoryTheory NumberField _root_.Algebra
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 1500

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open AlgebraInvolution KottwitzReal
open Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1)
    (harrisCMSection E (algebraMap L F) τ₀))
  [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

private local instance : Fintype (E →+* ℝ) := Fintype.ofFinite _

private local instance [IsScalarTower E F A] {U : SmallCMLevel D} :
    AddCommGroup (cmHarrisFullLevelFunctions D U) :=
  Submodule.addCommGroup _

private local instance [IsScalarTower E F A] [Algebra K ℂ] {U : SmallCMLevel D} :
    AddCommGroup (cmHarrisFullLevelFunctions D U ⊗[ℂ] (ℂ ⊗[K] W)) :=
  TensorProduct.addCommGroup (R := ℂ) (M := cmHarrisFullLevelFunctions D U) (N := ℂ ⊗[K] W)

/-- For division data, the Betti and smooth relative cohomology presheaves on small levels
are isomorphic in every degree after complexifying the Betti coefficients. -/
theorem cmHarrisBettiSmoothLevel
    [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite K W] :
    CMHarrisBettiSmoothLevelStatement D C ρ := by
  intro hdiv _ i
  let betti (U : SmallCMLevel D) := cmHarrisFullComplexBettiDeRhamEquiv D C U ρ hdiv i
  let cochain (U : SmallCMLevel D) := cmHarrisFullCochainCohomologyEquiv D C U ρ i
  refine ⟨NatIso.ofComponents
    (fun U => ((betti U.unop).trans (cochain U.unop).symm).toModuleIso) ?_⟩
  intro U V b
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => ?_
  let a : V.unop ⟶ U.unop := b.unop
  let f := cmHarrisFullLevelTensorTranslate D C ρ a
  change (cochain V.unop).symm
      (betti V.unop (LinearMap.baseChange ℂ (cmHarrisBettiPullback D C ρ a i).hom x)) =
    (D.archimedeanPair C).cohomologyMap f i ((cochain U.unop).symm (betti U.unop x))
  apply (cochain V.unop).injective
  rw [LinearEquiv.apply_symm_apply]
  have hbetti := LinearMap.congr_fun
    (cmHarrisFullComplexBettiDeRhamEquiv_naturality D C a ρ hdiv i) x
  have hcochain := cmHarrisFullCochainCohomologyEquiv_naturality D C ρ a i
    ((cochain U.unop).symm (betti U.unop x))
  change (HomologicalComplex.homologyMap (cmHarrisFullFormSectionsPullback D C ρ a) i).hom
      (cochain U.unop ((cochain U.unop).symm (betti U.unop x))) =
    cochain V.unop ((D.archimedeanPair C).cohomologyMap f i
      ((cochain U.unop).symm (betti U.unop x))) at hcochain
  rw [LinearEquiv.apply_symm_apply] at hcochain
  exact hbetti.trans hcochain

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
