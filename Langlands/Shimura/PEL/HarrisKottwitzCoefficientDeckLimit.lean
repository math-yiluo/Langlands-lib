import Langlands.Cohomology.DivisibleSystem.HarrisLatticeLimit
import Langlands.Shimura.PEL.HarrisKottwitzCoefficientPointAction
import Langlands.Shimura.PEL.HarrisTaylorCMBettiLatticeScalarExtension

/-! # The coarse monodromy action on the coefficient limit

The complete Harris lattice is the limit of its coefficient reductions.
The deck action is the integral lattice action in this limit and gives the
algebraic representation at the chosen coefficient place after scalar extension.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option hygiene false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.Global AdelicFunctoriality Langlands.Shimura.Coefficients
open Langlands.Cohomology.DivisibleSystem
open Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {d : ℕ} (D : CentralSimpleUnitaryData E F A d)
  [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (p : Global.FinitePlace ℚ) (U : SmallCMLevel D)

local notation "m" => harrisCoefficientPrime p
local notation "hm" => harrisCoefficientPrime_ne_zero p
local notation "R" => HarrisCoefficientIntegers K p
local notation "I" => harrisCoefficientScalarIdeal K p m
local notation "ordinaryLevel" => CompactOpenLevel.inverseOpposite U.obj
local notation "levelEquiv" => CompactOpenLevel.inverseOppositeEquiv U.obj
local notation "latticeAction" => harrisLatticeAction ρ p ordinaryLevel
local notation "Λ" => (latticeAction).V
local notation "T" => (cmHarrisCoefficientDiagram D ρ p U m hm).obj
local notation "deck" g:max => cmHarrisCoefficientDeckEndomorphism D U ρ p m hm g
local notation "complete" => isAdicComplete_harrisLattice m ρ ordinaryLevel
  (harrisCoefficientPrime_mem p)

local instance : NeZero m := ⟨hm⟩

local notation "X" => Rep.trivial R (PUnit : Type) Λ
local notation "forgetRep" => forget₂ (Rep R (PUnit : Type)) (ModuleCat R)

/-- The projections from the complete Harris lattice exhibit it as the inverse
limit of the modules of the original coefficient diagram. -/
def cmHarrisCoefficientLatticeLimitIso : Λ ≅ limit T :=
  (forgetRep).mapIso (reductionLimitIso m (L := X) complete).symm ≪≫
    preservesLimitIso forgetRep (reductionTower m X) ≪≫
    HasLimit.isoOfNatIso (reductionTowerForgetAdicIso m X)

local notation "e" => cmHarrisCoefficientLatticeLimitIso D ρ p U

@[reassoc]
theorem cmHarrisCoefficientLatticeLimitIso_hom_π (k : ℕ) :
    (e).hom ≫ limit.π T (op k) =
      (Langlands.Coefficients.AdicSystem.quotientMap I k).app Λ := by
  let eReduction := reductionLimitIso m (L := X) complete
  have h : eReduction.inv ≫ limit.π (reductionTower m X) (op k) = reductionπ m X k :=
    (Iso.inv_comp_eq eReduction).mpr (reductionLimitIso_hom_reductionπ m complete k).symm
  change (((forgetRep).map eReduction.inv ≫
    (preservesLimitIso forgetRep (reductionTower m X)).hom) ≫
    (HasLimit.isoOfNatIso (reductionTowerForgetAdicIso m X)).hom) ≫ limit.π _ (op k) = _
  simp only [Category.assoc, HasLimit.isoOfNatIso_hom_π, preservesLimitIso_hom_π_assoc]
  rw [← Category.assoc, ← Functor.map_comp, h, map_reductionπ_reductionTowerForgetAdicIso_hom]
  rfl

/-- On the integral limit the residual deck action is the original lattice
action of the inverse-opposite element. -/
theorem cmHarrisCoefficientLatticeLimitIso_action (g : U.obj.subgroup) :
    ((latticeAction).ρ (levelEquiv g)).asHom ≫ (e).hom = (e).hom ≫ limMap (deck g) := by
  apply limit.hom_ext
  intro i
  induction i using Opposite.rec with | op k =>
  rw [Category.assoc, Category.assoc, limMap_π, ← Category.assoc (e).hom]
  simp only [cmHarrisCoefficientLatticeLimitIso_hom_π D ρ p U k]
  apply ModuleCat.hom_ext
  ext x
  exact (cmHarrisCoefficientDiagram_action_mk D ρ p U m hm k g x).symm

variable (lam : FinitePlacesAbove K p)

local notation "S" => FiniteCompletion K lam.1
local notation "Vλ" => S ⊗[K] W
local instance : Algebra R S := harrisCoefficientComponentAlgebra K p lam
local instance : lam.1.asIdeal.LiesOver p.asIdeal := lam.2

/-- Extending the coefficient limit at `lam` identifies it with the original
algebraic representation over the completed coefficient field. -/
def cmHarrisCoefficientPlaceEquiv : lambdaSpace S T ≃ₗ[S] Vλ :=
  (((e).toLinearEquiv.symm.baseChange R S).trans
    ((cmHarrisBettiLatticeFrame D ρ p U 1).baseChange R S)).trans
    (cmHarrisBettiLatticeScalarExtension D ρ p U lam 1)

set_option maxHeartbeats 1000000 in
private theorem cmHarrisCoefficientPlaceEquiv_tmul (a : S) (x : harrisLattice ρ p ordinaryLevel) :
    cmHarrisCoefficientPlaceEquiv D ρ p U lam (a ⊗ₜ[R] (e).toLinearEquiv x) =
      a • harrisCoefficientEquiv K p W x.1 lam := by
  unfold cmHarrisCoefficientPlaceEquiv
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
    LinearEquiv.symm_apply_apply]
  let frame := cmHarrisBettiLatticeFrame D ρ p U 1
  change cmHarrisBettiLatticeScalarExtension D ρ p U lam 1
    (frame.baseChange R S (harrisLattice ρ p ordinaryLevel) (cmHarrisBettiLattice D ρ p U 1)
      (a ⊗ₜ[R] x)) = _
  rw [LinearEquiv.baseChange_tmul,
    cmHarrisBettiLatticeScalarExtension_tmul, cmHarrisBettiLatticeFrame_apply, map_one]
  rfl

set_option maxHeartbeats 1500000 in
/-- At the chosen coefficient place, a coarse deck element acts by the
algebraic representation of its inverse-opposite element. -/
theorem cmHarrisCoefficientPlaceEquiv_action (g : U.obj.subgroup) :
    (cmHarrisCoefficientPlaceEquiv D ρ p U lam).toLinearMap ∘ₗ
      (limMap (deck g)).hom.baseChange S =
    (ρ.placeAction p lam.1 (levelEquiv g)).toLinearMap ∘ₗ
      (cmHarrisCoefficientPlaceEquiv D ρ p U lam).toLinearMap := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro a y
  obtain ⟨x, rfl⟩ := (e).toLinearEquiv.surjective y
  have hx := congrArg (fun f : Λ ⟶ limit T => f.hom x)
    (cmHarrisCoefficientLatticeLimitIso_action D ρ p U g)
  change (e).toLinearEquiv (((latticeAction).ρ (levelEquiv g)).asHom.hom x) =
    (limMap (deck g)).hom ((e).toLinearEquiv x) at hx
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.baseChange_tmul,
    ← hx, cmHarrisCoefficientPlaceEquiv_tmul, map_smul]
  change a • harrisCoefficientEquiv K p W (ρ.harrisAdelic p (levelEquiv g) x.1) lam =
    a • ρ.placeAction p lam.1 (levelEquiv g) (harrisCoefficientEquiv K p W x.1 lam)
  rw [ρ.harrisCoefficientEquiv_adelic, ρ.harrisProductAdelic_apply]

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
