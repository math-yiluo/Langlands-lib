import Langlands.Shimura.PEL.HarrisKottwitzAdelicScalarSplit

/-! # The prime and away projections of the Harris product level -/

open CategoryTheory
open scoped NumberField TensorProduct

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Global Langlands.Shimura.PEL Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [IsCMField K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    (C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀))
    (p : ℕ) [Fact p.Prime]

local notation "σ" => D.rationalInvolution
set_option quotPrecheck false in
local notation "PrimePlace" => (⟨rationalPrimePlace p, natCast_mem_rationalPrimePlace p⟩ :
  {v : Global.FinitePlace ℚ // (p : 𝓞 ℚ) ∈ v.asIdeal})
local notation "PrimePoints" => D.rationalInvolution.Points (FiniteCompletion ℚ (rationalPrimePlace p))
local notation "FullGroup" => D.rationalInvolution.FiniteAdelicPointsᵐᵒᵖ
local notation "Split" => cmPrimeToSplit D p (Nat.Prime.ne_zero (Fact.out : p.Prime))
local notation "Af" => FiniteAdeles ℚ
local notation "Away" => PrimeToFiniteAdeles p

/-- In the right frame-operator convention the full group splits into the
opposite group at the unique place above `p` and the away group. -/
def fullPointsPrimeAwayEquiv : FullGroup ≃* PrimePointsᵐᵒᵖ × TameGroup D p :=
  letI := D.finite
  letI : Module.Finite ℚ A := Module.Finite.trans K A
  (Split).toMulEquiv.trans
    (MulEquiv.prodCongr ((σ).dividingPrimePointsEquiv p Fact.out PrimePlace).toMulEquiv.op
      (MulEquiv.refl _))

omit [IsCMField K] [IsScalarTower E K A] in
/-- The prime projection is the published evaluation of finite-adelic points. -/
theorem fullPointsPrimeAwayEquiv_fst (g : FullGroup) :
    let := D.finite
    let : Module.Finite ℚ A := Module.Finite.trans K A
    (fullPointsPrimeAwayEquiv D p g).1 =
      MulOpposite.op ((σ).finiteLocalMap (rationalPrimePlace p) g.unop) := by
  let := D.finite
  let : Module.Finite ℚ A := Module.Finite.trans K A
  change MulOpposite.op ((σ).dividingLocalMap p PrimePlace
    ((σ).finiteAdelicPointsSplit p (Fact.out : p.Prime).ne_zero g.unop).1) = _
  rw [AlgebraInvolution.dividingLocalMap_finiteAdelicPointsSplit]

omit [IsCMField K] [IsScalarTower E K A] in
/-- The away projection is the published coefficient restriction. -/
theorem fullPointsPrimeAwayEquiv_snd (g : FullGroup) :
    (fullPointsPrimeAwayEquiv D p g).2 =
      MulOpposite.op ((σ).pointsMap (primeToFiniteRestriction p).toAlgHom g.unop) := by
  let := D.finite
  let : Module.Finite ℚ A := Module.Finite.trans K A
  change MulOpposite.op ((σ).finiteAdelicPointsSplit p (Fact.out : p.Prime).ne_zero g.unop).2 = _
  rw [AlgebraInvolution.finiteAdelicPointsSplit_apply_snd]

omit [IsCMField K] in
/-- Membership in the full product level is membership in the supplied
prime level and the away level. -/
theorem mem_productLevel_iff {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    (Kp : PrimeLocalHyperspecialLevel D C p Dat) (U : TameLevel D p) (g : FullGroup) :
    g ∈ (Kp.productLevelFunctor.obj U).subgroup ↔
      (fullPointsPrimeAwayEquiv D p g).1.unop ∈ Kp.level.subgroup ∧
        (fullPointsPrimeAwayEquiv D p g).2 ∈ U.subgroup := by
  let := D.finite
  let : Module.Finite ℚ A := Module.Finite.trans K A
  change (Split g).1 ∈ Kp.dividingLevel.subgroup ∧ (Split g).2 ∈ U.subgroup ↔ _
  exact and_congr ((σ).mem_primeDividingOpLevel p Fact.out PrimePlace Kp.level (Split g).1) Iff.rfl

/-- The operator of a tame transporter has prime component one and its
original away component at the product level. -/
@[simp] theorem fullPointsPrimeAwayEquiv_map_element {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    (Kp : PrimeLocalHyperspecialLevel D C p Dat) {U W : TameLevel D p} (f : U ⟶ W) :
    fullPointsPrimeAwayEquiv D p (Kp.productLevelFunctor.map f).element = (1, f.element) := by
  let := D.finite
  let : Module.Finite ℚ A := Module.Finite.trans K A
  rw [PrimeLocalHyperspecialLevel.productLevelFunctor_map_element]
  change (MulEquiv.prodCongr _ (MulEquiv.refl _)) ((Split) ((Split).symm (1, f.element))) = _
  rw [ContinuousMulEquiv.apply_symm_apply]
  exact Prod.ext (map_one ((σ).dividingPrimePointsEquiv p Fact.out PrimePlace).toMulEquiv.op) rfl

private abbrev primeCoefficientProjection : Af →ₐ[ℚ] ℚ_[p] :=
  (AlgHom.fst ℚ ℚ_[p] Away).comp (finiteAdelesPrimeAwayEquiv p).toAlgHom

private theorem adelicTensorPrimeAwayEquiv_regular (x : Af ⊗[ℚ] A) :
    adelicTensorPrimeAwayEquiv p A x =
      (AlgebraInvolution.changeCoefficients (primeCoefficientProjection p) x,
        AlgebraInvolution.changeCoefficients (primeToFiniteRestriction p).toAlgHom x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => rfl
  | add x y hx hy =>
    simp only [map_add]
    rw [hx, hy]
    rfl

omit [IsCMField K] [IsScalarTower E K A] in
/-- Right multiplication by a full adelic Harris point acts through its
prime and away projections on the split regular reference space. -/
theorem adelicTensorPrimeAwayEquiv_harrisRightMul (g : FullGroup) (x : Af ⊗[ℚ] A) :
    adelicTensorPrimeAwayEquiv p A (x * (g.unop.val.1 : Af ⊗[ℚ] A)) =
      ((adelicTensorPrimeAwayEquiv p A x).1 *
          localPointAtPadic D p (fullPointsPrimeAwayEquiv D p g).1.unop,
        (adelicTensorPrimeAwayEquiv p A x).2 *
          ((fullPointsPrimeAwayEquiv D p g).2.unop.val.1 : Away ⊗[ℚ] A)) := by
  let := D.finite
  let : Module.Finite ℚ A := Module.Finite.trans K A
  rw [adelicTensorPrimeAwayEquiv_regular, adelicTensorPrimeAwayEquiv_regular,
    fullPointsPrimeAwayEquiv_fst, fullPointsPrimeAwayEquiv_snd]
  simp only [map_mul, MulOpposite.unop_op]
  apply Prod.ext
  · have he : primeCoefficientProjection p = (rationalPlaceCompletionEquiv p).toAlgEquiv.toAlgHom.comp
        (AlgebraInvolution.finiteEvaluation (rationalPrimePlace p)) := AlgHom.ext fun _ => rfl
    rw [he]
    change _ = _ *
      ((AlgebraInvolution.changeCoefficients (rationalPlaceCompletionEquiv p).toAlgEquiv.toAlgHom).comp
        (AlgebraInvolution.changeCoefficients (AlgebraInvolution.finiteEvaluation (rationalPrimePlace p))))
        (g.unop.val.1 : Af ⊗[ℚ] A)
    rw [← AlgebraInvolution.changeCoefficients_comp]
  · rfl

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
