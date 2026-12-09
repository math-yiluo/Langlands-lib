import Langlands.Shimura.PEL.HarrisSmallArchimedeanPair
import Langlands.Shimura.PEL.HarrisSmallRealTests
import Langlands.Representation.Unitary.FinitePlaceFactorOccurrenceProof

/-! # The coefficient representation on a small Harris presentation -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

open scoped TensorProduct

namespace Langlands.Shimura.AlgebraInvolution

open _root_.Algebra

universe u

variable {k : Type u} {B B' : Type*} [CommRing k] [Ring B] [Ring B']
  [Algebra k B] [Algebra k B'] (s : AlgebraInvolution k B) (t : AlgebraInvolution k B')
  (e : B ≃ₐ[k] B') (he : ∀ x, e (s x) = t (e x))

private def tensorEquiv (T : Type*) [CommRing T] [Algebra k T] :
    T ⊗[k] B ≃ₐ[T] T ⊗[k] B' :=
  Algebra.TensorProduct.congr (AlgEquiv.refl : T ≃ₐ[T] T) e

private theorem tensorEquiv_tmul {T : Type*} [CommRing T] [Algebra k T] (a : T) (x : B) :
    tensorEquiv e T (a ⊗ₜ x) = a ⊗ₜ e x := rfl

include he in
private theorem tensorEquiv_involution {T : Type*} [CommRing T] [Algebra k T] (x : T ⊗[k] B) :
    tensorEquiv e T (s.baseChange T x) = t.baseChange T (tensorEquiv e T x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a x => simp only [baseChange_tmul, tensorEquiv_tmul, he]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem tensorEquiv_changeCoefficients
    {T T' : Type*} [CommRing T] [CommRing T'] [Algebra k T] [Algebra k T']
    (f : T →ₐ[k] T') (x : T ⊗[k] B) :
    tensorEquiv e T' (changeCoefficients f x) = changeCoefficients f (tensorEquiv e T x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a x => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

private def tensorPointsEquiv (T : Type*) [CommRing T] [Algebra k T] : s.Points T ≃* t.Points T :=
  similitudesEquiv (s.baseChange T) (t.baseChange T) (tensorEquiv e T) (tensorEquiv_involution s t e he)

private theorem tensorPointsEquiv_pointsMap
    {T T' : Type*} [CommRing T] [CommRing T'] [Algebra k T] [Algebra k T']
    (f : T →ₐ[k] T') (g : s.Points T) :
    tensorPointsEquiv s t e he T' (s.pointsMap f g) = t.pointsMap f (tensorPointsEquiv s t e he T g) :=
  Subtype.ext (Prod.ext (Units.ext (tensorEquiv_changeCoefficients e f (g.val.1 : T ⊗[k] B)))
    (Units.ext rfl))

variable {W : Type*} [AddCommGroup W] [Module k W] (ρ : t.AlgebraicRepresentation W)

/-- Pull back an algebraic representation along an involution-preserving algebra isomorphism. -/
def AlgebraicRepresentation.pullbackOfEquiv : s.AlgebraicRepresentation W where
  act T := (ρ.act T).comp (tensorPointsEquiv s t e he T).toMonoidHom
  naturality f g x := by
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, tensorPointsEquiv_pointsMap]
    exact ρ.naturality f _ x

section Differential

attribute [local instance 100] LieRing.ofAssociativeRing

variable {T : Type u} [CommRing T] [Algebra k T]

private theorem tensorPointsEquiv_tangentPoint (X : T ⊗[k] B) (c : T)
    (h : X + s.baseChange T X = algebraMap T (T ⊗[k] B) c)
    (h' : tensorEquiv e T X + t.baseChange T (tensorEquiv e T X) = algebraMap T (T ⊗[k] B') c) :
    tensorPointsEquiv s t e he (DualRing T) (s.tangentPoint X c h) =
      t.tangentPoint (tensorEquiv e T X) c h' := by
  apply Subtype.ext
  refine Prod.ext (Units.ext ?_) (Units.ext rfl)
  change tensorEquiv e _ (1 + (DualRing.eps : DualRing T) • dualInclusion X) =
    1 + (DualRing.eps : DualRing T) • dualInclusion (tensorEquiv e T X)
  rw [_root_.map_add, _root_.map_one, _root_.map_smul, tensorEquiv_changeCoefficients]

private theorem pullbackOfEquiv_differential
    (hs : Function.Injective (algebraMap T (T ⊗[k] B)))
    (ht : Function.Injective (algebraMap T (T ⊗[k] B')))
    (X : (s.baseChange T).similitudeLieAlgebra) (Y : (t.baseChange T).similitudeLieAlgebra)
    (hXY : tensorEquiv e T (X : T ⊗[k] B) = (Y : T ⊗[k] B')) :
    (ρ.pullbackOfEquiv s t e he).differential T hs X = ρ.differential T ht Y := by
  have hc : (s.baseChange T).lieMultiplier hs X = (t.baseChange T).lieMultiplier ht Y := by
    apply similitudeLieAlgebra_scalar_unique ht _
      ((t.baseChange T).add_apply_eq_lieMultiplier ht Y)
    have h := congrArg (tensorEquiv e T) ((s.baseChange T).add_apply_eq_lieMultiplier hs X)
    simpa only [map_add, tensorEquiv_involution s t e he, AlgEquiv.commutes, hXY] using h
  rw [AlgebraicRepresentation.differential_apply, AlgebraicRepresentation.differential_apply]
  apply LinearMap.ext
  intro y
  simp only [AlgebraicRepresentation.tangentDifferential_apply,
    AlgebraicRepresentation.pullbackOfEquiv, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  have hY : tensorEquiv e T (X : T ⊗[k] B) + t.baseChange T (tensorEquiv e T X) =
      algebraMap T (T ⊗[k] B') ((s.baseChange T).lieMultiplier hs X) := by
    rw [hXY, hc]
    exact (t.baseChange T).add_apply_eq_lieMultiplier ht Y
  rw [tensorPointsEquiv_tangentPoint s t e he _ _ _ hY]
  have hpoint : t.tangentPoint (tensorEquiv e T X) ((s.baseChange T).lieMultiplier hs X) hY =
      t.tangentPoint (Y : T ⊗[k] B') ((t.baseChange T).lieMultiplier ht Y)
        ((t.baseChange T).add_apply_eq_lieMultiplier ht Y) := by
    apply Subtype.ext
    exact Prod.ext (Units.ext (by simp only [tangentPoint_coe, hXY]))
      (Units.ext (by simp only [tangentPoint_multiplier, hc]))
  rw [hpoint]

end Differential

end Langlands.Shimura.AlgebraInvolution

namespace Langlands.Shimura.PEL.HarrisSmallUnitaryData

open NumberField KottwitzReal _root_.Algebra AlgebraInvolution

variable {E F A : Type*}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} {D : CentralSimpleUnitaryData E F A n} (S : HarrisSmallUnitaryData D)

local notation "σ₀" => S.datum.rationalInvolution
local notation "σ" => D.rationalInvolution

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type*} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

/-- The algebraic coefficients on the same vector space, pulled back to the small datum. -/
def smallCoefficient : ((σ₀).baseChange L).AlgebraicRepresentation W :=
  ρ.pullbackOfEquiv ((σ₀).baseChange L) ((σ).baseChange L)
    (S.rationalTensorEquiv L) (S.rationalTensorEquiv_involution L)

theorem smallCoefficient_irreducible (hρ : IsIrreducibleCoefficient D ρ) :
    IsIrreducibleCoefficient S.datum (S.smallCoefficient ρ) :=
  Langlands.UnitaryOccurrence.isIrreducible_comp _ hρ

omit [IsScalarTower ℚ E A] [Algebra L ℂ] in
private theorem tensorEquiv_towerMap (T : Type) [CommRing T] [Algebra ℚ T] [Algebra L T]
    (x : T ⊗[ℚ] S.algebra) :
    tensorEquiv (S.rationalTensorEquiv L) T (towerMap L T x) =
      towerMap L T (S.rationalTensorEquiv T x) := by
  induction x using TensorProduct.inductionOn with
  | tmul t a => simp only [towerMap_tmul, tensorEquiv_tmul, rationalTensorEquiv_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

omit [Algebra L ℂ] in
private theorem tensorPointsEquiv_towerPoints (T : Type) [CommRing T] [Algebra ℚ T] [Algebra L T]
    (g : (σ₀).Points T) :
    tensorPointsEquiv ((σ₀).baseChange L) ((σ).baseChange L)
      (S.rationalTensorEquiv L) (S.rationalTensorEquiv_involution L) T
      ((σ₀).towerPoints L T g) = (σ).towerPoints L T (S.pointEquiv T g) :=
  Subtype.ext (Prod.ext (Units.ext (S.tensorEquiv_towerMap T (g.val.1 : T ⊗[ℚ] S.algebra)))
    (Units.ext rfl))

theorem coefficientRepresentation_small (g : (σ₀).Points ℝ) :
    S.datum.coefficientRepresentation (S.smallCoefficient ρ) g =
      D.coefficientRepresentation ρ (S.pointEquiv ℝ g) := by
  apply LinearMap.ext
  intro y
  simp only [CentralSimpleUnitaryData.coefficientRepresentation_apply, smallCoefficient,
    AlgebraicRepresentation.pullbackOfEquiv, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    tensorPointsEquiv_towerPoints, pointEquiv_pointsMap]

theorem smallCoefficient_hasCentralCharacter {χ : Subgroup.center ((σ).Points ℝ) →* ℂˣ}
    (hχ : HasCentralCharacter σ (D.coefficientRepresentation ρ) χ) :
    HasCentralCharacter σ₀ (S.datum.coefficientRepresentation (S.smallCoefficient ρ))
      (S.smallCharacter χ) := by
  intro z y
  rw [coefficientRepresentation_small]
  exact hχ (S.centerEquiv z) y

private theorem rationalTensorEquiv_complexLieLinear (X : S.datum.complexLieAlgebra) :
    S.rationalTensorEquiv ℂ (S.datum.complexLieLinear X) =
      D.complexLieLinear (S.complexLieEquiv X) := by
  induction X using TensorProduct.inductionOn with
  | tmul z X =>
    simp only [CentralSimpleUnitaryData.complexLieLinear_tmul, complexLieEquiv_tmul, _root_.map_smul]
    congr 1
    exact S.rationalTensorEquiv_changeCoefficients ((Algebra.ofId ℝ ℂ).restrictScalars ℚ) X.val
  | add x y hx hy => simp only [map_add, hx, hy]

theorem coefficientLie_small (X : S.datum.complexLieAlgebra) :
    S.datum.coefficientLie (S.smallCoefficient ρ) X = D.coefficientLie ρ (S.complexLieEquiv X) := by
  rw [CentralSimpleUnitaryData.coefficientLie_apply, CentralSimpleUnitaryData.coefficientLie_apply]
  apply pullbackOfEquiv_differential
  change tensorEquiv (S.rationalTensorEquiv L) ℂ (towerMap L ℂ (S.datum.complexLieLinear X)) =
    towerMap L ℂ (D.complexLieLinear (S.complexLieEquiv X))
  rw [S.tensorEquiv_towerMap, S.rationalTensorEquiv_complexLieLinear]

end Langlands.Shimura.PEL.HarrisSmallUnitaryData
