import Langlands.Shimura.PEL.HarrisKottwitzPeriodIsometry
import Langlands.Shimura.PEL.HarrisKottwitzPeriodLatticeFrame

/-! # The descended representation on dual periods -/
noncomputable section
open scoped TensorProduct
namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
attribute [local instance] invF invF'
set_option maxHeartbeats 600000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section
variable {A J Q S : Type} [Ring A] [Algebra ℚ A] [Field J] [CharZero J]
    [Field Q] [Algebra J Q] [AddCommGroup S] [Module Q S]
    {σ : Q ≃+* Q} {F : S ≃ₛₗ[σ.toRingHom] S} {π : S →ₗ[Q] S} {r : ℕ}
    (hJ : ∀ a : J, σ^[r] (algebraMap J Q a) = algebraMap J Q a)
local notation "N" => fixedDual F π r hJ

/-- The pullbacks of rational endomorphisms on the contravariant space. -/
structure PeriodPull (A : Type) [Ring A] (F : S ≃ₛₗ[σ.toRingHom] S) (π : S →ₗ[Q] S) where
  pull : A →+ Module.End Q S
  one : pull 1 = 1
  mul : ∀ a b, pull (a*b) = pull b * pull a
  frobenius : ∀ a, Function.Commute F (pull a)
  period : ∀ a, Function.Commute π (pull a)

namespace PeriodPull
variable (P : PeriodPull A F π)

/-- Pullback on the dual reverses composition again. -/
def rational : A →+* Module.End J N where
  toFun a := {
    toFun x := ⟨_,comp_mem F π r hJ (P.pull a) (P.frobenius a) (P.period a) x⟩
    map_add' x y := by apply Subtype.ext; rfl
    map_smul' c x := by apply Subtype.ext; rfl }
  map_one' := by
    ext x v
    change x.val (P.pull 1 v) = x.val v
    rw [P.one]; rfl
  map_mul' a b := by
    ext x v
    change x.val (P.pull (a*b) v) = x.val (P.pull b (P.pull a v))
    rw [P.mul]; rfl
  map_zero' := by
    ext x v
    change x.val (P.pull 0 v) = 0
    rw [map_zero, LinearMap.zero_apply, map_zero]
  map_add' a b := by
    ext x v
    change x.val (P.pull (a+b) v) = x.val (P.pull a v) + x.val (P.pull b v)
    rw [map_add, LinearMap.add_apply, map_add]

/-- The linear extension to the period field. -/
def representation : (J ⊗[ℚ] A) →ₐ[J] Module.End J N := by
  letI : Ring (Module.End J N) := Module.End.instRing (R := J) (N₁ := ↥N)
  letI : Algebra ℚ (Module.End J N) := Algebra.compHom _ (algebraMap ℚ J)
  letI : IsScalarTower ℚ J (Module.End J N) := IsScalarTower.of_algebraMap_eq' rfl
  exact Algebra.TensorProduct.lift (Algebra.ofId J (Module.End J N))
    (RingHom.toRatAlgHom (R := A) (S := Module.End J N) (P.rational hJ)) (fun c b => Algebra.commutes c _)

theorem representation_tmul (c : J) (a : A) (x : N) :
    P.representation hJ (c ⊗ₜ[ℚ] a) x = c • P.rational hJ a x := by
  let : Ring (Module.End J N) := Module.End.instRing (R := J) (N₁ := ↥N)
  let : Algebra ℚ (Module.End J N) := Algebra.compHom _ (algebraMap ℚ J)
  let : IsScalarTower ℚ J (Module.End J N) := IsScalarTower.of_algebraMap_eq' rfl
  unfold representation
  rw [Algebra.TensorProduct.lift_tmul]
  rfl

omit [Algebra ℚ A] [CharZero J] in
theorem rational_val (a : A) (x : N) :
    (P.rational hJ a x).val = x.val.comp (P.pull a) := rfl

theorem representation_one_tmul (a : A) (x : N) :
    (P.representation hJ (1 ⊗ₜ[ℚ] a) x).val = x.val.comp (P.pull a) := by
  rw [representation_tmul, one_smul, rational_val]

variable {H : Module.Dual Q S →ₗ[Q] S} {d : Qˣ} (B : FixedForm F π r hJ H d)

theorem adjoint (τ : AlgebraInvolution ℚ A)
    (hadj : ∀ a (l : Module.Dual Q S), P.pull a (H l) = H (l.comp (P.pull (τ a))))
    (z : J ⊗[ℚ] A) (x y : N) : B.form (P.representation hJ z x) y =
      B.form x (P.representation hJ (τ.baseChange J z) y) := by
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simp only [map_add,
      LinearMap.add_apply, hz, hw]
  | tmul c a =>
    rw [AlgebraInvolution.baseChange_tmul, representation_tmul, representation_tmul,
      map_smul, LinearMap.smul_apply, map_smul]
    congr 1
    apply (algebraMap J Q).injective
    apply mul_left_cancel₀ d.ne_zero
    rw [← B.eval, ← B.eval, rational_val, rational_val, LinearMap.comp_apply, hadj]

end PeriodPull
end
open NumberField
open scoped NumberField
open CentralSimpleUnitaryData HarrisKottwitzPrimeLocalTuple KottwitzLocal KottwitzUnramified
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option maxRecDepth 3500

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [IsCMField K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    {r : ℕ} (U : FrobeniusExtension.{0} p r)

private local instance (M : PadicField.{0} p) : CharZero M.Carrier :=
  Algebra.charZero_of_charZero (Padic p) M.Carrier
local notation "J" => U.field.Carrier
local notation "O" => virtualIntegers U
local notation "V" => (J ⊗[ℚ] A)
variable {Q S : Type} [Field Q] [Algebra U.field.Carrier Q] [Algebra (virtualIntegers U) Q]
    [IsScalarTower (virtualIntegers U) U.field.Carrier Q] [AddCommGroup S] [Module Q S]
    {σ : Q ≃+* Q} {F : S ≃ₛₗ[σ.toRingHom] S} {π : S →ₗ[Q] S}
    {hJ : ∀ a : U.field.Carrier, σ^[r] (algebraMap U.field.Carrier Q a) = algebraMap U.field.Carrier Q a}
    {H : Module.Dual Q S →ₗ[Q] S} {d : Qˣ}
local notation "N" => fixedDual F π r hJ

/-- Isometric period coordinates respecting both the lattice and the original
pullbacks, constructed from a cyclic generator of the descended lattice. -/
def periodIsometryOfGenerator (Kp : PrimeLocalHyperspecialLevel D C p Dat)
    (P : PeriodPull A F π) (B : FixedForm F π r hJ H d)
    [FiniteDimensional U.field.Carrier ↥(fixedDual F π r hJ)]
    (Λ : Submodule O N)
    (hd : Module.finrank J V = Module.finrank J N) (hΛ : Submodule.span J (Λ : Set N) = ⊤)
    (w : N) (hw : ∀ y, y ∈ Λ ↔ ∃ a ∈ periodOrder U Dat, P.representation hJ a w = y)
    (hB : B.form.Nondegenerate) (halt : B.form.IsAlt)
    (hadj : ∀ a (l : Module.Dual Q S), P.pull a (H l) = H (l.comp (P.pull
      ((D.harrisHodgePELAlgebra C).toSecondKindInvolution.rationalInvolution a))))
    (hdual : ∀ x, x ∈ Λ ↔ ∀ y ∈ Λ, B.form x y ∈ (algebraMap O J).range) :
    {e : PeriodIsometry C U B P.pull // ∀ x, e.frame x ∈ Λ ↔ x ∈ periodReference U Dat} := by
  let e := periodFrameOfGenerator U Kp (P.representation hJ) Λ hd hΛ w hw
  let f := isometricPeriodFrame U Kp e B.form hB halt (P.adjoint hJ B _ hadj) hdual
  refine ⟨⟨f.val.frame, ?_, f.property⟩, f.val.mem⟩
  intro b x
  rw [f.val.left, P.representation_one_tmul]

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
