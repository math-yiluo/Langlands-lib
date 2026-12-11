import Langlands.AbelianScheme.RelativeFrobenius
import Langlands.AbelianScheme.Tate.RationalBaseChange
import Langlands.AbelianScheme.Tate.RationalTransport
import Langlands.AlgebraicGeometry.FiniteEtale.PointIsomorphismPath

/-!
# Relative Frobenius on actual Tate modules
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry.FiniteEtale
open scoped TensorProduct CategoryTheory.MonObj

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

namespace Langlands.AbelianScheme.Tate

section Frobenius

variable {S : Scheme.{u}} {p : ℕ} (hp : p.Prime) (hS : (p : Γ(S, ⊤)) = 0)
    (m : ℕ) {φ : S ⟶ S} (hφ : φ = S.iterateFrobenius hp hS m)
    (A : AbelianScheme S) (T : Over S) (orders : ℕ → Prop)

/-- Absolute Frobenius of the test scheme, viewed as an arrow from the
test scheme with structure map postcomposed by the base Frobenius. -/
def frobeniusTestMap : (Over.map φ).obj T ⟶ T :=
  Over.homMk (T.left.iterateFrobenius hp (Scheme.IsOfCharacteristic.of_hom hS T.hom) m) (by
    change _ = T.hom ≫ φ
    rw [hφ, Scheme.comp_iterateFrobenius])

private theorem integralBaseChange_relativeFrobenius
    (x : Integral A T orders) :
    GroupScheme.Tate.integralBaseChange φ A.toGrp T orders
      (map T orders (relativeFrobenius hp hS m hφ A) x) =
    GroupScheme.Tate.testRestrict A.toGrp orders (frobeniusTestMap hp hS m hφ T) x := by
  apply Subtype.ext
  funext n
  let k := n.val
  let y := Additive.toMul (x.val n)
  apply GroupScheme.Tate.toSection_injective A.toGrp ((Over.map φ).obj T) k
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  change ((y.val.left ≫ AbelianScheme.hom (relativeFrobenius hp hS m hφ A)) ≫
    pullback.fst A.X.hom φ) = (frobeniusTestMap hp hS m hφ T).left ≫ y.val.left
  rw [Category.assoc, relativeFrobenius_fst]
  exact Scheme.comp_iterateFrobenius hp y.val.left
    (Scheme.IsOfCharacteristic.of_hom hS A.X.hom) (Scheme.IsOfCharacteristic.of_hom hS T.hom) m

/-- Under the actual Tate base-change equivalence, the action of relative
Frobenius is test restriction along the absolute Frobenius of the test scheme. -/
theorem rationalBaseChange_relativeFrobenius (x : Rational A T orders) :
    rationalBaseChange φ A T orders
      (rationalMap T orders (relativeFrobenius hp hS m hφ A) x) =
    rationalTestRestrict A orders (frobeniusTestMap hp hS m hφ T) x := by
  induction x using TensorProduct.inductionOn with
  | tmul q x =>
    change q ⊗ₜ[ℤ] GroupScheme.Tate.integralBaseChange φ A.toGrp T orders
      (map T orders (relativeFrobenius hp hS m hφ A) x) =
      q ⊗ₜ[ℤ] GroupScheme.Tate.testRestrict A.toGrp orders (frobeniusTestMap hp hS m hφ T) x
    rw [integralBaseChange_relativeFrobenius]
  | add x y hx hy => simp_all

end Frobenius

section PointIso

variable {S : Scheme.{u}} {Ω Ω' : Type u} [Field Ω] [Field Ω']
    {s : Spec (.of Ω) ⟶ S} {t : Spec (.of Ω') ⟶ S}
    {hs : ∀ Y : Cover S, Finite (Fiber s Y)}
    {ht : ∀ Y : Cover S, Finite (Fiber t Y)}
    (htor : TorsionFiniteEtaleStatement.{u}) (A : AbelianScheme S)
    (orders : ℕ → Prop) (hu : ∀ n : GroupScheme.Tate.Index orders, IsUnit (n.val : Γ(S, ⊤)))
    (e : Over.mk s ≅ Over.mk t)

private theorem integralTransport_pointIso (x : Integral A (Over.mk s) orders) :
    integralTransport htor A orders hu (fiberFunctorPointIso (hs := hs) (ht := ht) e) x =
      GroupScheme.Tate.testRestrict A.toGrp orders e.inv x := by
  apply Subtype.ext
  funext i
  change levelTransport htor A i.val i.property.1 (hu i)
    (fiberFunctorPointIso (hs := hs) (ht := ht) e) (x.val i) =
      GroupScheme.Tate.levelRestrict A.toGrp e.inv i.val (x.val i)
  obtain ⟨y, hy⟩ := (kernelLevelEquiv A (Over.mk s) i.val).surjective (x.val i)
  rw [← hy, levelTransport_kernel, GroupScheme.Tate.levelRestrict_kernelLevelEquiv,
    fiberFunctorPointIso_hom_app]

/-- On the Tate module, the path from an isomorphism of points acts by
precomposition with the inverse isomorphism. -/
theorem rationalTransport_pointIso (x : Rational A (Over.mk s) orders) :
    rationalTransport htor A orders hu (fiberFunctorPointIso (hs := hs) (ht := ht) e) x =
      rationalTestRestrict A orders e.inv x := by
  induction x using TensorProduct.inductionOn with
  | tmul q x =>
    rw [rationalTransport_tmul, rationalTestRestrict, GroupScheme.Tate.rationalTestRestrict_tmul,
      integralTransport_pointIso]
  | add x y hx hy => simp_all

end PointIso

end Langlands.AbelianScheme.Tate
