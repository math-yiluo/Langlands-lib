import Langlands.AbelianScheme.StrictHenselianEchelonTwoInertiaReduction
import Langlands.AlgebraicGeometry.FiniteEtale.PointPrecompositionAut

/-! # Base change of rational prime Tate monodromy -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000

universe u

namespace Langlands.AlgebraicGeometry.FiniteEtale

variable {S S' : Scheme.{u}} (b : S' ⟶ S) {Ω : Type u} [Field Ω]
  (t : Spec (.of Ω) ⟶ S')
  (ht : ∀ Y : Cover S', Finite (Fiber t Y))
  (hs : ∀ Y : Cover S, Finite (Fiber (t ≫ b) Y))

/-- Pushing a precomposition loop to the base retains the automorphism of
the field point. -/
theorem fundamentalGroupMap_pointPrecompositionAut
    {a : Spec (.of Ω) ≅ Spec (.of Ω)}
    (ha : a.hom ≫ t = t) (hab : a.hom ≫ (t ≫ b) = t ≫ b) :
    fundamentalGroupMap b t (t ≫ b) rfl ht hs (pointPrecompositionAut (hs := ht) ha) =
      pointPrecompositionAut (hs := hs) hab := by
  apply fundamentalGroup_ext
  intro Y x
  apply Over.OverMorphism.ext
  rw [fundamentalGroupMap_smul_left]
  change ((pointPrecompositionAut (hs := ht) ha).asIso.hom.app ((pullbackFunctor b).obj Y)
    (pullbackFiberEquiv b t (t ≫ b) rfl Y x)).left ≫ pullback.fst Y.obj.hom b =
      ((pointPrecompositionAut (hs := hs) hab).asIso.hom.app Y x).left
  rw [pointPrecompositionAut_app_left, pointPrecompositionAut_app_left,
    Category.assoc, pullbackFiberEquiv_apply_left_fst]

end Langlands.AlgebraicGeometry.FiniteEtale

namespace Langlands.AbelianScheme.Tate.PrimeAdic

open Langlands.AlgebraicGeometry.FiniteEtale

variable {S S' : Scheme.{u}} (b : S' ⟶ S) {Ω : Type u} [Field Ω]
  (t : Spec (.of Ω) ⟶ S')
  (ht : ∀ Y : Cover S', Finite (Fiber t Y))
  (hs : ∀ Y : Cover S, Finite (Fiber (t ≫ b) Y))
  (htor : TorsionFiniteEtaleStatement.{u}) (A : AbelianScheme S)
  (p : ℕ) [Fact p.Prime]
  (hu : ∀ n : ℕ, IsUnit ((p ^ n : ℕ) : Γ(S, ⊤)))
  (hu' : ∀ n : ℕ, IsUnit ((p ^ n : ℕ) : Γ(S', ⊤)))

/-- At a point fixed by a field automorphism, rational Tate base change
intertwines every integer power of the resulting precomposition loops. -/
theorem rationalBaseChange_pointPrecomposition {a : Spec (.of Ω) ≅ Spec (.of Ω)}
    (ha : a.hom ≫ t = t) (hab : a.hom ≫ (t ≫ b) = t ≫ b) (m : ℤ)
    (x : Rational ((AbelianScheme.baseChange b).obj A) (Over.mk t) p) :
    rationalBaseChange b A (Over.mk t) p
        (rationalMonodromy t ht htor ((AbelianScheme.baseChange b).obj A) p hu'
          (pointPrecompositionAut (hs := ht) ha ^ m) x) =
      rationalMonodromy (t ≫ b) hs htor A p hu
        (pointPrecompositionAut (hs := hs) hab ^ m)
        (rationalBaseChange b A (Over.mk t) p x) := by
  rw [rationalBaseChange_monodromy b t ht hs htor A p hu hu',
    map_zpow, fundamentalGroupMap_pointPrecompositionAut b t ht hs ha hab]

/-- Base change as an equivalence of rational prime Tate modules equipped
with their actions of the fundamental group at the point upstairs. -/
def rationalBaseChangeMonodromyIntertwiner :
    {e : Rational ((AbelianScheme.baseChange b).obj A) (Over.mk t) p ≃ₗ[ℚ_[p]]
        Rational A (Over.mk (t ≫ b)) p //
      ∀ g x, e (rationalMonodromy t ht htor ((AbelianScheme.baseChange b).obj A) p hu' g x) =
        rationalMonodromy (t ≫ b) hs htor A p hu
          (fundamentalGroupMap b t (t ≫ b) rfl ht hs g) (e x)} :=
  ⟨rationalBaseChange b A (Over.mk t) p, rationalBaseChange_monodromy b t ht hs htor A p hu hu'⟩

end Langlands.AbelianScheme.Tate.PrimeAdic
