import Langlands.GroupScheme.FiniteFreeAlgebraUnits

/-! # Commutativity of the unit group scheme of a commutative finite free algebra -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.FiniteFreeAlgebraUnits

/-- The unit group scheme `R_{A/R} 𝔾_m` of a commutative finite free `R`-algebra `A` is
commutative: on `T`-points it is the commutative group `(Γ(T) ⊗[R] A)ˣ`. -/
instance groupScheme_isCommMonObj {R : CommRingCat.{u}} {A : Type u} [CommRing A]
    [Algebra R A] {n : ℕ} (b : Module.Basis (Fin n) R A) : IsCommMonObj (groupScheme b).X :=
  (isCommMonObj_iff_isMulCommutative _).2 fun T =>
    { is_comm := ⟨fun x y => (pointsEquiv b T).injective
        (by rw [map_mul, map_mul]; exact mul_comm (pointsEquiv b T x) (pointsEquiv b T y))⟩ }

/-- `groupScheme_isCommMonObj` over a base written `CommRingCat.of R`. -/
instance groupScheme_isCommMonObj_of {R : Type u} [CommRing R] {A : Type u} [CommRing A]
    [Algebra (CommRingCat.of R) A] {n : ℕ} (b : Module.Basis (Fin n) (CommRingCat.of R) A) :
    IsCommMonObj (groupScheme b).X :=
  groupScheme_isCommMonObj b

/-- `groupScheme_smooth` over a base written `CommRingCat.of R`. -/
instance groupScheme_smooth_of {R : Type u} [CommRing R] {A : Type u} [Ring A]
    [Algebra (CommRingCat.of R) A] {n : ℕ} (b : Module.Basis (Fin n) (CommRingCat.of R) A) :
    Smooth (groupScheme b).X.hom :=
  groupScheme_smooth b

end Langlands.GroupScheme.FiniteFreeAlgebraUnits
