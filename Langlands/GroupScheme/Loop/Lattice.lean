import Mathlib.RingTheory.LaurentSeries
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Finiteness.Basic

/-! # Lattices in Laurent series modules -/

noncomputable section

universe u v

namespace Langlands.GroupScheme.Loop

/-- Columns on the punctured disc. -/
abbrev Columns (r : ℕ) (A : Type u) [CommRing A] := Fin r → LaurentSeries A

/-- Disc submodules of the punctured disc module. -/
abbrev DiscSubmodule (r : ℕ) (A : Type u) [CommRing A] :=
  Submodule (PowerSeries A) (Columns r A)

variable {r : ℕ} {A : Type u} [CommRing A] {B : Type v} [CommRing B]

/-- A vector bundle on the disc embedded as a full lattice by a punctured frame. -/
structure IsLattice (L : DiscSubmodule r A) : Prop where
  finite : Module.Finite (PowerSeries A) L
  projective : Module.Projective (PowerSeries A) L
  full : Submodule.span (LaurentSeries A) (L : Set (Columns r A)) = ⊤

/-- Actual lattices, with no choice of disc basis or bound. -/
abbrev Lattice (r : ℕ) (A : Type u) [CommRing A] :=
  {L : DiscSubmodule r A // IsLattice L}

namespace Lattice

/-- The linear inclusion of power series columns into Laurent series columns. -/
def includeDisc (r : ℕ) (A : Type u) [CommRing A] :
    (Fin r → PowerSeries A) →ₗ[PowerSeries A] Columns r A :=
  LinearMap.pi fun i => (Algebra.linearMap (PowerSeries A) (LaurentSeries A)).comp
    (LinearMap.proj i)

/-- The standard lattice as a submodule. -/
def standard (r : ℕ) (A : Type u) [CommRing A] : DiscSubmodule r A :=
  LinearMap.range (includeDisc r A)

/-- Both inequalities with the same bound. The second uses multiplication by `t^N`
to express containment in the upper lattice. -/
def HasBounds (N : ℕ) (L : DiscSubmodule r A) : Prop :=
  (∀ x ∈ standard r A, (PowerSeries.X ^ N : PowerSeries A) • x ∈ L) ∧
  (∀ x ∈ L, (PowerSeries.X ^ N : PowerSeries A) • x ∈ standard r A)

/-- Membership in the bounded part of the lattice functor. -/
def Bounded (N : ℕ) (L : Lattice r A) : Prop := HasBounds N L.val

/-- Apply a map of coefficient rings entry by entry. -/
def mapColumns (f : A →+* B) (x : Columns r A) : Columns r B :=
  fun i => (x i).map f

/-- Extend a disc submodule by taking the disc span of the coefficient images. -/
def extend (f : A →+* B) (L : DiscSubmodule r A) : DiscSubmodule r B :=
  Submodule.span (PowerSeries B) (mapColumns f '' (L : Set (Columns r A)))

/-- Indices for the Laurent coefficients in degrees `-N` through `N-1`. -/
abbrev Index (r N : ℕ) := Fin (N + N) × Fin r

/-- Read off the finite block of coefficients. -/
def block (r N : ℕ) (A : Type u) [CommRing A] : Columns r A →ₗ[A] (Index r N → A) where
  toFun x i := (x i.2).coeff ((i.1.val : ℤ) - N)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Scalar restriction to the coefficients agrees with the constant series action. -/
scoped instance coeffTower : IsScalarTower A (PowerSeries A) (LaurentSeries A) where
  smul_assoc a b x := by
    rw [Algebra.smul_def a b, mul_smul]
    change (HahnSeries.ofPowerSeries ℤ A (PowerSeries.C a)) * (b • x) = a • (b • x)
    rw [HahnSeries.ofPowerSeries_C, HahnSeries.C_mul_eq_smul]

/-- Image of a disc submodule in the block of coefficients. -/
def truncate (N : ℕ) (L : DiscSubmodule r A) : Submodule A (Index r N → A) :=
  (L.restrictScalars A).map (block r N A)

end Lattice
end Langlands.GroupScheme.Loop
