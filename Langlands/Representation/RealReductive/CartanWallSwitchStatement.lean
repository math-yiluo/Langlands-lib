import Langlands.Representation.RealReductive.CartanWallFactorStatement
import Langlands.Representation.RealReductive.CoordinateMinorStatement

open Module Langlands.LinearAlgebra.WeightedBasis
set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

namespace RealReductiveGroup.CartanRootFrame

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {h : LieSubalgebra ℝ R.lieAlgebra}
  (B : R.CartanRootFrame h)

/-- The positive subspace for a real functional on the labels. -/
noncomputable def positive (f : Dual ℝ (h →ₗ[ℝ] ℂ)) := Fgt B.b (f ∘ B.root) 0

/-- The principal minor corresponding to the strictly positive labels. -/
noncomputable def positiveMinor (f : Dual ℝ (h →ₗ[ℝ] ℂ)) (T : Module.End ℂ R.complexLieAlgebra) : ℂ :=
  coordinateMinor B.b (fun j => 0 < f (B.root j)) T

/-- The wall functional `d` separates the chambers `f` and `g` at the root
indexed by `i`. The stated conditions involve only the signs of the labels. -/
structure Crosses (i : Fin (finrank ℂ R.complexLieAlgebra))
    (f d g : Dual ℝ (h →ₗ[ℝ] ℂ)) : Prop where
  zero : d (B.root i) = 0
  before : ∀ j, 0 < f (B.root j) ↔ 0 < d (B.root j) ∨ j = i
  after : ∀ j, 0 < g (B.root j) ↔ 0 < d (B.root j) ∨ B.root j = -B.root i

variable {B} {i : Fin (finrank ℂ R.complexLieAlgebra)} (q : B.RootTriple i)

/-- Left multiplier for the ordinary (`false`) or reciprocal (`true`) choice. -/
noncomputable def RootTriple.switch (r : Bool) (s : ℂ) : Module.End ℂ R.complexLieAlgebra :=
  let x := fun t : ℂ => expAd R.complexLieAlgebra (t • B.b i)
  if r then x s⁻¹ * (x (-1) * expAd R.complexLieAlgebra q.F * x (-1)) else x (-s)

/-- The action of a wall crossing on positive spaces, the root coordinate,
and its principal minor. -/
def RootTriple.SwitchLaws (f d g : Dual ℝ (h →ₗ[ℝ] ℂ))
    (T : Module.End ℂ R.complexLieAlgebra) : Prop :=
  let s := q.parameter T
  let z := B.b.repr (T (B.b i)) i
  z ≠ 0 ∧ (∀ X ∈ B.positive d, T X ∈ B.positive d) ∧
  (∀ X ∈ B.positive f, -(B.b.repr (T ⁅X, q.H⁆) i) / 2 = z * B.b.repr X i) ∧
  ∀ r : Bool, (r = true → s ≠ 0) →
    let U := q.switch r s * T
    (∀ x y, U ⁅x, y⁆ = ⁅U x, U y⁆) ∧ B.FixesModuloPositive g U ∧
    B.positiveMinor g U * z ^ 2 = (if r then s ^ 2 else 1) * B.positiveMinor f T

end RealReductiveGroup.CartanRootFrame

/-- Single wall change for a triangular Lie endomorphism. -/
def CartanWallSwitchStatement
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup A G) : Prop :=
  ∀ h : LieSubalgebra ℝ R.lieAlgebra, R.IsThetaStableCartan h →
  ∀ (B : R.CartanRootFrame h) i (q : B.RootTriple i) (f d g : Dual ℝ (h →ₗ[ℝ] ℂ)),
    B.Crosses i f d g → ∀ T : Module.End ℂ R.complexLieAlgebra,
    (∀ x y, T ⁅x, y⁆ = ⁅T x, T y⁆) → B.FixesModuloPositive f T → q.SwitchLaws f d g T

end Langlands.RealReductive
