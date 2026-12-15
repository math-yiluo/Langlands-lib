import Langlands.Representation.RealReductive.CartanRootGalleryStatement

open Module
set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

namespace RealReductiveGroup.CartanRootFrame

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {h : LieSubalgebra ℝ R.lieAlgebra}
  {B : R.CartanRootFrame h} {f : Dual ℝ (h →ₗ[ℝ] ℂ)}

/-- The multiplier written as a function of its bounded argument, which on
the reciprocal branch is the inverse of the root parameter. -/
noncomputable def RootTriple.multiplier {i} (q : B.RootTriple i) (r : Bool) (t : ℂ) :
    Module.End ℂ R.complexLieAlgebra :=
  let x := fun z : ℂ => expAd R.complexLieAlgebra (z • B.b i)
  if r then x t * (x (-1) * expAd R.complexLieAlgebra q.F * x (-1)) else x (-t)

/-- Iterated single-root changes, their parameters, and the total determinant
identity. Each step uses the ordinary or reciprocal branch so that its
argument is in the closed complex unit disc. -/
structure Gallery.Run (W : B.Gallery f) (T : Module.End ℂ R.complexLieAlgebra) where
  op : ℕ → Module.End ℂ R.complexLieAlgebra
  branch : Fin W.n → Bool
  arg : Fin W.n → ℂ
  param : Fin W.n → ℂ
  diag : Fin W.n → ℂ
  start : op 0 = T
  step : ∀ i, op (i.val + 1) = (W.triple i).multiplier (branch i) (arg i) * op i.val
  read_param : ∀ i, param i = (W.triple i).parameter (op i.val)
  read_diag : ∀ i, diag i = B.b.repr (op i.val (B.b (W.order i).val)) (W.order i).val
  bounded : ∀ i, ‖arg i‖ ≤ 1
  equation : ∀ i, if branch i then param i * arg i = 1 else arg i = param i
  choice : ∀ i, branch i = true ↔ 1 < ‖param i‖
  nonzero : ∀ i, diag i ≠ 0
  triangular : ∀ k ≤ W.n, B.FixesModuloPositive (W.chamber k) (op k)
  lie : ∀ k ≤ W.n, ∀ X Y, op k ⁅X, Y⁆ = ⁅op k X, op k Y⁆
  variation : ∀ i, ∀ X ∈ B.positive (W.chamber i.val),
    -(B.b.repr (op i.val ⁅X, (W.triple i).H⁆) (W.order i).val) / 2 =
      diag i * B.b.repr X (W.order i).val
  product : ‖B.positiveMinor (W.chamber W.n) (op W.n)‖ * (∏ i, ‖diag i‖) ^ 2 =
    ‖B.positiveMinor f T‖ * (∏ i, max 1 ‖param i‖) ^ 2

end RealReductiveGroup.CartanRootFrame

/-- A full gallery admits bounded multipliers with a telescoping determinant
formula and prescribed variations along positive directions. -/
def CartanGalleryProductStatement
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup A G) : Prop :=
  ∀ h : LieSubalgebra ℝ R.lieAlgebra, R.IsThetaStableCartan h →
  ∀ (B : R.CartanRootFrame h) (f : Dual ℝ (h →ₗ[ℝ] ℂ)) (W : B.Gallery f)
    (T : Module.End ℂ R.complexLieAlgebra), (∀ X Y, T ⁅X, Y⁆ = ⁅T X, T Y⁆) →
      B.FixesModuloPositive f T → Nonempty (W.Run T)

end Langlands.RealReductive
