import Langlands.Stabilization.Descent.CoveringChart
import Langlands.GroupScheme.AffinePointCoordinateSmooth
import Langlands.GroupScheme.GaloisPointRational

/-! # Algebraic product tests in the covering chart of MW VII.5.9 -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Global GroupScheme Nonstandard Nonstandard.Local Endoscopy.Weighted Filter
open scoped Classical _root_.Topology Nonstandard.Local ContDiff Manifold

universe u

namespace CoveringDecomposition

variable {F : Type} [Field F] [NumberField F]

/-- Real plots on the local group, tested by all regular coordinates. -/
def Plot (w : InfinitePlace F) (A : LocalPin (.inl w)) (n : ℕ)
    (g : (Fin n → ℝ) → rationalPoints A.group) : Prop :=
  let k := Geometric.AtPlace F (.inl w)
  A.group.CoordinateSmooth (CommAlgCat.of k k)
    (NumberField.InfinitePlace.Completion.extensionEmbedding w) 𝓘(ℝ, Fin n → ℝ)
    (fun x => GaloisPointComparison.rationalCoeffEquiv k A.group (g x))

/-- The smoothness convention before any restriction to compact types. -/
def groupSmooth : (v : Place F) → (A : LocalPin v) → (rationalPoints A.group → ℂ) → Prop
  | .inl w, A, f => ∀ n g, Plot w A n g → ContDiff ℝ ∞ (fun x => f (g x))
  | .inr _, _, f => IsLocallyConstant f

/-- At a finite place the exponential can be continued by a constant
outside a clopen domain. At infinity it must preserve real plots. -/
def regular : (v : Place F) → (A : LocalPin v) → (A.lie → rationalPoints A.group) → Prop
  | .inl w, A, e => ∀ (n : ℕ) (p : (Fin n → ℝ) → A.lie),
      (∀ l : A.lie →ₗ[Geometric.AtPlace F (.inl w)] Geometric.AtPlace F (.inl w),
        ContDiff ℝ ∞ (fun x => NumberField.InfinitePlace.Completion.extensionEmbedding w (l (p x)))) →
      Plot w A n (fun x => e (p x))
  | .inr _, _, e => Continuous e

variable {v : Place F} {A : LocalPin v}

/-- Compact sets on the group give uniform compact bounds on logarithms
when the nilpotent parameter is small. The bound can depend on the compact. -/
def LocalExponential (p : NilParameter A) : Prop :=
  ∃ e : A.lie → rationalPoints A.group, regular v A e ∧
    (∀ X ∈ nilCone A, ∀ᶠ Y in 𝓝 X, ∀ g, IsLieExponential A.group Y g → g = e Y) ∧
    ∀ K : Set (rationalPoints A.group), IsCompact K →
      ∃ L : Set A.lie, IsClosed L ∧ IsCompact L ∧
        ∀ᶠ c in 𝓝 (0 : ℝ), ∀ Y, p.val Y = c → e Y ∈ K → Y ∈ L

abbrev GroupTest (A : LocalPin v) :=
  {f : rationalPoints A.group → ℂ // groupSmooth v A f ∧ HasCompactSupport f}

variable {V : Finset (Place F)} (P : Pins V)

/-- The local factors at all the places of `V`, including infinity. -/
def pureTest (f : ∀ a, GroupTest (P a)) (g : GroupFamily P) : ℂ :=
  ∏ a, (f a).val (g a)

/-- The function realization of the algebraic tensor product of MW VI.1.1. -/
def products : Submodule ℂ (GroupFamily P → ℂ) := Submodule.span ℂ (Set.range (pureTest P))

/-- Pointwise vanishing on the exponential graph near every nilpotent tuple. -/
def zeroGerm : Submodule ℂ (GroupFamily P → ℂ) where
  carrier := {φ | ExpGerm P φ 0}
  zero_mem' := fun _ _ => Eventually.of_forall fun _ _ _ => rfl
  add_mem' := by
    intro φ ψ hφ hψ X hX
    filter_upwards [hφ X hX, hψ X hX] with Y h k g hg
    rw [Pi.add_apply, h g hg, k g hg, Pi.zero_apply, add_zero]
  smul_mem' := by
    intro b φ hφ X hX
    filter_upwards [hφ X hX] with Y h g hg
    rw [Pi.smul_apply, h g hg, Pi.zero_apply, smul_zero]

variable {M : Presentations.{u}} {r : M.Row V}

/-- Conditions on the given group realization and on local coordinates. -/
structure Algebraic (T : CoveringChart.Coordinates r) : Prop where
  realized : LinearMap.range r.model.C.realize ≤ products r.model.P
  localExp : ∀ a, LocalExponential (T.germs.p a)

end CoveringDecomposition

open CoveringDecomposition

/-- Restrict first to a single raw test modulo the exponential germ.
For a realization in the product span, give the inputs for the covering charts. -/
def CoveringDecompositionStatement : Prop :=
  (∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    {A : Pinned F} {U : Ordinary.{u} A V} {P : Pins V} (C : Chart U P),
    (∀ f, ∃ ψ, C.Extends f ψ) → ∀ p : ∀ a, NilParameter (P a),
    (∀ a, LocalExponential (p a)) → ∀ φ : U.input.ordinary.Test,
      C.realize φ ∈ products P ⊔ zeroGerm P →
      ∃ (J : Type) (_ : Fintype J) (b : J → ℂ) (f : J → TestFamily P)
        (g : J → U.input.ordinary.Test),
        (∀ j, C.Extends (f j) (g j)) ∧
        ExpGerm P (C.realize (φ - ∑ j, b j • g j)) 0) ∧
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    {M : Presentations.{u}} {r : M.Row V} (T : CoveringChart.Coordinates r), Algebraic T →
      T.Decomposes ∧ (∀ φ, HasCompactSupport (r.model.C.realize φ)) ∧
      (CoveringChartStatement.{u} → T.Products → CoveringGerm.Expands r T.near)

end Langlands.Stabilization.Descent
