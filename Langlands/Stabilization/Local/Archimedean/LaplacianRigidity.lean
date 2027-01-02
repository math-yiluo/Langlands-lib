import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic

/-! # Rigidity of a decaying matrix of differential operators commuting with the Laplacian -/

noncomputable section
open Filter Set Topology

namespace Langlands.Stabilization.Local.Archimedean

universe w v r

/-- Normal order in one unit direction in a chamber. `V` collects the transverse
symbols, including all matrix entries. `ray` evaluates one scalar coefficient on
a translate of the chosen one-parameter subgroup. -/
structure LaplacianChart (O : Type w) [Ring O] where
  V : Type v
  [group : AddCommGroup V]
  R : Type r
  coeff : O →+ ℕ → V
  finiteOrder : ∀ A, ∃ n, ∀ m, n ≤ m → coeff A m = 0
  unique : ∀ A, (∀ m, coeff A m = 0) → A = 0
  d : O
  transverse : O
  D : V →+ V
  shift : ∀ A m, coeff (A * d) (m + 1) = coeff A m
  leibniz : ∀ A m, coeff (d * A) m = D (coeff A m) + coeff (A * d) m
  preserve : ∀ A m, coeff A m = 0 → coeff (transverse * A - A * transverse) m = 0
  ray : R → ℝ → V →+ ℂ
  separate : ∀ v, (∀ i, ray i 0 v = 0) → v = 0
  along : ∀ v i, ∀ᶠ t in atTop, HasDerivAt (fun x => ray i x v) (ray i t (D v)) t
  clear : ∀ v i, ∃ p q : ℝ → ℂ, AnalyticOnNhd ℝ p univ ∧ q 0 ≠ 0 ∧
    p 0 = q 0 * ray i 0 v ∧ ∀ᶠ t in atTop, p t = q t * ray i t v

attribute [instance] LaplacianChart.group

namespace LaplacianChart
variable {O : Type w} [Ring O] (C : LaplacianChart.{w,v,r} O)

def laplace : O := C.d * C.d + C.transverse

/-- The coefficient condition of IX.1.3(ii) restricted to the chosen rays. -/
def Decays (A : O) : Prop :=
  ∀ m i, Tendsto (fun t => C.ray i t (C.coeff A m)) atTop (𝓝 0)

end LaplacianChart

/-- The commutator argument in IX.2.5 (4)–(8), with decay used during
induction on the degree in a single direction. -/
def LaplacianRigidityStatement : Prop :=
  ∀ {O : Type w} [Ring O] (C : LaplacianChart.{w,v,r} O) (A : O),
    C.laplace * A = A * C.laplace → C.Decays A → A = 0

end Langlands.Stabilization.Local.Archimedean
