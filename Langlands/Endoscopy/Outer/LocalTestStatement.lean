import Langlands.Endoscopy.Outer.OrbitalModel
import Langlands.Endoscopy.Outer.DescentStatement
import Mathlib.Topology.MetricSpace.Ultra.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # A local test on the negative orthogonal component -/

noncomputable section
namespace Langlands.Endoscopy.Outer
open Langlands.Endoscopy.Classification HarmonicAnalysis MeasureTheory Filter
open scoped ENNReal

universe g o r

variable {F : Type g} [NontriviallyNormedField F]
  {L H K : LocalGroup.{g}} {a b : ℕ} {d : Fˣ}

/-- Normalization of the absolute value by the additive modulus. -/
def Normalized (F : Type g) [NontriviallyNormedField F] : Prop :=
  letI := borel F
  ∃ μ : Measure F, μ.IsAddHaarMeasure ∧ ∀ c : Fˣ, ∀ S : Set F, MeasurableSet S →
    μ ((fun x => c.val * x) '' S) = ENNReal.ofReal ‖c.val‖ * μ S

abbrev BC (e : SplitBC.Family) (n : ℕ) (F : Type g) [NontriviallyNormedField F] :=
  ↥(skewSpace (SplitBC.gram e n F))

abbrev LiePairs (a b : ℕ) (F : Type g) [NontriviallyNormedField F] :=
  {p : BC .sp a F × BC .sp b F //
    Squarefree (Polynomial.X * p.1.val.charpoly * p.2.val.charpoly)}

/-- Scalar used on the split torus of the even orthogonal group, including
the two exceptional diagonal entries of the negative component. -/
def pinnedEntry {n : ℕ} (z : Fin n → Fˣ) : EvenOrthogonal.Index n → F
  | .inl none => 1
  | .inr none => -1
  | .inl (some i) => (z i).val
  | .inr (some i) => (z i)⁻¹.val

/-- The exponential chart, including convergence at the indicated point. -/
def ExpPair {ι : Type} [Fintype ι] [DecidableEq ι] (x y : Matrix ι ι F) : Prop :=
  HasSum (fun m : ℕ => (m.factorial : F)⁻¹ • x ^ m) y

/-- The chosen distribution on the nilpotent cone is carried by the regular
locus. The empty matrix in rank zero is included. -/
def RegularSupport {e : SplitBC.Family} {n : ℕ} (μ : Nilpotents (BC e n F)) : Prop :=
  let N := SplitBC.size e n
  (∀ f : SchwartzBruhat (BC e n F), (∀ X : BC e n F, X.val ^ N = 0 →
    (0 < N → X.val ^ (N - 1) ≠ 0) → f X = 0) → μ.regular f = 0) ∧
  (∀ j (f : SchwartzBruhat (BC e n F)),
    (∀ X : BC e n F, X.val ^ N = 0 → f X = 0) → μ.other j f = 0)

def SpectralSupport {e : SplitBC.Family} {n : ℕ}
    (A : Germs (LiePairs a b F) (BC e n F)) (poly : LiePairs a b F → Polynomial F) : Prop :=
  ∀ t (f : SchwartzBruhat (BC e n F)), (∀ X : BC e n F, X.val.charpoly = poly t →
    f X = 0) → A.orbital t f = 0

/-- Fourier and contraction formulas in the defining matrix representation.
For either family the dimension is `n * (2*n + 1)`. -/
def Calculus {e : SplitBC.Family} {n : ℕ} {T Q : Type g}
    (D : Chart (BC e n F) T Q) (ψ : AddChar F ℂ) (ϖ : Fˣ) : Prop :=
  letI := borel (BC e n F)
  (∃ μ : Measure (BC e n F), μ.IsAddHaarMeasure ∧
    ∀ f X, D.fourier f X =
      ∫ Y, f Y * ψ ((X.val * Y.val).trace / 2) ∂μ) ∧
  (∀ k f X, D.shrink k f X =
    ((‖ϖ.val ^ (2*k)‖ : ℂ) ^ (n * (n+1)))⁻¹ * f ((ϖ.val ^ (2*k))⁻¹ • X)) ∧
  ∀ k, D.scale k = ((‖ϖ.val ^ (2*k)‖ : ℂ) ^ n)⁻¹

namespace Matrices

variable {M : Matrices a b d L H K}

/-- The Lie families, the group lifts and the common coordinate map. -/
structure Descent (M : Matrices a b d L H K) where
  A : Germs (LiePairs a b F) (BC .oddSO (a+b) F)
  B : Germs (LiePairs a b F) (BC .sp a F)
  C : Germs (LiePairs a b F) (BC .sp b F)
  D : Chart (BC .oddSO (a+b) F) (SchwartzBruhat L.X) M.Regular
  E : Chart (BC .sp a F) (SchwartzBruhat H.X) M.Regular
  G : Chart (BC .sp b F) (SchwartzBruhat K.X) M.Regular
  ray : LiePairs a b F → ℕ → LiePairs a b F
  split : LiePairs a b F
  coord : ℕ → M.Regular → Option (LiePairs a b F)
  t : ℕ → M.Regular
  δ : ℕ → L.X
  z : ℕ → Fin (a+b) → Fˣ

namespace Descent

variable (P : M.Descent) (O : M.OrbitalData)

def SplitComparison : Prop :=
  (∀ᶠ k in atTop, M.IsNorm (P.t k) (P.δ k) ∧
    M.source (P.δ k) = Matrix.diagonal (pinnedEntry (P.z k)) ∧
    ExpPair (P.ray P.split k).val.1.val (M.plus (P.t k).val.1) ∧
    ExpPair (P.ray P.split k).val.2.val (M.minus (P.t k).val.2)) ∧
  O.factor.Pinned a b P.t P.δ P.z ∧
  P.A.SplitFormula P.ray P.split (fun k => O.factor.weight (P.t k) (P.δ k)) ∧
  P.B.SplitFormula P.ray P.split (fun _ => 1) ∧
  P.C.SplitFormula P.ray P.split (fun _ => 1)

def Geometric (ϖ : Fˣ) : Prop :=
  RegularSupport P.A.nil ∧ RegularSupport P.B.nil ∧ RegularSupport P.C.nil ∧
  SpectralSupport P.A (fun t =>
    Polynomial.X * t.val.1.val.charpoly * t.val.2.val.charpoly) ∧
  SpectralSupport P.B (fun t => t.val.1.val.charpoly) ∧
  SpectralSupport P.C (fun t => t.val.2.val.charpoly) ∧
  ∀ n t r, P.coord n t = some r →
    ExpPair ((ϖ.val ^ (2*n)) • r.val.1.val) (M.plus t.val.1) ∧
    ExpPair ((ϖ.val ^ (2*n)) • r.val.2.val) (M.minus t.val.2)

def LieTransfer (ϖ : Fˣ) : Prop :=
  (∀ t k, (P.ray t k).val = (ϖ.val ^ (2*k)) • t.val) ∧
  P.A.Laws P.ray ∧ P.B.Laws P.ray ∧ P.C.Laws P.ray ∧
  P.B.StableLimit P.ray ∧ P.C.StableLimit P.ray ∧
  P.A.Transfers P.B P.C ∧ (∀ n, P.A.small n = P.B.small n ∩ P.C.small n) ∧
  P.D.FourierTransfer P.E P.G P.A P.B P.C

def LocalLifts (ψ : AddChar F ℂ) (ϖ : Fˣ) : Prop :=
  Calculus P.D ψ ϖ ∧ Calculus P.E ψ ϖ ∧ Calculus P.G ψ ϖ ∧
  P.D.jacobian = ((‖(2 : F)‖ : ℂ) ^ (a+b))⁻¹ ∧
  P.E.jacobian = 1 ∧ P.G.jacobian = 1 ∧
  P.D.Laws P.A.nil ∧ P.E.Laws P.B.nil ∧ P.G.Laws P.C.nil ∧
  (∀ t f, P.D.orbital t f = O.twisted t f) ∧
  (∀ t f, P.E.orbital t f = O.positive t f) ∧
  (∀ t f, P.G.orbital t f = O.negative t f) ∧
  P.D.Inside P.A P.coord ∧ P.E.Inside P.B P.coord ∧ P.G.Inside P.C P.coord ∧
  P.D.Outside P.E P.G P.coord ∧
  (∀ f, ∀ᶠ k in atTop, ∀ x ∈ L.identity, P.D.test k f x = 0)

end Descent
end Matrices

/-- On each family use full character traces for the chosen Haar measure. -/
def evaluates {J : Type o} (π : J → LocalGroup.Irr.{g,r} L) (j : J)
    (f : SchwartzBruhat L.X) : ℂ := L.theta (π j) f

/-- From Lie transfer, individual split factor evaluations, local lifts and
character expansions to one matching triple for arbitrary finite families. -/
def LocalTestStatement : Prop :=
  ∀ {F : Type g} [NontriviallyNormedField F] [LocallyCompactSpace F]
    [IsUltrametricDist F] [CharZero F] {a b : ℕ} {d : Fˣ} {L H K : LocalGroup.{g}}
    {M : Matrices a b d L H K} (O : M.OrbitalData) (P : M.Descent)
    (ψ : AddChar F ℂ) (ϖ : Fˣ) {I J N : Type o} [Finite I] [Finite J] [Finite N]
    (π : I → LocalGroup.Irr.{g,r} L) (σ : J → LocalGroup.Irr.{g,r} H)
    (τ : N → LocalGroup.Irr.{g,r} K) (u : I → ℂ) (v : J → ℂ) (w : N → ℂ),
    Normalized F → Continuous ψ → ψ ≠ 1 → ‖ϖ.val‖ < 1 →
    P.Geometric ϖ → P.SplitComparison O → P.LieTransfer ϖ → P.LocalLifts O ψ ϖ →
    P.D.Expands P.A.nil (evaluates π) (fun j => ((‖(2 : F)‖ : ℂ) ^ (a+b))⁻¹ * u j) →
    P.E.Expands P.B.nil (evaluates σ) v → P.G.Expands P.C.nil (evaluates τ) w →
    ∃ (f : SchwartzBruhat L.X) (h : SchwartzBruhat H.X) (k : SchwartzBruhat K.X),
      (∀ x ∈ L.identity, f x = 0) ∧ O.Matches f h k ∧
      (∀ j, evaluates π j f = u j) ∧ (∀ j, evaluates σ j h = v j) ∧
      (∀ j, evaluates τ j k = w j)

end Langlands.Endoscopy.Outer
