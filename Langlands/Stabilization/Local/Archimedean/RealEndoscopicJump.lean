import Langlands.Stabilization.Local.Archimedean.RealStableJump
import Langlands.Stabilization.Local.Archimedean.RealWallIndices
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Endoscopic jumps on a pair of real Cartan charts -/

noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology ContDiff Classical
namespace Langlands.Stabilization.Local.Archimedean
open Langlands.Endoscopy GeometricTransfer
open scoped RealStable

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "P" => MvPolynomial (Fin n) ℂ

/-- The K-space transfer diagrams at the two levels, with the ambient
parameters above each stable Levi row and their central factor limits. -/
structure WallDiagrams where
  levi : MW.KSpace
  C : KOrbital.Data levi
  Z : KDiagram C
  R : ∀ e i, (C i).Rows (Z.upper e).E
  X : Type
  [top : TopologicalSpace X]
  A : WallInversionChart Z R X
  G : MW.KSpace
  F : KOrbital.Data G
  ambient : KDiagram F
  U : ∀ e i, (F i).Rows (ambient.upper e).E
  V : Type
  [norm : NormedAddCommGroup V]
  [space : NormedSpace ℝ V]
  D : WallFactorChart A ambient U V
  [fs : ∀ j, Fintype (D.S j)]
  [fy : Fintype D.Y]
  T : Type
  [tg : Group T]
  [ft : Fintype T]
  transfer : ∀ e, KOrbital.I C →L[ℂ] (Z.upper e).SI
  d : ∀ j, D.S j → D.Y → ℂˣ
  rep : ∀ j, T → D.S j
  image : ∀ j, D.S j → T

attribute [instance] WallDiagrams.top WallDiagrams.norm WallDiagrams.space
  WallDiagrams.fs WallDiagrams.fy WallDiagrams.tg WallDiagrams.ft

namespace WallDiagrams
variable (B : WallDiagrams)

abbrev Param := Σ j, B.D.S j

def base := B.D.lift B.A.one

def inverse (s : B.Param) : ℂ := (B.d s.1 s.2 B.base : ℂ)⁻¹

structure Compatible : Prop where
  genuine : ∀ e, (B.Z.rows B.R e).IsTransfer (B.transfer e).toLinearMap
  lift : Function.Injective B.D.lift
  section_eq : ∀ j t, B.image j (B.rep j t) = t
  descent : B.D.Descent B.d
  restriction : B.D.Restriction
  pairing : B.D.Paired B.d B.rep

/-- The simultaneous values of the original Levi orbital function and
the normalized transfers at a regular point, including continuous extension. -/
def Evaluation (v : ℂ) (u : B.A.J → ℂ) : Prop :=
  ∃ (x : B.X) (f : KOrbital.I B.C) (g : B.X → ℂ) (h : B.A.J → B.X → ℂ),
    Continuous g ∧ (∀ j, Continuous (h j)) ∧
    (∀ z : B.A.regular, g z = B.A.gamma z B.A.one f) ∧
    (∀ j (z : B.A.regular), h j z = B.A.normalized B.transfer z j f) ∧
    g x = v ∧ (∀ j, h j x = u j)

end WallDiagrams

/-- All split derivatives use the original coordinates. `xi` and `symbol`
transport points and differential operators to the stable chart. -/
structure EndoscopicWall (W : RealWall n) where
  B : WallDiagrams
  H : Type
  dim : H → ℕ
  rows : H → StableWall n
  row : B.Param → H
  kernel : ∀ s, WallKernel B.T (rows (row s)).T
  xi : B.Param → E → E
  symbol : B.Param → P → P
  factorInv : B.Param → E → ℂ
  regular : Set E
  phi : E → ℂ
  values : B.A.J → E → ℂ
  Q : B.D.Y → Type
  [fq : ∀ y, Fintype (Q y)]
  index : B.D.Y → ℕ
  direction : ∀ y, Q y → P → ℝ → ℂ

attribute [instance] EndoscopicWall.fq

namespace EndoscopicWall
variable {W : RealWall n} (A : EndoscopicWall W)

def stable (s : A.B.Param) := A.rows (A.row s)

def coeff (s : A.B.Param) : ℂ := wallIndex (A.kernel s).K₁

def term (s : A.B.Param) (x : E) : ℂ := A.B.A.scale * A.coeff s * A.factorInv s x *
  (A.stable s).modified (A.xi s x)

def weight (s : A.B.Param) := A.B.A.scale * A.coeff s * A.B.inverse s

def larger (s : A.B.Param) (x : E) := A.factorInv s x * (A.stable s).L (A.xi s x)

def compact (s : A.B.Param) (U : P) (r : ℝ) := A.B.inverse s *
  (A.stable s).W.compactRay (A.symbol s U) (A.stable s).K r

def compactTerm (s : A.B.Param) (U : P) (r : ℝ) := A.weight s * ((A.stable s).coefficient *
  (A.stable s).W.compactRay (A.symbol s U) (A.stable s).K r)

def block (f : A.B.Param → ℂ) (j : A.B.A.J) (t : A.B.T) :=
  ∑ s : A.B.D.S j, if A.B.image j s = t then
    (Nat.card (A.kernel ⟨j,s⟩).project.ker : ℂ)⁻¹ * f ⟨j,s⟩ else 0

def column (y : A.B.D.Y) (U : P) (r : ℝ) :=
  ∑ q, (A.index y : ℂ)⁻¹ * A.direction y q U r

/-- Split expansion with the smooth corrections for `log n(s)` absorbed
into `phi`. The singular logarithm has not yet been cancelled. -/
structure Split (I L : E → ℂ) : Prop where
  isOpen : IsOpen A.regular
  ray : ∀ᶠ r in 𝓝[≠] (0 : ℝ), W.line r ∈ A.regular
  smooth : ∃ v, IsOpen v ∧ W.point ∈ v ∧ ContDiffOn ℝ ∞ A.phi v
  phi : ContDiffOn ℝ ∞ A.phi A.regular
  regularity : ∀ s, ContDiffOn ℝ ∞ (A.term s) A.regular
  length : ∀ s, W.length = (A.kernel s).mult * (A.stable s).W.length
  expansion : ∀ x ∈ A.regular, I x = A.phi x + (∑ s, A.term s x) -
    (Real.log |W.root x| : ℂ) * (∑ s, A.B.A.scale * A.coeff s * wallIndex (A.stable s).T *
      (A.stable s).W.length * A.larger s x)
  induction : ∀ x ∈ A.regular, ∀ j t, A.block (fun s => A.larger s x) j t = A.values j x
  evaluation : ∀ x ∈ A.regular, A.B.Evaluation (L x) (fun j => A.values j x)
  parity : ∀ s U, (W.reflection U = U →
      (A.stable s).W.reflection (A.symbol s U) = A.symbol s U) ∧
    (W.reflection U = -U → (A.stable s).W.reflection (A.symbol s U) = -A.symbol s U)
  transport : ∀ s U, ∀ᶠ r in 𝓝[≠] (0 : ℝ), W.splitRay U (A.term s) r =
    A.weight s * (A.stable s).W.splitRay (A.symbol s U) (A.stable s).modified r

/-- Compact regularity and transfer for one coset before averaging. -/
structure Compact (K : E → ℂ) : Prop where
  chambers : ∀ U, ∃ a b, WallLimits (W.compactRay U K) a b ∧ (W.reflection U = -U → b = -a)
  transfer : ∀ U, W.reflection U = -U → ∀ᶠ r in 𝓝[≠] (0 : ℝ), ∀ j t,
    A.block (fun s => A.compact s U r) j t = (A.B.A.root : ℂ) *
      ∑ y, A.B.D.ratio A.B.d A.B.rep y j t * A.column y U r
  lifts : Nonempty (WallLifts (A.Q A.B.base) W.splitClass A.B.A.idx (A.index A.B.base))
  oriented : ∀ U, W.reflection U = -U → ∀ q,
    (A.direction A.B.base q U =ᶠ[𝓝[≠] (0 : ℝ)] W.compactRay U K) ∨
    (A.direction A.B.base q U =ᶠ[𝓝[≠] (0 : ℝ)] (fun r => -W.compactRay U K (-r)))

def Data (W : RealWall n) (I L K : E → ℂ) : Prop :=
  ∃ A : EndoscopicWall W, A.B.Compatible ∧ StableWall.InductionData A.rows A.dim ∧
    A.Split I L ∧ A.Compact K

end EndoscopicWall

/-- MW IX.4.3 on endoscopic charts satisfying the geometric inputs of IX.4.5. -/
def RealEndoscopicJumpStatement : Prop :=
  RealOrdinaryJumpStatement → RealWallAverageStatement → RealWallCalculusStatement →
  RealStableJumpStatement → RealWallInversionStatement → RealWallFactorsStatement →
  RealWallIndicesStatement → ∀ {n : ℕ} (W : RealWall n) I L K,
  EndoscopicWall.Data W I L K → W.JumpFormula (W.modified I L) K W.coefficient

end Langlands.Stabilization.Local.Archimedean
