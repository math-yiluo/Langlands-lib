import Langlands.Stabilization.Local.Archimedean.RealWallCalculus
import Langlands.Stabilization.Local.Archimedean.RealWallAverage

/-! # Stable real jumps and induction on the dimension of the group -/

noncomputable section
set_option autoImplicit false
open Filter Set
open scoped Topology ContDiff Classical
namespace Langlands.Stabilization.Local.Archimedean

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "P" => MvPolynomial (Fin n) ℂ

def RealWall.baseJump (W : RealWall n) : ℂ := 2 * Real.pi * Complex.I * W.length

/-- One split conjugacy class with its compact lifts. Coordinates on the
split Cartan have already been pulled back by the conjugating element. -/
structure OrdinaryFibre (W : RealWall n) where
  I : E → ℂ
  L : E → ℂ
  c : Bool
  Q : Type
  [fq : Fintype Q]
  card : Fintype.card Q = 2 ^ c.toNat
  Hc : Q → E
  cayley : Q → (P ≃ₗ[ℂ] P)
  K : Q → E → ℂ

attribute [instance] OrdinaryFibre.fq

namespace OrdinaryFibre
variable {W : RealWall n} (Y : OrdinaryFibre W)

def wall (i : Y.Q) : RealWall n := { W with splitClass := Y.c, Hc := Y.Hc i, cayley := Y.cayley i }

def compact (U : P) (i : Y.Q) : ℝ → ℂ := (Y.wall i).compactRay U (Y.K i)

def Arthur : Prop := ∀ i, ∃ D : ArthurWall n, D.Boundary (Y.wall i) ∧
  D.Normalization (Y.wall i) Y.I Y.L (Y.K i)

end OrdinaryFibre

/-- The three stable orbital functions, in split and compact coordinates,
with the dual centre quotient of IX.4.2, p. 1027. -/
structure StableWall (n : ℕ) where
  W : RealWall n
  T : Type
  [group : Group T]
  [finite : Fintype T]
  I : EuclideanSpace ℝ (Fin n) → ℂ
  L : EuclideanSpace ℝ (Fin n) → ℂ
  K : EuclideanSpace ℝ (Fin n) → ℂ

attribute [instance] StableWall.group StableWall.finite

namespace StableWall
variable (D : StableWall n)

def modified : E → ℂ := D.W.modified D.I (fun x => wallIndex D.T * D.L x)

def coefficient : ℂ := D.W.baseJump * wallIndex D.T

def Jump : Prop := D.W.JumpFormula D.modified D.K D.coefficient

/-- Local geometric and transfer data for one step of the stable recursion.
`S` omits the identity and `coset` records the image in the larger Levi
quotient. `weight` includes the auxiliary character and the endoscopic index. -/
structure Chart {H : Type} (rows : H → StableWall n) where
  Y : Type
  S : Type
  Z : Type
  [fy : Fintype Y]
  [fs : Fintype S]
  [fz : Fintype Z]
  ordinary : Y → OrdinaryFibre D.W
  child : S → H
  coset : S → D.T
  weight : S → E → ℂ
  xi : S → E → E
  symbol : S → P → P
  ratio : Z → D.T → ℂ
  compactInner : Z → P → ℝ → ℂ
  regular : Set E
  phi : E → ℂ

attribute [instance] Chart.fy Chart.fs Chart.fz

namespace Chart
variable {D} {H : Type} {rows : H → StableWall n} (A : Chart D rows)

def subrow (s : A.S) := rows (A.child s)

def splitOrdinary (y : A.Y) := D.W.modified (A.ordinary y).I (A.ordinary y).L

def splitStable (s : A.S) (x : E) := A.weight s x * (A.subrow s).modified (A.xi s x)

def block (t : D.T) (f : A.S → ℂ) := ∑ s, if A.coset s = t then f s else 0

def logTerm (s : A.S) (x : E) :=
  A.weight s x * (wallIndex (A.subrow s).T * (A.subrow s).L (A.xi s x))

def compactTerm (s : A.S) (U : P) (r : ℝ) := A.weight s D.W.point *
  (wallIndex (A.subrow s).T * (A.subrow s).W.compactRay (A.symbol s U) (A.subrow s).K r)

/-- The unmodified stable expansion (3), with the equisingular terms
absorbed into a function smooth through the wall. -/
structure Split : Prop where
  isOpen : IsOpen A.regular
  ray : ∀ᶠ r in 𝓝[≠] (0 : ℝ), D.W.line r ∈ A.regular
  smooth : ∃ v, IsOpen v ∧ D.W.point ∈ v ∧ ContDiffOn ℝ ∞ A.phi v
  phi : ContDiffOn ℝ ∞ A.phi A.regular
  ordinary : ∀ y, ContDiffOn ℝ ∞ (A.splitOrdinary y) A.regular
  stable : ∀ s, ContDiffOn ℝ ∞ (A.splitStable s) A.regular
  recursion : ∀ x ∈ A.regular, D.I x = A.phi x + (∑ y, (A.ordinary y).I x) -
    ∑ s, A.weight s x * (A.subrow s).I (A.xi s x)
  length : ∀ s, (A.subrow s).W.length = D.W.length
  root : ∀ s x, x ∈ A.regular → (A.subrow s).W.root (A.xi s x) = D.W.root x
  parity : ∀ s U, (D.W.reflection U = U →
      (A.subrow s).W.reflection (A.symbol s U) = A.symbol s U) ∧
    (D.W.reflection U = -U → (A.subrow s).W.reflection (A.symbol s U) = -A.symbol s U)
  transport : ∀ s U, ∀ᶠ r in 𝓝[≠] (0 : ℝ), D.W.splitRay U (A.splitStable s) r =
    A.weight s D.W.point * (A.subrow s).W.splitRay (A.symbol s U) (A.subrow s).modified r

/-- The two equisingular transfers for a *single* coset, with the identity
summand restored. The nonsplit terms retain their individual ratios. -/
structure Transfer : Prop where
  logarithm : ∀ x ∈ A.regular, ∀ t : D.T,
    (if t = 1 then wallIndex D.T * D.L x else 0) + A.block t (fun s => A.logTerm s x) =
      wallIndex D.T * ∑ y, (A.ordinary y).L x
  compact : ∀ U, D.W.reflection U = -U → ∀ᶠ r in 𝓝[≠] (0 : ℝ), ∀ t : D.T,
    (if t = 1 then wallIndex D.T * D.W.compactRay U D.K r else 0) +
      A.block t (fun s => A.compactTerm s U r) = wallIndex D.T *
        ((∑ y, ∑ i, (A.ordinary y).compact U i r) + ∑ z, A.ratio z t * A.compactInner z U r)
  pairing : ∀ z, ∃ B : WallPairing D.T, ∀ t,
    A.ratio z t = A.ratio z 1 * (B.character (B.u t) : ℂ)

/-- Chamber extensions supplied by equisingular descent and ordinary
stable orbital integral regularity on the compact Cartan. -/
def CompactRegular (D : StableWall n) : Prop :=
  ∀ U : P, ∃ f g : ℝ → ℂ, ContinuousAt f 0 ∧ ContinuousAt g 0 ∧
    D.W.compactRay U D.K =ᶠ[𝓝[>] (0 : ℝ)] f ∧ D.W.compactRay U D.K =ᶠ[𝓝[<] (0 : ℝ)] g

end Chart

/-- Each nonidentity stable summand belongs to a group of lower dimension. -/
def InductionData {H : Type} (rows : H → StableWall n) (dim : H → ℕ) : Prop :=
  ∀ h, ∃ A : Chart (rows h) rows, (∀ s, dim (A.child s) < dim h) ∧ A.Split ∧ A.Transfer ∧
    (∀ y, (A.ordinary y).Arthur) ∧ Chart.CompactRegular (rows h)

end StableWall

/-- IX.4.2 (i)–(iv) on a system of stable charts. -/
def RealStableJumpStatement : Prop :=
  RealOrdinaryJumpStatement → RealWallAverageStatement → RealWallCalculusStatement →
    ∀ {n : ℕ} {H : Type} (rows : H → StableWall n) (dim : H → ℕ),
    StableWall.InductionData rows dim → ∀ h, (rows h).Jump

end Langlands.Stabilization.Local.Archimedean
