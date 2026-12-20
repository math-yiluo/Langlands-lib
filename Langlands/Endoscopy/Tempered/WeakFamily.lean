import Langlands.Endoscopy.Real.RestrictedTrace
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.ZMod.Basic

/-! # Archimedean tests for a family generated in smaller degrees -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered.WeakGlobalization

open NumberField Parameter Parameter.GlobalGL Real.RestrictedTrace

universe k u

/-- Orthogonal has tag `false`, symplectic has tag `true`. In the unitary
case these are the two conjugate signs of the standard image. -/
def dualShape (b : Bool) : Shape := if b then .symplectic else .orthogonal

/-- Real Weil lines and planes, or angular characters over the complex field. -/
inductive Atom where
  | line (sign : Bool)
  | plane (weight : ℕ)
  | angular (weight : ℤ)
  deriving DecidableEq

variable {P : Setting.{k,u}}

abbrev Generator (P : Setting) := {b : Block P.C.Class // b ∈ P.seed}

/-- Decomposition is on local classes, so a repeated local class always has
one and the same decomposition. -/
structure Spectrum (P : Setting) where
  pieces : InfinitePlace P.K → Block (LocalLabel .archimedean P.W) → Multiset Atom
  sign : Generator P → Bool
  target : ∀ v, P.Local v → Bool

namespace Spectrum
variable (A : Spectrum P)

def parts (v : InfinitePlace P.K) (i : Generator P) : Multiset Atom :=
  A.pieces v ⟨i.val.m, P.component v i.val.m i.val.label, i.val.n⟩

def Isolated (v : InfinitePlace P.K) (i : Generator P) (a : Atom) : Prop :=
  a ∈ A.parts v i ∧ ∀ j, a ∈ A.parts v j → j = i

def count (p : P.Lift) (v : InfinitePlace P.K) (a : Atom) : ℕ :=
  ((P.atInfinity p v).bind (A.pieces v)).count a

/-- Constraints on the simple blocks only. The marked real place may depend on the line. -/
structure Prescription : Prop where
  nonempty : P.V.Nonempty
  complex : P.series = .mok → IsTotallyComplex P.E
  smaller : ∀ i : Generator P, i.val.degree < P.N
  fixed : ∀ i : Generator P, dualBlock P.C i.val = i.val
  distinct : ∀ v ∈ P.V, ∀ i, (A.parts v i).Nodup
  planes : P.series = .arthur → ∀ v ∈ P.V, ∀ i : Generator P, i.val.degree ≠ 1 →
    ∃ n, A.Isolated v i (.plane n)
  lines : P.series = .arthur → ∀ i : Generator P, i.val.degree = 1 → A.sign i = false ∧
    ∃ v ∈ P.V, A.parts v i = {.line true} ∧ ∀ j, j ≠ i → .line true ∉ A.parts v j
  angular : P.series = .mok → ∀ v ∈ P.V, ∀ i, ∃ n, A.Isolated v i (.angular n)

/-- Parity rules for a square-integrable global image and any local image,
including unbounded images. The last field is the even multiplicity rule
for a representation of the opposite type. -/
structure ImageRules : Prop where
  arthur : P.series = .arthur → ∀ p, P.InFamily p → Elliptic P.C (P.standard p) →
    ∀ b, (∀ i : Generator P, i.val ∈ P.standard p → A.sign i = b) →
    P.shape (P.datum p) = dualShape b
  localArthur : P.series = .arthur → ∀ v ∈ P.V, ∀ H, (P.localShape v H).Simple →
    P.localShape v H = dualShape (A.target v H)
  mok : P.series = .mok → ∀ p, P.InFamily p → Elliptic P.C (P.standard p) →
    ∀ b, (∀ i : Generator P, i.val ∈ P.standard p → A.sign i = b) →
    ∀ v ∈ P.V, (P.localShape v (P.atPlace v (P.datum p))).Simple ∧
      A.target v (P.atPlace v (P.datum p)) = b
  localMok : P.series = .mok → ∀ v ∈ P.V, ∀ H J, (P.localShape v H).Simple →
    (P.localShape v J).Simple → A.target v H = A.target v J → H = J
  opposite : ∀ p, P.InFamily p → ∀ v ∈ P.V, ∀ H, (P.localShape v H).Simple →
    ∀ q, (P.fibre v H).represents q (P.atInfinity p v) →
    ∀ i a, a ∈ A.parts v i → A.sign i ≠ A.target v H → Even (A.count p v a)

/-- Coordinates on a repeated isotypic summand of one factor. The first
torus coordinate is fixed by a Borel lift except for a reflection on O(2).
`read` takes the determinant of the indicated local even orthogonal factor. -/
structure Axis (p : P.Lift) (i : Generator P) (b : Bool) (m : ℕ) where
  cochar : ℂˣ → (P.diagram p).T
  injective : Function.Injective cochar
  det : (P.diagram p).globalMap.R →* Multiplicative (ZMod 2)
  action : ∀ w t, (P.diagram p).act w (cochar t) =
    if m = 2 ∧ A.sign i = b ∧ det w ≠ 1 then cochar t⁻¹ else cochar t
  read : m = 2 → A.sign i = b → ∀ v ∈ P.V, ∀ a, A.Isolated v i a →
    ∃ d : ((P.diagram p).localMap v).R →* Multiplicative (ZMod 2),
      ∀ x, d (((P.diagram p).localMap v).project ((P.diagram p).specialize v x)) =
        det ((P.diagram p).globalMap.project x)

/-- Split the multiplicity between factors of the two types. A bad-parity
summand has a symplectic multiplicity space. -/
structure Coordinates (p : P.Lift) where
  mult : Generator P → Bool → ℕ
  total : ∀ i, mult i false + mult i true = (P.standard p).count i.val
  even : ∀ i b, A.sign i ≠ b → Even (mult i b)
  axes : ∀ i b, 2 ≤ mult i b → A.Axis p i b (mult i b)

/-- The stronger quantifiers at nonsplit complex places are retained. -/
structure Tests : Prop extends P.ArchTests where
  mokB : P.series = .mok → ∀ p, P.InFamily p → Elliptic P.C (P.standard p) →
    ∀ v ∈ P.V, P.Excludes p v
  mokC : P.series = .mok → ∀ p, P.InFamily p → Finite (Subgroup.center (P.centralizer p)) →
    ¬ Elliptic P.C (P.standard p) → ∀ v ∈ P.V, (P.diagram p).KernelTest v

end Spectrum

/-- The fixed degree family tests for weak intertwining, without square-integrable
membership of the chosen parameter. -/
def WeakFamilyStatement : Prop :=
  ∀ {P : Setting.{k,u}} (A : Spectrum P), A.Prescription → A.ImageRules →
    (∀ p, P.InFamily p → Finite (Subgroup.center (P.centralizer p)) →
      Nonempty (A.Coordinates p)) → Spectrum.Tests (P := P)

end Langlands.Endoscopy.Tempered.WeakGlobalization
