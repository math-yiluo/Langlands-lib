import Langlands.Endoscopy.CoTempered.MixedInduction
import Langlands.Endoscopy.CoTempered.NeighborSign

/-! # Block replacement in the last inductive case of AGIKMS §7.6 -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered

universe w

/-- The two endpoint lengths are `d = 2x+1` and `t = 2y+1`. The multiplicity
at `d` is `k+2`. The GL block is on the discrete series side. -/
structure MixedReplacement (W : Type w) where
  φ : Multiset (W × ℕ)
  ρ : W
  d : ℕ
  t : ℕ
  k : ℕ
  dual : W → W
  fixed : dual ρ = ρ
  gl : W × ℕ+
  glFixed : dual gl.1 = gl.1

namespace MixedReplacement
variable {W : Type w}

/-- Arthur blocks in the order Weil class, Deligne dimension, Arthur dimension. -/
abbrev Blocks (W : Type w) := Multiset (W × ℕ+ × ℕ+)

/-- The switch of the two special linear factors. -/
def swap (A : Blocks W) : Blocks W := A.map fun z => (z.1, z.2.2, z.2.1)

/-- Degree in the standard representation. -/
def degree (dim : W → ℕ) (A : Blocks W) : ℕ :=
  (A.map fun z => dim z.1 * z.2.1.val * z.2.2.val).sum

/-- Block coordinates allowing comparison with `DerivativeSystem.param`. -/
def natBlocks (φ : TemperedBlockMultiset W) : Multiset (W × ℕ) :=
  φ.map fun z => (z.1, z.2.val)

/-- For a fixed type, `allowed b r` tests the Weil class with a single
special linear factor of dimension congruent to `r` modulo two. -/
def Restricted (dual : W → W) (allowed : W → ℕ → Prop) (A : Blocks W) : Prop :=
  ∀ z ∈ A, dual z.1 = z.1 ∧ allowed z.1 ((z.2.1.val + z.2.2.val - 1) % 2) ∧
    (z.2.2 = 1 ∨ z.2.2 = 2)

variable (R : MixedReplacement W)

/-- Blocks removed from the given tempered parameter. -/
def removed : Multiset (W × ℕ) := Multiset.replicate (R.k + 1) (R.ρ, R.d) + {(R.ρ, R.t)}

/-- The lower block has formal length zero at `x = 1/2`. -/
def lower : Multiset (W × ℕ) :=
  if 2 < R.d then Multiset.replicate R.k (R.ρ, R.d - 2) else 0

/-- The positive lengths of the tempered parameter of `σ₀'`, followed by
the instruction to adjoin the single mixed block of Lemma 7.6.1. -/
def blocks [DecidableEq W] : MixedBlocks W where
  dual := R.dual
  gl := R.gl
  base := (R.φ - R.removed + R.lower).map fun z => (z.1, z.2.toPNat')
  rho := R.ρ
  fixed := R.fixed
  n := R.d - 2

/-- The two sides of the split in Lemma 7.6.2, before swapping. -/
def plus [DecidableEq W] : Blocks W := {(R.gl.1, R.gl.2, 1)} + R.blocks.residual

def minus : Blocks W := {(R.dual R.gl.1, R.gl.2, 1)}

/-- The smaller ambient parameter `ψ̂'`. -/
def ambient [DecidableEq W] : Blocks W := R.plus + R.minus

/-- The degree of the original tempered residual parameter. -/
def originalDegree (dim : W → ℕ) : ℕ := (R.φ.map fun z => dim z.1 * z.2).sum

/-- Twice the degree of the GL factors extracted in the Jacquet step. -/
def dropDegree (dim : W → ℕ) : ℕ := 2 * (R.k + 1 + (R.t - R.d) / 2) * dim R.ρ

end MixedReplacement

open MixedReplacement

/-- The replacement, its rank, the restriction on Arthur lengths and the
diagonal correction in block coordinates. Only the size hypotheses of
Lemma 7.2.3 needed for this calculation enter the statement. -/
def MixedReplacementStatement : Prop :=
  ∀ {W : Type w} [DecidableEq W] (R : MixedReplacement W)
    (dim : W → ℕ) (allowed : W → ℕ → Prop),
    (∀ z ∈ R.φ, 0 < z.2 ∧ R.dual z.1 = z.1 ∧ allowed z.1 (z.2 % 2)) →
    2 ≤ R.d → R.d ≤ R.t → R.d % 2 = R.t % 2 →
    R.φ.count (R.ρ, R.d) = R.k + 2 → (R.ρ, R.t) ∈ R.φ → 0 < dim R.ρ →
    R.removed ≤ R.φ ∧
    natBlocks R.blocks.base + R.removed = R.φ + R.lower ∧
    (∀ j, R.d ≤ j → j < R.t → (R.ρ, j) ∈ R.φ → (R.ρ, j) ∈ natBlocks R.blocks.base) ∧
    0 < R.dropDegree dim ∧
    degree dim R.blocks.residual + R.dropDegree dim = R.originalDegree dim ∧
    degree dim (swap R.ambient) = degree dim R.ambient ∧
    degree dim R.ambient + R.dropDegree dim = R.originalDegree dim + 2 * dim R.gl.1 * R.gl.2.val ∧
    Restricted R.dual allowed R.blocks.residual ∧
    (allowed R.gl.1 (R.gl.2.val % 2) → Restricted R.dual allowed R.ambient) ∧
    ((R.gl.1 = R.ρ → R.gl.2.val % 2 = R.d % 2) →
      correction (natBlocks (R.blocks.extend R.blocks.diagonal)) R.gl.1 R.gl.2.val =
        correction R.φ R.gl.1 R.gl.2.val)

end Langlands.Endoscopy.CoTempered
