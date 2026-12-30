import Langlands.GroupScheme.KottwitzRankSignLocalStatement
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-! # A stable isometry criterion for the nonarchimedean rank sign -/

noncomputable section
open AlgebraicGeometry
universe u
namespace Langlands.GroupScheme
namespace KottwitzHilbert

variable {K : Type u} [Field K]

/-- Negate the nonzero lines of the diagonal and give its radical lines weight one. -/
def filled {n : ℕ} (a : Fin n → K) (x : Fin n → K) : K :=
  ∑ i, (coefficient (a i) : K) * x i ^ 2

/-- Adjoin a multiple of a binary norm form through an additive map. -/
def addNorm {X : Type u} {E : Type} [Field E] (f : X → K) (l : E →+ K) (d t : Eˣ)
    (p : X × (E × E)) : K :=
  f p.1 + l ((t : E) * (p.2.1 ^ 2 - (d : E) * p.2.2 ^ 2))

/-- After `k` adjunctions of a binary norm form on the left and a non-norm multiple
on the right, the two functions agree up to an additive homeomorphism. -/
inductive NormStabilization [TopologicalSpace K] :
    {X : Type u} → [AddCommGroup X] → [TopologicalSpace X] → ℕ → (X → K) → (X → K) → Prop
  | isometry {X : Type u} [AddCommGroup X] [TopologicalSpace X] {f g : X → K}
      (T : X ≃ₜ+ X) (hT : ∀ x, f x = g (T x)) : NormStabilization 0 f g
  | step {X : Type u} [AddCommGroup X] [TopologicalSpace X] {k : ℕ} {f g : X → K}
      {E : Type} [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E]
      [IsNonarchimedeanLocalField E] (l : E →+ K) (hl : Continuous l)
      (hs : Function.Surjective l) (d t : Eˣ)
      (ht : ¬ ∃ x y : E, x ^ 2 - (d : E) * y ^ 2 = (t : E))
      (h : NormStabilization k (addNorm f l d 1) (addNorm g l d t)) :
      NormStabilization (k + 1) f g

end KottwitzHilbert
open KottwitzHilbert

/-- For groups which are not quasi-split, the two filled Killing diagonals admit a
norm stabilization whose length agrees in parity with the split-rank difference. -/
def KottwitzRankSignNormCondition : Prop :=
  ∀ {K : Type u} [Field K] [CharZero K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (G : GroupScheme (Spec (CommRingCat.of K)))
    [IsAffineHom G.X.hom] (_ : IsConnectedReductive G) (_ : ¬ IsQuasiSplit G)
    (q : QuasiSplitInnerForm G) [IsAffineHom q.model.X.hom],
    ∃ (n k : ℕ) (a b : Fin n → K), IsKillingDiagonal q.model a ∧ IsKillingDiagonal G b ∧
      (∃ z : ℤ, ((splitRank q.model).toNat : ℤ) - (splitRank G).toNat = k + 2 * z) ∧
      NormStabilization k (filled a) (filled b)

/-- Stable isometry with binary norms suffices for the local sign comparison. -/
def KottwitzRankSignNormReductionStatement : Prop :=
  KottwitzRankSignNormCondition.{u} → KottwitzRankSignLocalStatement.{u}

end Langlands.GroupScheme
