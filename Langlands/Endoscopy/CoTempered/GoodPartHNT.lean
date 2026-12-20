import Langlands.Endoscopy.CoTempered.GoodPartSquare
import Langlands.Endoscopy.CoTempered.HighlyNonTempered
import Langlands.Endoscopy.Classification.LocalSystem
import Langlands.Endoscopy.Packet.Branching

/-! # Transfer of a specified highly non-tempered summand -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet
open scoped Classical

universe u v w i g r o a l t

/-- Use the tempered induction square, induction by the other-type part,
and the standard module criteria to compare the marked summands. -/
def GoodPartHNTStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    (R : D.Operators) {x y : Key K} {p : B.Presentation x} {q : B.Presentation y}
    {N : p.Counts} {M : q.Counts}, R.Realizes p N → R.Realizes q M →
    ∀ {Λ : Type l} (S : StandardModules.{g,r,l} Λ) (ρ : Λ) (a b : ℕ+),
    ExistenceInputs N S ρ a b → ExistenceInputs M S ρ a b →
    ∀ (j : N.Occ) (k : (B.packet q.residual).Occ) (m P : HalfMultisegment Λ)
      {K₀ K₁ : LocalGroup.{g}} (τ₀ : K₀.Irr.{g,r}) (τ₁ : K₁.Irr.{g,r}),
    S.IsStandardModule ((B.packet p.residual).label j.1) (m + P) τ₀ →
    S.IsStandardModule ((B.packet q.residual).label k) m τ₁ →
    ∀ {z z' : Key K} (d : (B.packet z).Occ),
    S.HNTTempered ρ a b τ₀ ((B.packet z).label d) →
    S.IsStandardModule (N.label _ j.2) ((m + P).hnt ρ a b) ((B.packet z).label d) →
    B.TemperedSubset z →
    ∀ (f : (B.P z').family.Full →+ (B.P z).family.Full)
      (V : (B.group z').Irr.{g,r} → (B.group z).Irr.{g,r} →₀ ℂ),
    (∀ l r, (B.P z).block l = (B.P z').block r →
      f ((B.P z').family.gen r) = (B.P z).family.gen l) →
    (B.packet z').Branching (B.packet z) f V →
    (∀ l r, ∃ n : ℕ, V ((B.packet z').label l) ((B.packet z).label r) = n) →
    ∀ (T : K₀.Irr.{g,r} →₀ ℂ) (H : K₀.Irr.{g,r} → (B.group z).Irr.{g,r} →₀ ℂ)
      {ι : Type t} [Fintype ι] (L : ι → (B.packet z').Occ),
    T τ₀ ≠ 0 → (∀ σ, S.HNTTempered ρ a b τ₀ σ → H τ₀ σ ≠ 0) →
    (∀ l, S.HNTTempered ρ a b τ₁ ((B.packet z').label (L l))) →
    InductionSquare T H ((B.packet z').label ∘ L) V →
    ∀ (A : M.Summand ((B.packet q.residual).label k) → (B.group x).Irr.{g,r}),
    (∑ s, Finsupp.single (A s) (1 : ℂ)) =
      (∑ r, Finsupp.single (N.label ((B.packet p.residual).label j.1) r) 1) →
    (∀ s r, A s = N.label ((B.packet p.residual).label j.1) r →
      SamePairing B x y (N.matchOcc ⟨j.1,r⟩) (M.matchOcc ⟨k,s⟩)) →
    (∀ s c n, V ((B.packet z').label c) ((B.packet z).label d) ≠ 0 →
      S.IsStandardModule (M.label _ s) n ((B.packet z').label c) →
      S.IsStandardModule (A s) (n + P) ((B.packet z).label d)) →
    ∃ (s : M.Summand ((B.packet q.residual).label k)) (c : (B.packet z').Occ),
      A s = N.label _ j.2 ∧ V ((B.packet z').label c) ((B.packet z).label d) = 1 ∧
      S.HNTTempered ρ a b τ₁ ((B.packet z').label c) ∧
      S.IsStandardModule (M.label _ s) (m.hnt ρ a b) ((B.packet z').label c) ∧
      S.IsHighlyNonTempered (M.label _ s) ρ a b m τ₁ ∧
      SamePairing B x y (N.matchOcc j) (M.matchOcc ⟨k,s⟩) ∧
      SamePairing B p.residual q.residual j.1 k ∧ SamePairing B z z' d c ∧
      ∃ e : ((B.group y).model (M.label _ s)).representation.IntertwiningMap
          (R.ind q ((B.packet q.residual).toSupport k)),
        ∃ r : (R.ind q ((B.packet q.residual).toSupport k)).IntertwiningMap
          ((B.group y).model (M.label _ s)).representation,
            Function.Injective e ∧ Function.LeftInverse r e

end Langlands.Endoscopy.CoTempered
