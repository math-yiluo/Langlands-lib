import Langlands.Endoscopy.CoTempered.HighlyNonTempered
import Langlands.Endoscopy.Classification.LocalPacketTemperedness

/-! # Standard modules and highly non-tempered summands with component temperedness

AGIKMS, arXiv:2410.13504v3, §6.4, Definition 6.4.1 and Lemma 6.4.2, pp. 109–110.
Both tempered tails use the criterion of `Classification.LocalGroup.ComponentTempered`.
-/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification
universe t v k i g r o a l

namespace StandardModules
variable {Λ : Type l} (S : StandardModules.{g,r,l} Λ)

/-- The positive, ordered standard module with a component-tempered tail. -/
def IsComponentStandardModule {H K : LocalGroup.{g}} (π : H.Irr.{g,r})
    (m : HalfMultisegment Λ) (τ : K.Irr.{g,r}) : Prop :=
  m.Positive ∧ K.ComponentTempered τ ∧
    ∃ L : S.Induced H K m, Antitone (fun j => (L.seg j).mid) ∧ HasHead (L.ind τ) π

/-- The two parity alternatives of Definition 6.4.1. The standard module
of the inducing representation supplies temperedness of `τ₀` separately. -/
def ComponentHNTTempered (ρ : Λ) (a b : ℕ+) {K₀ K : LocalGroup.{g}}
    (τ₀ : K₀.Irr.{g,r}) (τ : K.Irr.{g,r}) : Prop :=
  K.ComponentTempered τ ∧
    (Even (b : ℕ) → (⟨K, τ⟩ : Σ L : LocalGroup.{g}, L.Irr.{g,r}) = ⟨K₀, τ₀⟩) ∧
    (¬Even (b : ℕ) → ∃ L : S.Induced K K₀ {HalfSegment.central ρ a},
      ∃ ι : (K.model τ).representation.IntertwiningMap (L.ind τ₀), Function.Injective ι)

/-- The doubled positive translates and an allowed tempered tail give the
standard module of this summand. -/
def IsComponentHNT {H K₀ : LocalGroup.{g}} (π : H.Irr.{g,r}) (ρ : Λ) (a b : ℕ+)
    (m₀ : HalfMultisegment Λ) (τ₀ : K₀.Irr.{g,r}) : Prop :=
  ∃ (K : LocalGroup.{g}) (τ : K.Irr.{g,r}),
    S.ComponentHNTTempered ρ a b τ₀ τ ∧ S.IsComponentStandardModule π (m₀.hnt ρ a b) τ

end StandardModules

section
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x : Key K} {p : B.Presentation x}
    {Λ : Type l} {K₀ : LocalGroup.{g}}

/-- The four inputs of Lemma 6.4.2 restricted to one inducing occurrence,
its specified standard datum and the allowed tails. Count group/class pairs
on the supplied models, as in `ExistenceInputs.central`. -/
structure ComponentExistenceInputs (N : p.Counts) (S : StandardModules.{g,r,l} Λ)
    (ρ : Λ) (a b : ℕ+) (d : (B.packet p.residual).Occ)
    (m₀ : HalfMultisegment Λ) (τ₀ : K₀.Irr.{g,r}) : Prop where
  ag : ∀ (H : LocalGroup.{g}) (τ : H.Irr.{g,r}), S.ComponentHNTTempered ρ a b τ₀ τ →
    ∀ s : N.Summand ((B.packet p.residual).label d), (m₀.hnt ρ a b).Positive →
      S.Embeds (N.label _ s) (m₀.hnt ρ a b) τ →
      S.IsComponentStandardModule (N.label _ s) (m₀.hnt ρ a b) τ
  sub : ∀ (H : LocalGroup.{g}) (τ : H.Irr.{g,r}), S.ComponentHNTTempered ρ a b τ₀ τ →
    ∀ s : N.Summand ((B.packet p.residual).label d),
      S.IsComponentStandardModule (N.label _ s) (m₀.hnt ρ a b) τ →
      S.Embeds (N.label _ s) (m₀.hnt ρ a b) τ
  tadic : S.IsComponentStandardModule ((B.packet p.residual).label d) m₀ τ₀ →
    ∀ (H : LocalGroup.{g}) (τ : H.Irr.{g,r}), S.ComponentHNTTempered ρ a b τ₀ τ →
      ∃! s : N.Summand ((B.packet p.residual).label d), S.Embeds (N.label _ s) (m₀.hnt ρ a b) τ
  central : S.IsComponentStandardModule ((B.packet p.residual).label d) m₀ τ₀ → ¬Even (b : ℕ) →
    (∃ (H : LocalGroup.{g}) (τ : H.Irr.{g,r}), S.ComponentHNTTempered ρ a b τ₀ τ) ∧
      {y : Σ H : LocalGroup.{g}, H.Irr.{g,r} | S.ComponentHNTTempered ρ a b τ₀ y.2}.encard ≤ 2
end

/-- Lemma 6.4.2 on a split one-block induction, for either parity and
arbitrary positive Deligne and Arthur lengths. -/
def ComponentHNTExistenceStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    (R : J.Operators) {x : Key K} (p : B.Presentation x), p.t = 1 →
    ∀ (N : p.Counts), R.Splitting p N →
    ∀ {Λ : Type l} (S : StandardModules.{g,r,l} Λ) (ρ : Λ) (a b : ℕ+)
      (d : (B.packet p.residual).Occ) (m₀ : HalfMultisegment Λ) (K₀ : LocalGroup.{g})
      (τ₀ : K₀.Irr.{g,r}), S.IsComponentStandardModule ((B.packet p.residual).label d) m₀ τ₀ →
      ComponentExistenceInputs N S ρ a b d m₀ τ₀ →
      (∃ s : N.Summand ((B.packet p.residual).label d),
        S.IsComponentHNT (N.label _ s) ρ a b m₀ τ₀ ∧
        ∃ ι : ((B.group x).model (N.label _ s)).representation.IntertwiningMap
            (R.ind p ((B.packet p.residual).toSupport d)),
          ∃ κ : (R.ind p ((B.packet p.residual).toSupport d)).IntertwiningMap
            ((B.group x).model (N.label _ s)).representation,
            Function.LeftInverse κ ι) ∧
      (Even (b : ℕ) → ∀ s₁ s₂ : N.Summand ((B.packet p.residual).label d),
        S.IsComponentHNT (N.label _ s₁) ρ a b m₀ τ₀ →
        S.IsComponentHNT (N.label _ s₂) ρ a b m₀ τ₀ → s₁ = s₂) ∧
      {s : N.Summand ((B.packet p.residual).label d) |
        S.IsComponentHNT (N.label _ s) ρ a b m₀ τ₀}.encard ≤ 2

end Langlands.Endoscopy.CoTempered
