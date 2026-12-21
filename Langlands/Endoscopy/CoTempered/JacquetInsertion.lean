import Langlands.Endoscopy.CoTempered.JacquetSegments

/-! # Insertion of nested segments into a highly non-tempered standard module -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification ECR ECR.NegativePacking JacquetSegments
open SmoothRep
universe g r l a v

namespace JacquetInsertion
variable {Λ : Type l}

/-- A list enumerating the positive segments of the removed part. -/
def front (ρ : Λ) (d k s : ℕ) : List (HalfSegment Λ) :=
  List.replicate (k-1) (seg ρ d 0) ++ [seg ρ d s]

/-- No segment of the retained data starts at or above `(d-1)/2` on the
removal line. -/
def Below (ρ : Λ) (d : ℕ) (m : HalfMultisegment Λ) : Prop :=
  ∀ j ∈ m, (halfLine ρ).same j → (halfLine ρ).lo j < (((d : ℤ) - 1 : ℤ) : ℝ) / 2

/-- Induction and duality data with fixed smaller irreducible `π'` and
fixed tempered part `τ`. At index `i` the last long negative segment has
length `i+1`, followed by the remaining singleton factors. -/
structure Model (S : StandardModules.{g,r,l} Λ) (G : LocalGroup.{g})
    {G' K : LocalGroup.{g}} (π' : G'.Irr.{g,r}) (τ : K.Irr.{g,r})
    (m : HalfMultisegment Λ) (ρ : Λ) (d k s : ℕ) where
  Y : ℕ → SmoothRep.{0,g,a} ℂ G.X
  step : ∀ i, i < s → ∃ f : (Y (i+1)).representation.IntertwiningMap (Y i).representation,
    Function.Injective f
  socle : ∃ z : G.Irr.{g,r}, Occurs z (Y s)
  θ : G.X ≃ₜ* G.X
  fixed : ∀ z : G.Irr.{g,r}, Nonempty ((twistedDual θ (G.model z)).Equiv (G.model z).representation)
  C : List (HalfSegment Λ) → SmoothRep.{0,g,v} ℂ G.X
  induce : ∀ L : S.Induced G' K m, Antitone (fun j => (L.seg j).mid) →
    ∀ q : (L.ind τ).IntertwiningMap (G'.model π').representation, Function.Surjective q →
    ∃ f : (C (front ρ d k s ++ List.ofFn L.seg)).representation.IntertwiningMap
      (twistedDual θ (Y s)), Function.Surjective f
  swap : ∀ b c, (halfLine ρ).CanSwap b c → ∀ u v,
    Nonempty ((C (u ++ b :: c :: v)).representation.Equiv (C (u ++ c :: b :: v)).representation)
  standard : ∀ l : List (HalfSegment Λ),
    (l : Multiset (HalfSegment Λ)) = m + removed ρ d k s → (halfLine ρ).Ordered l →
    ∀ L : S.Induced G K (m + removed ρ d k s), Antitone (fun j => (L.seg j).mid) →
      Nonempty ((C l).representation.Equiv (L.ind τ))

end JacquetInsertion
open JacquetInsertion

/-- At a common tempered part, the larger highly non-tempered member embeds
into the ordered negative induction with the smaller member as tail. -/
def JacquetInsertionStatement : Prop :=
  ∀ {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {G G' K : LocalGroup.{g}}
    (π : G.Irr.{g,r}) (π' : G'.Irr.{g,r}) (τ : K.Irr.{g,r})
    (m : HalfMultisegment Λ) (ρ δ : Λ) (d k s : ℕ) (b n : ℕ+),
    2 ≤ d → 0 < k → δ ≠ ρ → Below ρ d m →
    S.IsStandardModule π ((m + removed ρ d k s).hnt δ b n) τ →
    S.IsStandardModule π' (m.hnt δ b n) τ →
    ∀ M : Model.{g,r,l,a,v} S G π' τ (m.hnt δ b n) ρ d k s,
      ∃ f : (G.model π).representation.IntertwiningMap (M.Y 0).representation, Function.Injective f

end Langlands.Endoscopy.CoTempered
