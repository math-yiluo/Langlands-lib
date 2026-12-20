import Langlands.Endoscopy.CoTempered.BadInduction

/-! # The common standard module shift on the two vertical inductions -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification StandardModules
open scoped Classical

universe g r l v o

/-- A nonempty finite splitting with the prescribed class in the free complex
vector space on admissible irreducible classes. -/
def SplitClass (K : LocalGroup.{g}) {V : Type v} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ K.X V) (v : K.Irr.{g,r} →₀ ℂ) : Prop :=
  ∃ (J : Type o) (_ft : Fintype J) (_ : Nonempty J) (c : J → K.Irr.{g,r}),
    Nonempty (Summands π (fun j => (K.model (c j)).representation)) ∧
      v = ∑ j, Finsupp.single (c j) 1

/-- Models for the discarded GL representation and its zero-midpoint part.
The Tadić occurrence criterion is imposed on the models before choosing any
members of the smaller or larger packets. -/
structure VerticalInduction {Λ : Type l} {S : StandardModules.{g,r,l} Λ}
    {k : ℕ} {d : HalfMultisegment Λ} (D : S.GLModel k d)
    (H H₀ K K₀ : LocalGroup.{g}) where
  full : ParabolicModel H.X ((S.linear k).X × H₀.X)
  central : S.Induced K K₀ (centralPart d)
  tadic : TadicOccurrence D full central

/-- Read the multiplicities of the central induction, and lift the standard
module for every contributing tempered class when the full induction is
irreducible. -/
def GoodPartStandardStatement : Prop :=
  ∀ {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {k : ℕ} {d : HalfMultisegment Λ}
    (D : S.GLModel k d) {H H₀ K K₀ : LocalGroup.{g}} (A : VerticalInduction D H H₀ K K₀)
    (τ₀ : K₀.Irr.{g,r}) (v : K.Irr.{g,r} →₀ ℂ),
    SplitClass.{g,r,_,o} K (A.central.ind τ₀) v →
      (∀ σ, ∃ n : ℕ, v σ = n) ∧ (∃ σ, v σ ≠ 0) ∧
      ∀ (γ : (S.linear k).Irr.{g,r}) (π₀ : H₀.Irr.{g,r}) (m : HalfMultisegment Λ)
        (π : H.Irr.{g,r}), D.Head γ → S.IsStandardModule π₀ m τ₀ →
        Nonempty ((singleInd A.full γ π₀).Equiv (H.model π).representation) →
        ∀ σ, v σ ≠ 0 → CentralMember A.central τ₀ σ ∧ S.IsStandardModule π (m + S.positive d) σ

end Langlands.Endoscopy.CoTempered
