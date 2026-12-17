import Langlands.Endoscopy.TwistedSpace
import Langlands.Endoscopy.Weighted.EndoscopicLifts

/-! # The two weighted sums on strongly regular support -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

universe u v w t

/-- The comparison on a family of generators, allowing different regular
loci for different induced data. The endoscopic evaluation comes first. -/
def RegularSupportIdentity {I : Type u} (Regular : I → Type v)
    (endoscopic transferred : ∀ i, Regular i → ℂ) : Prop :=
  ∀ i x, endoscopic i x = transferred i x

/-- The sum over elliptic lifts, with stable values pulled back to the
chosen common regular parameter. -/
def endoscopicRegularSum {T : Type t} [CommGroup T] (D : EndoscopicLifts T)
    [Fintype D.inducedElliptic] (stable : D.inducedElliptic → ℂ) : ℂ :=
  ∑ q, (D.coefficient q : ℂ) * stable q

variable {G : Type u} {X : Type v} {R : Type w} [Group G]

/-- One representative of each matching rational Levi conjugacy class.
The matching locus can be empty. -/
structure MatchingRepresentatives (B : TwistedSpace G X) (M : Subgroup G)
    (locus : Set X) (δ : R → X) : Prop where
  mem : ∀ r, δ r ∈ locus
  covers : ∀ x ∈ locus, ∃ r, B.IsConjugate M (δ r) x
  separates : ∀ r r', B.IsConjugate M (δ r) (δ r') → r = r'

/-- `J` includes the square root of the absolute discriminant and uses
the connected centralizer quotient. `Δ` omits the discriminant factor. -/
def transferredRegularSum [Fintype R] (B : TwistedSpace G X) (δ : R → X)
    (connected : R → Subgroup G) (Δ J : R → ℂ) : ℂ :=
  ∑ r, Δ r * J r / ((connected r).relIndex (B.centralizer (δ r)) : ℂ)

/-- The fixed-parameter data of the two sums. The character, torus measures,
and hyperspecial test enter through the supplied normalized values. -/
structure RegularSummands {T : Type t} [CommGroup T] (D : EndoscopicLifts T)
    (B : TwistedSpace G X) (M : Subgroup G) (locus : Set X) (R : Type w) where
  δ : R → X
  reps : MatchingRepresentatives B M locus δ
  connected : R → Subgroup G
  le_full : ∀ r, connected r ≤ B.centralizer (δ r)
  finiteIndex : ∀ r, (connected r).relIndex (B.centralizer (δ r)) ≠ 0
  factor : R → ℂ
  factor_ne : ∀ r, factor r ≠ 0
  integral : R → ℂ
  stable : D.inducedElliptic → ℂ

namespace RegularSummands
variable {T : Type t} [CommGroup T] {D : EndoscopicLifts T}
  {B : TwistedSpace G X} {M : Subgroup G} {locus : Set X}

def endoscopic [Fintype D.inducedElliptic] (S : RegularSummands D B M locus R) : ℂ :=
  endoscopicRegularSum D S.stable

def transferred [Fintype R] (S : RegularSummands D B M locus R) : ℂ :=
  transferredRegularSum B S.δ S.connected S.factor S.integral

end RegularSummands
end Langlands.Endoscopy.Weighted
