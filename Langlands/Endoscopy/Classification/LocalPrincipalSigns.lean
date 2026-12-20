import Langlands.Endoscopy.Classification.StandardDegree
import Langlands.Endoscopy.TwistedAubert.GLChain

/-! # Levi signs for principal twisted transfer in cut coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PrincipalCuts
open TwistedAubert
open scoped Classical
universe u

/-- Number of reversal orbits for a stable cut. -/
def rank {N : ℕ} (s : Cuts N) : ℕ := (s.filter fun j => j ≤ roots N j).card

/-- A cut exactly halfway through the standard representation. -/
def middle {N : ℕ} (s : Cuts N) : Prop := ∃ j ∈ s, j = roots N j

variable {Q : Type u} (G : Index Q)

/-- In the split even case a flag reaching dimension `n-1` determines the
same parabolic on either choice of maximal isotropic extension. -/
def merged (s : Cuts G.degree) : Prop :=
  (∃ n, G = Index.splitEven (n+1)) ∧
    (G.degree = 2 ∨ ∃ j ∈ s, j.val + 2 = (roots G.degree j).val)

/-- Labels of relevant Weyl double cosets in principal coordinates. -/
def weyl (s : Cuts G.degree) : Finset Bool :=
  if middle s then
    match G with
    | .evenO _ none _ => Finset.univ
    | .evenO _ (some _) _ => ∅
    | _ => {false}
  else {false}

abbrev Label := Cuts G.degree × Bool

/-- Index of the ordinary parabolic attached to a cut and Weyl label. -/
def project (s : Cuts G.degree) (b : Bool) : Label G :=
  if merged G s then (s.filter fun j => j ≠ roots G.degree j, false) else (s, b)

/-- One label per standard classical parabolic, using the shorter flag
when the maximal extension does not change the parabolic. -/
def standard : Finset (Label G) :=
  Finset.univ.filter fun q => reflect q.1 = q.1 ∧ q.2 ∈ weyl G q.1 ∧
    ¬ (merged G q.1 ∧ middle q.1)

/-- A residual split SO₂ contributes one more split central direction. -/
def splitRank (q : Label G) : ℕ := rank q.1 + if merged G q.1 then 1 else 0

/-- The weighted form of Xu's (A.3) for the principal cut indices. -/
def SignStatement : Prop :=
  ∀ {Q : Type u} (G : Index Q),
    (∀ (s : Cuts G.degree), reflect s = s → ∀ b ∈ weyl G s, project G s b ∈ standard G) ∧
    ∀ F : Label G → ℂ,
      (∑ s : Cuts G.degree with reflect s = s, (-1 : ℂ) ^ rank s *
        ∑ b ∈ weyl G s, F (project G s b)) =
      ∑ q ∈ standard G, (-1 : ℂ) ^ splitRank G q * F q

end Langlands.Endoscopy.Classification.PrincipalCuts
