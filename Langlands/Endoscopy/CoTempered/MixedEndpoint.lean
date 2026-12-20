import Langlands.Endoscopy.CoTempered.NeighborSign
import Langlands.Endoscopy.ECR.PairDerivative

/-! # Detection by the derivative at the coincident endpoint of AGIKMS §7.6 -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open scoped Classical
universe u v w
namespace MixedEndpoint
variable {U : Type w}

/-- An effective irreducible class in the Grothendieck group. -/
def atom (j : U) : U →₀ ℕ := Finsupp.single j 1

/-- All constituents have the indicated property. -/
def Pure (p : U → Prop) (z : U →₀ ℕ) : Prop := ∀ j, z j ≠ 0 → p j

/-- Data at length `d` after removing the gap above it. `σ` is the residual
base class, `T` its mixed head and `v` a constituent of the tempered induction
with first derivative `T`. The full segment acts by `A` and the standard
module is obtained with `L`. The powers of `F` are undivided. -/
structure Row (F A L R B : Module.End ℕ (U →₀ ℕ)) (temp : U → Prop) (σ T v : U) where
  pair : ECR.PairDerivative F A L R B
  reduced : F (atom T) = 0
  inRow : A (atom σ) v ≠ 0
  previous : F (atom v) = atom T
  commute : L (A (atom σ)) = A (L (atom σ))
  residual : ∃ C₀, L (atom σ) = atom T + C₀ ∧ Pure temp (A C₀)
  inner : Pure (fun j => ¬ temp j) (B (atom T))
  head : U
  positive : ¬ temp head
  others : ∃ C, L (atom v) = atom head + C ∧ Pure temp C ∧
    ((F ^ 3) C = 0 → Pure temp ((F ^ 2) C))
  unique : ∀ w, A (atom σ) w ≠ 0 → L (atom w) head ≠ 0 → w = v

/-- `P` is the chain of divided derivatives of order two down to length
`d` from `n`. `G` induces by the full segment of length `n`. The composition
on the tempered part is expressed with `DerivativeSystem.chain`. -/
structure Gap {W : Type u} (S : DerivativeSystem.{u,v} W) (b : W) (n d : ℕ)
    (ι : S.Rep ↪ U) (F A L G P : Module.End ℕ (U →₀ ℕ)) (σ T : U) : Prop where
  base : P (G (atom σ)) = A (atom σ)
  mixed : P (G (atom T)) = A (atom T)
  commute : ∀ τ, G (atom σ) (ι τ) ≠ 0 → P (L (atom (ι τ))) = L (P (atom (ι τ)))
  lower : ∀ τ, G (atom σ) (ι τ) ≠ 0 → P (atom (ι τ)) =
    (S.chain b n ((n - d) / 2) τ).elim 0 (fun j => atom (ι j))
  full : ∀ τ, A (atom σ) (ι τ) ≠ 0 → ((F ^ 2) (atom (ι τ)) = 0 ↔ S.deriv b d τ = none)
end MixedEndpoint

open MixedEndpoint

/-- For a selected constituent `η` with the indicated Jacquet occurrence,
the inner tempered label descends to the length-`d` constituent whose full
derivative vanishes. This includes the empty gap `n = d`. -/
def MixedEndpointStatement : Prop :=
  ∀ {W : Type u} (S : DerivativeSystem.{u,v} W) {U : Type w} (ι : S.Rep ↪ U)
    (temp : U → Prop) (b : W) (n d : ℕ) (F A L R B G P : Module.End ℕ (U →₀ ℕ))
    (σ T v η : U) (τ : S.Rep),
    2 ≤ d → d ≤ n → n % 2 = d % 2 →
    Nonempty (Row F A L R B temp σ T v) → Gap S b n d ι F A L G P σ T →
    G (atom σ) (ι τ) ≠ 0 → L (atom (ι τ)) η ≠ 0 → G (atom T) η ≠ 0 →
    (F ^ 2) (P (atom η)) ≠ 0 →
    ∃ τ', S.chain b n ((n - d) / 2) τ = some τ' ∧ ι τ' = v ∧ S.deriv b d τ' = none

end Langlands.Endoscopy.CoTempered
