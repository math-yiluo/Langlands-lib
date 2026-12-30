import Langlands.Covering.KazhdanPatterson.KPRankTwoWordAsymptotic
import Langlands.Covering.KazhdanPatterson.KPSignedPacketMomentStatement

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology
namespace Langlands.KazhdanPatterson
open RankTwoMoments

/-- Truncated diagonal expansion with common twist speed at one outside place
on the support of the crossed terms. Only the whole diagonal is required to be
absolutely integrable for each sufficiently large radius. -/
def KPWeylLineExpansion {W : Type} (w : W) (F : ℝ → List (W × ℕ × ℤ) → ℂ) : Prop :=
  ∃ (I : Type) (v : I → ℝ → W → Pair) (s : ℝ) (a b c d : I → ℝ → ℂ),
    (∀ i p, UnitaryLine fun t => v i t p) ∧
    let E := fun (R t : ℝ) => Complex.exp (↑(2 * R * t) * Complex.I)
    let P := fun (R : ℝ) i t => (R : ℂ) * a i t + b i t + E R t * c i t - E (-R) t * d i t
    (∀ i t, c i t ≠ 0 ∨ d i t ≠ 0 →
      RankTwoMoments.trace (v i t w) ^ 2 * det (v i t w) ^ (-1 : ℤ) - 4 = (E s t - E (-s) t)^2) ∧
    (∀ᶠ R in atTop, SeriesIntegrable volume (P R)) ∧
    ∀ l, Tendsto (fun R => lineSum (fun i t => word l (v i t) * P R i t) - F R l) atTop (𝓝 0)

/-- The squared normalized discriminant removes both oscillations in the limit.
An affine comparison thus gives the signed moments on any fibre with distinct
roots at the selected place. -/
def KPRankTwoWeylDifferenceStatement : Prop :=
  ∀ (W : Type) (w : W),
  let Words := List (W × ℕ × ℤ)
  ∀ F : ℝ → Words → ℂ, KPWeylLineExpansion w F →
    LineAsymptotic atTop id (fun R l => F R ((w,4,-2) :: l) - 8 * F R ((w,2,-1) :: l) + 16 * F R l) ∧
    ∀ (G : ℝ → Words → ℂ) (n : ℂ) (B T : Words → ℂ), KPWeylLineExpansion w G → LineTrace B →
      (∀ l, ∃ a : ℂ, Tendsto (fun R : ℝ => F R l - n * G R l - (R : ℂ) * a) atTop (𝓝 (B l - T l))) →
      ∀ (J A : Type) (z : J → W → Pair) (e : J → ℂ) (y : W → Pair) (i : A → J),
        KPDiscreteWordSum z e T → (∀ p, Hermitian (y p)) → y w 0 ≠ y w 1 →
        KPDiscreteWordFibre z e y i → KPDiscreteHeckeMoment W (e ∘ i)

end Langlands.KazhdanPatterson
