import Langlands.Representation.NormalizedIntertwining.Archimedean.RealLeviDistributionTransfer
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviMajorantIntegrability
import Langlands.Representation.NormalizedIntertwining.Archimedean.IntertwiningMajorantIntegrabilityProof

/-! Right-cone exchange of real Levi distributions with the intertwining integral. -/

noncomputable section

open MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear BlockShape Langlands.Archimedean
open Langlands.HarmonicAnalysis (AdditiveHaarMeasure)

set_option backward.isDefEq.respectTransparency false

private local instance (n : ℕ) : MeasurableSpace (unitaryCompact ℝ n) := borel _
private local instance (n : ℕ) : BorelSpace (unitaryCompact ℝ n) := ⟨rfl⟩

variable {N : ℕ} {B : BlockShape N}

namespace RealLeviCharacters

/-- The uniform integrability of Levi majorants of degree up to `L` at `s`. -/
def HasIntegrableLeviMajorants (χ : RealLeviCharacters B) (μ : AdditiveHaarMeasure ℝ)
    (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ) (L : ℕ) : Prop :=
  ∀ (f : inducedKFinite χ.fineBlocks (singletonParameter B s))
    (D : List (Matrix (Fin N) (Fin N) ℝ)), (∀ X ∈ D, X ∈ compactLeviDirections B) →
    D.length ≤ L → ∀ g : Langlands.GeneralLinear N ℝ,
      Integrable (fun x : InversionCoordinates B σ → ℝ =>
        leviSupMajorant ℝ B D f.val ((weylRepresentative ℝ B σ)⁻¹ * inversionRadical ℝ B σ x * g))
        (Measure.pi fun _ => μ.measure)

/-- For a fixed derivative degree, the Levi majorants are integrable throughout a right cone. -/
theorem exists_integrableLeviMajorants (χ : RealLeviCharacters B) (μ : AdditiveHaarMeasure ℝ)
    (σ : Equiv.Perm (Fin B.length)) (L : ℕ) :
    ∃ c : ℝ, ∀ s : Fin B.length → ℂ,
      (∀ ij ∈ permutationInversions B.length σ, c < (s ij.1 - s ij.2).re) →
        χ.HasIntegrableLeviMajorants μ σ s L := by
  let η (l : Fin N) := χ.character (B.indexEquiv.symm l).1 (B.indexEquiv.symm l).2
  choose C α hC using fun l => (GLOneBlock.isSmoothCharacter_real (η l)
    (χ.spec _ _).1 (χ.spec _ _).2.1 (χ.spec _ _).2.2).growth
  let C₀ := ∑ l, |C l|
  let ψ (l : Fin N) (g : Langlands.GeneralLinear 1 ℝ) : ℂ := χ.fineCharacter l g
  have hψ₁ (l : Fin N) : ψ l 1 = 1 := by simp [ψ]
  have hψ (l : Fin N) (f : Langlands.GeneralLinear 1 ℝ → ℂ) (hf : f ∈ (χ.fineBlocks l).KFinite) :
      ∃ c : ℂ, f = c • ψ l := by
    have h := hf.1
    rw [χ.fineBlocks_space] at h
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
    exact ⟨c, hc.symm⟩
  have hg (a : Fin N → ℝˣ) (l : Fin N) : ‖ψ l (singletonLevi ℝ a l)‖ ≤ C₀ * ‖(a l : ℝ)‖ ^ α l := by
    have hdet : Matrix.GeneralLinearGroup.det (singletonLevi ℝ a l) = a l := by
      rw [singletonLevi_apply]
      apply Units.ext
      simp [GeneralLinear.scalar]
    change ‖η l (Matrix.GeneralLinearGroup.det (singletonLevi ℝ a l))‖ ≤ _
    rw [hdet]
    refine (hC l (a l)).trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _))
    exact (le_abs_self _).trans (Finset.single_le_sum (fun p _ => abs_nonneg (C p)) (Finset.mem_univ l))
  obtain ⟨c, hc⟩ := exists_integrable_leviSupMajorant intertwiningMajorantIntegrability.1 μ B σ
    (π := χ.fineBlocks) ψ hψ₁ hψ hg L
  refine ⟨c, fun s hs f D hD hL g => hc s ?_ f.2 D hD hL g⟩
  intro ij hij
  simpa only [Complex.sub_re] using hs ij hij

end RealLeviCharacters

namespace RealLeviDistributions

/-- The largest number of derivative directions in a term of the product distribution. -/
def wordLengthBound (Q : RealLeviDistributions B) : ℕ :=
  Finset.univ.sup fun p : (∀ i, Fin (Q.order i)) => (leviWord B (fun i => Q.words i (p i))).length

theorem wordLength_le (Q : RealLeviDistributions B) (p : ∀ i, Fin (Q.order i)) :
    (leviWord B (fun i => Q.words i (p i))).length ≤ Q.wordLengthBound :=
  Finset.le_sup (f := fun p : (∀ i, Fin (Q.order i)) => (leviWord B (fun i => Q.words i (p i))).length)
    (Finset.mem_univ p)

/-- Suppose `Q` gives a Levi quotient, `L` bounds its derivative word lengths, and the Levi
majorants are integrable through order `L`. If `A` realizes the coarse intertwining integral
and the fine integral of `f` is a smooth function `w`, then `A` on the quotient of `f`
equals the permuted distribution transform of `w`. -/
theorem integral_value_eq (Q : RealLeviDistributions B) (χ : RealLeviCharacters B)
    (μ : AdditiveHaarMeasure ℝ) (σ : Equiv.Perm (Fin B.length)) (π : Blocks ℝ B)
    (hQ : IsLeviQuotient B π χ.fineBlocks Q.words Q.coeff Q.measures)
    (s : Fin B.length → ℂ) {A : InducedMap π s (permutedBlocks σ π) (permutedParameter σ s)}
    (hA : IsIntertwiningIntegral μ σ π s A) {L : ℕ}
    (hL : Q.wordLengthBound ≤ L) (hm : χ.HasIntegrableLeviMajorants μ σ s L)
    (f : inducedKFinite χ.fineBlocks (singletonParameter B s))
    (w : Langlands.GeneralLinear N ℝ → ℂ) (hw : ContMDiff (matrixModel ℝ N) 𝓘(ℝ, ℂ) ∞ w)
    (hI : (fun g => ∫ x : InversionCoordinates B σ → ℝ,
      f.val ((weylRepresentative ℝ B σ)⁻¹ * inversionRadical ℝ B σ x * g)
        ∂(Measure.pi fun _ => μ.measure)) = w) :
    (A.val (hQ.toLinearMap s (singletonParameter B s) rfl f)).val = (Q.permute σ).transform w := by
  have hsm : ContMDiff (matrixModel ℝ N) 𝓘(ℝ, ℂ) ∞ (fun g => ∫ x : InversionCoordinates B σ → ℝ,
      f.val ((weylRepresentative ℝ B σ)⁻¹ * inversionRadical ℝ B σ x * g)
        ∂(Measure.pi fun _ => μ.measure)) := hI.symm ▸ hw
  funext g
  have hex := (leviDistributionTransform_intertwining μ.measure B σ Q.words Q.coeff Q.measures
    Q.finite Q.skew f.2.1.1 hsm (fun p => (Q.wordLength_le p).trans hL) (hm f) g).2
  rw [hI] at hex
  exact ((hA (hQ.toLinearMap s (singletonParameter B s) rfl f) g).2).symm.trans hex

end RealLeviDistributions
end Langlands.NormalizedIntertwining.Archimedean
