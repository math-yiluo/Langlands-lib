import Langlands.BaseChange.RegularTransfer
import Langlands.BaseChange.CyclicAlgebraDeterminant
import Langlands.BaseChange.SigmaLiftCharacterIdentity.NormDeterminantCutoff
import Langlands.BaseChange.TraceDistributionHaarScaling

/-!
# Local trace identities on test functions with norm determinants

Regular transfer and a determinant cutoff produce concordant pairs for twisted tests with
regular support. A nonzero twisted trace and equality of the ordinary traces on these pairs
turn a finite sum of traces into one trace with a nonzero scalar. The same scalar works for
every pair of Haar measures.
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory
open Langlands.HarmonicAnalysis Langlands.JacquetLanglands Langlands.QuotientIntegration
open Langlands.TraceFormula ConcordanceLocalization
open scoped NNReal

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CharZero K]
  {A : Type*} [CommRing A] [Algebra K A] [TopologicalSpace A] [IsTopologicalRing A]
  [IsModuleTopology K A] {σ : A ≃ₐ[K] A} {l n : ℕ}
  [MeasurableSpace (GeneralLinear n K)] [BorelSpace (GeneralLinear n K)]
  [MeasurableSpace (GeneralLinear n A)] [BorelSpace (GeneralLinear n A)]

/-- Every Schwartz–Bruhat function `φ` supported in the σ-regular set has a concordant
Schwartz–Bruhat partner `f` for any pair of Haar measures. Regular transfer followed by a
determinant cutoff gives `f` with regular support and norm determinants wherever `f g ≠ 0`. -/
theorem exists_regular_norm_concordant (hσ : IsCyclicAlgebra σ l)
    (μF : Measure (GeneralLinear n K)) [μF.IsHaarMeasure]
    (μE : Measure (GeneralLinear n A)) [μE.IsHaarMeasure]
    (φ : SchwartzBruhat (GeneralLinear n A))
    (hφ : IsSigmaRegularSupported σ l (φ : GeneralLinear n A → ℂ)) :
    ∃ f : SchwartzBruhat (GeneralLinear n K),
      AreConcordant σ l μF μE φ f ∧ IsRegularSupported (f : GeneralLinear n K → ℂ) ∧
      ∀ g : GeneralLinear n K, f g ≠ 0 →
        GeneralLinear.determinant g ∈ (Units.map (Algebra.norm K : A →* K)).range := by
  obtain ⟨f, hf, hc⟩ := (regularTransfer K A σ l n hσ μF μE).1 φ hφ
  let N : Set Kˣ := ((Units.map (Algebra.norm K : A →* K)).range : Set Kˣ)
  have hN : IsClopen N := isClopen_normUnitsRange (hσ.2.1 ▸ hσ.pos.ne')
  have hdet : Continuous (GeneralLinear.determinant : GeneralLinear n K → Kˣ) :=
    Matrix.GeneralLinearGroup.continuous_det
  refine ⟨cutoff (hN.preimage hdet) f, ?_, ?_, ?_⟩
  · exact concordant_cutoff_ordinary hc hdet
      (fun x g => by rw [map_mul, map_mul, map_inv, mul_right_comm, inv_mul_cancel, one_mul])
      hN (fun δ' γ' h => ⟨GeneralLinear.determinant δ', h.norm_determinant_units_eq hσ⟩)
  · intro g hg
    have hg' : g ∈ Function.support (cutoff (hN.preimage hdet) f) := hg
    rw [support_cutoff] at hg'
    exact hf g hg'.1
  · intro g hg
    have hg' : g ∈ Function.support (cutoff (hN.preimage hdet) f) := hg
    rw [support_cutoff] at hg'
    exact hg'.2

/-- **The constant of the trace identity.** Suppose that for fixed Haar measures `μF₀`, `μE₀`
the twisted trace `tr (τ(φ) ∘ B)` equals `Σ_i a i · tr π_i(f)` for all concordant test pairs
`(φ, f)` with `φ` σ-regularly supported and `f` regularly supported with norm determinants,
that the traces of the `π_i` agree on test functions with norm determinants, and that the
twisted trace is nonzero on some σ-regularly supported test function. Then the family is
nonempty, and for some index `i₀` and `c = Σ_i a i ≠ 0` the identity
`tr (τ(φ) ∘ B) = c · tr π_{i₀}(f)` holds for all Haar measures and all such pairs. -/
theorem exists_traceIdentity_const (hσ : IsCyclicAlgebra σ l)
    [T2Space (GeneralLinear n K)] [LocallyCompactSpace (GeneralLinear n K)]
    [TotallyDisconnectedSpace (GeneralLinear n K)] [SecondCountableTopology (GeneralLinear n K)]
    [T2Space (GeneralLinear n A)] [LocallyCompactSpace (GeneralLinear n A)]
    [TotallyDisconnectedSpace (GeneralLinear n A)] [SecondCountableTopology (GeneralLinear n A)]
    {V : Type*} [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ (GeneralLinear n A) V)
    (hτ : IsAdmissible τ) (B : Module.End ℂ V)
    {k : ℕ} {W : Fin k → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (π : ∀ i, Representation ℂ (GeneralLinear n K) (W i)) (hπ : ∀ i, IsAdmissible (π i))
    (a : Fin k → ℂ) (μF₀ : Measure (GeneralLinear n K)) (hμF₀ : μF₀.IsHaarMeasure)
    (μE₀ : Measure (GeneralLinear n A)) (hμE₀ : μE₀.IsHaarMeasure)
    (hid : ∀ (φ : SchwartzBruhat (GeneralLinear n A)) (f : SchwartzBruhat (GeneralLinear n K)),
      AreConcordant σ l μF₀ μE₀ φ f → IsSigmaRegularSupported σ l (φ : GeneralLinear n A → ℂ) →
      IsRegularSupported (f : GeneralLinear n K → ℂ) →
      (∀ g : GeneralLinear n K, f g ≠ 0 →
        GeneralLinear.determinant g ∈ (Units.map (Algebra.norm K : A →* K)).range) →
      twistedDistribution μE₀ τ hτ B φ = ∑ i, a i * Character.distribution μF₀ (π i) (hπ i) f)
    (hfib : ∀ (i j : Fin k) (μ : Measure (GeneralLinear n K)) [μ.IsHaarMeasure]
      (f : SchwartzBruhat (GeneralLinear n K)),
      (∀ g : GeneralLinear n K, f g ≠ 0 →
        GeneralLinear.determinant g ∈ (Units.map (Algebra.norm K : A →* K)).range) →
      Character.distribution μ (π i) (hπ i) f = Character.distribution μ (π j) (hπ j) f)
    (hnv : ∃ φ : SchwartzBruhat (GeneralLinear n A),
      IsSigmaRegularSupported σ l (φ : GeneralLinear n A → ℂ) ∧
        twistedDistribution μE₀ τ hτ B φ ≠ 0) :
    ∃ (i₀ : Fin k) (c : ℂ), c ≠ 0 ∧
      ∀ (μF : Measure (GeneralLinear n K)) [μF.IsHaarMeasure]
        (μE : Measure (GeneralLinear n A)) [μE.IsHaarMeasure]
        (φ : SchwartzBruhat (GeneralLinear n A)) (f : SchwartzBruhat (GeneralLinear n K)),
        AreConcordant σ l μF μE φ f → IsSigmaRegularSupported σ l (φ : GeneralLinear n A → ℂ) →
        IsRegularSupported (f : GeneralLinear n K → ℂ) →
        (∀ g : GeneralLinear n K, f g ≠ 0 →
          GeneralLinear.determinant g ∈ (Units.map (Algebra.norm K : A →* K)).range) →
        twistedDistribution μE τ hτ B φ = c * Character.distribution μF (π i₀) (hπ i₀) f := by
  have := hμF₀
  have := hμE₀
  have key : ∀ (μF : Measure (GeneralLinear n K)) [μF.IsHaarMeasure]
      (μE : Measure (GeneralLinear n A)) [μE.IsHaarMeasure]
      (φ : SchwartzBruhat (GeneralLinear n A)) (f : SchwartzBruhat (GeneralLinear n K)),
      AreConcordant σ l μF μE φ f → IsSigmaRegularSupported σ l (φ : GeneralLinear n A → ℂ) →
      IsRegularSupported (f : GeneralLinear n K → ℂ) →
      (∀ g : GeneralLinear n K, f g ≠ 0 →
        GeneralLinear.determinant g ∈ (Units.map (Algebra.norm K : A →* K)).range) →
      twistedDistribution μE τ hτ B φ = ∑ i, a i * Character.distribution μF (π i) (hπ i) f := by
    intro μF _ μE _ φ f hc hφ hf hn
    obtain ⟨s, hs, rfl⟩ := exists_eq_smul_of_isHaarMeasure μF μF₀
    obtain ⟨t, ht, rfl⟩ := exists_eq_smul_of_isHaarMeasure μE μE₀
    have h := hid ((t : ℂ) • φ) ((s : ℂ) • f) (areConcordant_of_smul_measures hs ht hc)
      (fun δ hδ => hφ δ (right_ne_zero_of_mul hδ))
      (fun g hg => hf g (right_ne_zero_of_mul hg))
      (fun g hg => hn g (right_ne_zero_of_mul hg))
    simp only [map_smul, smul_eq_mul] at h
    rw [twistedDistribution_smul_measure, h]
    simp only [distribution_smul_measure]
  obtain ⟨φ₀, hφ₀, hne⟩ := hnv
  obtain ⟨f₀, hc₀, hf₀, hn₀⟩ := exists_regular_norm_concordant hσ μF₀ μE₀ φ₀ hφ₀
  have h₀ := key μF₀ μE₀ φ₀ f₀ hc₀ hφ₀ hf₀ hn₀
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [Finset.univ_eq_empty, Finset.sum_empty] at h₀
      exact absurd h₀ hne
    · exact hk
  let i₀ : Fin k := ⟨0, hk⟩
  have hcollapse : ∀ (μF : Measure (GeneralLinear n K)) [μF.IsHaarMeasure]
      (f : SchwartzBruhat (GeneralLinear n K)),
      (∀ g : GeneralLinear n K, f g ≠ 0 →
        GeneralLinear.determinant g ∈ (Units.map (Algebra.norm K : A →* K)).range) →
      ∑ i, a i * Character.distribution μF (π i) (hπ i) f =
        (∑ i, a i) * Character.distribution μF (π i₀) (hπ i₀) f := by
    intro μF _ f hn
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [hfib i i₀ μF f hn]
  rw [hcollapse μF₀ f₀ hn₀] at h₀
  refine ⟨i₀, ∑ i, a i, fun hc => hne (by rw [h₀, hc, zero_mul]), ?_⟩
  intro μF _ μE _ φ f hc hφ hf hn
  rw [key μF μE φ f hc hφ hf hn, hcollapse μF f hn]


end Langlands.BaseChange
