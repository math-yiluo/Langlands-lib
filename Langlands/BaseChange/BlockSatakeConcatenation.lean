import Langlands.BaseChange.SphericalNormalizedConstantTerm
import Langlands.Representation.Unramified.SphericalSpectrumUniquenessProof

/-! # Satake values through block constant terms and concatenated spectra -/

noncomputable section

open MeasureTheory Polynomial

namespace Langlands.BaseChange

open Correspondence GeneralLinear RankinSelberg Unramified TwistedVanDijk HarmonicAnalysis

universe u

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
  {k t : ℕ} {m : Fin k → ℕ} (h : ∑ i, (m i + 1) = t + 1)

local notation "B" => succBlockShape m h
local notation "M" => BlockShape.Levi (succBlockShape m h) F.Carrier

private theorem eulerPolynomial_concat (z : ∀ i : Fin k, Fin (m i + 1) → ℂˣ) :
    Eigenvalues.eulerPolynomial (Eigenvalues.ofTuple
        (fun x : Fin (t + 1) => z ((B).indexEquiv.symm x).1 ((B).indexEquiv.symm x).2)) =
      ∏ i, Eigenvalues.eulerPolynomial (Eigenvalues.ofTuple (z i)) := by
  simp_rw [Eigenvalues.eulerPolynomial_ofTuple]
  refine (Fintype.prod_equiv (B).indexEquiv.symm _
    (fun y : (B).Index => 1 - C ((z y.1 y.2 : ℂˣ) : ℂ) * X) (fun _ => rfl)).trans ?_
  exact Fintype.prod_sigma _

include h in
/-- Block spectra can be concatenated: some spectrum of the total rank has the product of
their Euler polynomials as its Euler polynomial. -/
theorem exists_eulerPolynomial_eq_prod (s : ∀ i : Fin k, Eigenvalues (m i + 1)) :
    ∃ σ : Eigenvalues (t + 1), σ.eulerPolynomial = ∏ i, (s i).eulerPolynomial := by
  choose z hz using fun i => Eigenvalues.ofTuple_surjective (m i + 1) (s i)
  refine ⟨_, (eulerPolynomial_concat h z).trans ?_⟩
  simp_rw [hz]

/-- A spherical test has a finite family of spherical block tests that expands its
normalized block constant term and computes its Satake value at every spectrum whose Euler
polynomial is the product of the Euler polynomials of block spectra. -/
def BlockSatakeConcatenationStatement (f : SphericalHeckeAlgebra F t) : Prop :=
  ∃ (N : ℕ) (α : Fin N → ∀ i : Fin k, SphericalHeckeAlgebra F (m i)),
    (∀ L : M, normalizedParabolicConstantTerm F.Carrier B
        (Hecke.HeckeAlgebra.Corner.toBiInvariant (sphericalHaar F t)
          (sphericalOpenSubgroup F t) (sphericalOpenSubgroup_isCompact F t) f).val L =
      ∑ j, ∏ i, α j i (L i)) ∧
    ∀ (σ : Eigenvalues (t + 1)) (s : ∀ i : Fin k, Eigenvalues (m i + 1))
      (ω : SphericalHeckeAlgebra F t →ₐ[ℂ] ℂ)
      (ωM : ∀ i : Fin k, SphericalHeckeAlgebra F (m i) →ₐ[ℂ] ℂ),
      IsSatakeCharacter F t σ ω → (∀ i, IsSatakeCharacter F (m i) (s i) (ωM i)) →
      σ.eulerPolynomial = ∏ i, (s i).eulerPolynomial →
      ω f = ∑ j, ∏ i, ωM i (α j i)

theorem blockSatakeConcatenation (f : SphericalHeckeAlgebra F t) :
    BlockSatakeConcatenationStatement F h f := by
  obtain ⟨N, α, hct, hsat⟩ := exists_normalizedConstantTerm_satakeExpansion F h f
  refine ⟨N, α, hct, fun σ s ω ωM hω hωM hσ => ?_⟩
  choose z hz using fun i => Eigenvalues.ofTuple_surjective (m i + 1) (s i)
  let zz : Fin (t + 1) → ℂˣ := fun x => z ((B).indexEquiv.symm x).1 ((B).indexEquiv.symm x).2
  have hzz : Eigenvalues.ofTuple zz = σ := by
    apply Eigenvalues.eulerPolynomial_injective
    rw [hσ, eulerPolynomial_concat h z]
    simp_rw [hz]
  have hblock (i : Fin k) : (fun a => zz ((B).index i a)) = z i := by
    funext a
    have he : (B).indexEquiv.symm ((B).index i a) = ⟨i, a⟩ := Equiv.symm_apply_apply _ _
    change z ((B).indexEquiv.symm ((B).index i a)).1 ((B).indexEquiv.symm ((B).index i a)).2 =
      z i a
    rw [he]
  refine hsat zz ω ωM (by rw [hzz]; exact hω) fun i => ?_
  rw [hblock i, hz i]
  exact hωM i

end Langlands.BaseChange
