import Langlands.Stabilization.Local.EpsilonSpectrum

/-! # Proof of the spectral properties of the map ε_M̃, MW VIII.4.4 (6)–(7) -/

noncomputable section
open Classical

namespace Langlands.Stabilization.Local.EpsilonSpectrum
open Spectral Schwartz Endoscopy.SimultaneousTransfer CompactSystem EndoscopicSpectrum

universe z m n

/-- On the imaginary torus the Fourier character at a lattice point is the lattice
monomial evaluated on the unshifted contour. -/
theorem phase_eq_monomial {V : Type z} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V}
    (x : Λ) (t : RealTorus Λ) : phase x t = monomial x (contour 0 t) := by
  simp [phase, monomial, contour, point, mul_comm]

/-- The class of a compactly supported test has a finite exponential sum as spectral
function, hence both spectral properties, with no denominator. -/
theorem compactSpectrum (hCC : ClassCoefficientStatement.{z,m,n}) :
    CompactSpectrumStatement.{z,m,n} := by
  intro V _ _ Λ κ coroot M _ _ _ _ _ _ D j O c
  obtain ⟨hfin, hS⟩ := (hCC O).2 c
  have hreg : ∀ T : O.compact.Q →ₗ[ℂ] ℂ, ∃ g ∈ regular Λ,
      classSpectralFunction O T (O.ofCompact c) = imaginaryRestriction g := by
    intro T
    refine ⟨∑ x ∈ hfin.toFinset, classCoefficient O T (O.ofCompact c) x • monomial x, ?_, ?_⟩
    · exact Subalgebra.sum_mem _ fun x _ =>
        Subalgebra.smul_mem _ (show monomial x ∈ regular Λ from Algebra.subset_adjoin ⟨x, rfl⟩) _
    · funext t
      rw [classSpectralFunction, series, tsum_eq_sum (s := hfin.toFinset)]
      · simp only [imaginaryRestriction, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [phase_eq_monomial, mul_comm]
      · intro x hx
        have h0 : O.component x (O.ofCompact c) = 0 := by
          simpa using hx
        simp [classCoefficient, h0]
  refine ⟨hreg, fun π => ⟨hS π, fun T _ => ?_⟩⟩
  obtain ⟨g, hg, hgT⟩ := hreg T
  refine ⟨g, ⟨[], fun p hp => by simp at hp, g, hg, fun z _ => ?_⟩, hgT⟩
  simp [denominator]

/-- Assertions (6) and (7) of MW VIII.4.4: the compact clause, and the correction clause
from the submodule of classes with both spectral properties. -/
theorem epsilonSpectrum : EpsilonSpectrumStatement.{z,m,n} := by
  intro hL hCC
  have hC : CompactSpectrumStatement.{z,m,n} := compactSpectrum hCC
  refine ⟨hC, ?_⟩
  intro V _ _ Λ hΛ κ coroot M _ _ _ _ _ _ D j O π
  obtain ⟨⟨U, hU⟩, hspan⟩ := (@hL V _ _ Λ hΛ κ coroot).2 O π
  have hc : ∀ c, O.ofCompact c ∈ U := fun c =>
    (hU _).mpr ((@hC V _ _ Λ κ coroot M _ _ _ _ _ _ D j O c).2 π)
  refine ⟨fun e a c he ha => ?_, fun e a b c he ha hb => ?_⟩
  · have : e ∈ U := he ▸ U.add_mem ((hU a).mpr ha) (hc c)
    exact ⟨(hU e).mp this, hspan e ((hU e).mp this)⟩
  · have : e ∈ U := he ▸ U.add_mem (U.sub_mem ((hU a).mpr ha) ((hU b).mpr hb)) (hc c)
    exact ⟨(hU e).mp this, hspan e ((hU e).mp this)⟩

end Langlands.Stabilization.Local.EpsilonSpectrum
