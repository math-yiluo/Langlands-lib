import Langlands.Endoscopy.CoTempered.JacquetStepA
import Langlands.Endoscopy.Parameter.GammaCancellation
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Normalization of the segment factors in the Jacquet steps -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.JacquetGamma
open Parameter Parameter.LocalKind Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open CommonClosureSpectral Langlands.LocalFactor.WeilDeligne VirtualRepresentation Filter
open scoped _root_.Topology

universe u

/-- Intertwining of the infinitesimal parameters before tensoring with the GL block. -/
def Infinitesimal (X : StarFactors.{u}) : Prop :=
  ∃ g : ComplexGL X.n, ∀ w,
    g * artinLambda X.F X.E (associatedArtinRep X.ψ₀) w = artinLambda X.F X.E X.φπ₀ w * g

/-- Underlying Weil epsilon value of the denominator, with the additive character
and self-dual measure of the scalar equation. -/
def epsilon (X : StarFactors.{u}) (s : ℂ) : ℂ :=
  let t := normalizedSystem.{u,u} X.F
  conditionalDeligneValue X.F t.val.1 t.val.2 t.property X.E X.ψE X.μ
    (underlyingClass X.F X.E (artinFactorPair.{u,u} X.F X.E X.denominator)
      (artinFactorPair_continuous X.F X.E X.denominator)) s

theorem epsilon_ne (X : StarFactors.{u}) (s : ℂ) : epsilon X s ≠ 0 := Units.ne_zero _

theorem den_eq (X : StarFactors.{u}) (s : ℂ) :
    den X s = epsilon X s * monodromyFactor.{u,u} X.F X.E X.denominator s :=
  normalizedGamma_factor.{u,u} X.F X.E X.denominator X.ψE X.μ s

theorem num_eq {X : StarFactors.{u}} (h : Infinitesimal X) (s : ℂ) :
    num X s = epsilon X s * monodromyFactor.{u,u} X.F X.E X.numerator s := by
  obtain ⟨g,hg⟩ := h
  let G : ComplexGL (X.h.val * X.a.val * X.b.val * X.n) := tensorGL (1,g)
  have hG (w) : G * artinLambda X.F X.E X.numerator w =
      artinLambda X.F X.E X.denominator w * G := by
    have hu : (1 : ComplexGL (X.h.val * X.a.val * X.b.val)) *
        artinLambda X.F X.E (associatedArtinRep X.conjugateGL) w =
        artinLambda X.F X.E (associatedArtinRep X.conjugateGL) w * 1 := by simp
    exact tensorGL_intertwine hu (hg w)
  have he : underlyingClass X.F X.E (artinFactorPair.{u,u} X.F X.E X.numerator)
      (artinFactorPair_continuous X.F X.E X.numerator) =
      underlyingClass X.F X.E (artinFactorPair.{u,u} X.F X.E X.denominator)
      (artinFactorPair_continuous X.F X.E X.denominator) :=
    ExactGrothendieckGroup.ofRepresentation_eq_of_equiv _
      (artinFactorWeilEquiv X.F X.E X.numerator X.denominator G hG)
  rw [num, normalizedGamma_factor, he]
  rfl

/-- Absorb the change of epsilon value into one factor per unit of length.
Only pointwise roots are needed, even when several summands have the same twist. -/
theorem exists_scale (X Y : StarFactors.{u}) {N : ℕ} (hN : 0 < N) :
    ∃ r : ℂ → ℂ, (∀ s, r s ≠ 0) ∧ ∀ s, epsilon X s = epsilon Y s * r s ^ N := by
  choose r hr using fun s => IsAlgClosed.exists_pow_nat_eq (epsilon X s / epsilon Y s) hN
  refine ⟨r,fun s hs => ?_,fun s => by rw [hr, mul_div_cancel₀ _ (epsilon_ne Y s)]⟩
  have h := hr s
  rw [hs, zero_pow hN.ne'] at h
  exact div_ne_zero (epsilon_ne X s) (epsilon_ne Y s) h.symm

/-- Weight a segment by the same scalar at every position. -/
def scale (r : ℂ → ℂ) (P : ℤ → ℕ → ℂ → ℂ) (c : ℤ) (l : ℕ) (s : ℂ) : ℂ :=
  r s ^ l * P c l s

variable {r : ℂ → ℂ} {P : ℤ → ℕ → ℂ → ℂ}

theorem string_scale (r : ℂ → ℂ) (P : ℤ → ℕ → ℂ → ℂ) (c : ℤ) (l : ℕ) (s : ℂ) :
    string (scale r P) c l s = r s ^ l * string P c l s := by
  simp [string, scale, Finset.prod_mul_distrib]

theorem pair_scale (r : ℂ → ℂ) (P : ℤ → ℕ → ℂ → ℂ) (c : ℤ) (l : ℕ) (s : ℂ) :
    pair (scale r P) c l s = r s ^ (2*l) * pair P c l s := by
  rw [pair, scale, scale, pair, two_mul, pow_add, mul_mul_mul_comm]

theorem regular_scale (hr : ∀ s, r s ≠ 0) {c : ℤ} {l : ℕ}
    (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), P c l s ≠ 0) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), scale r P c l s ≠ 0 :=
  h.mono fun s hs => mul_ne_zero (pow_ne_zero _ (hr s)) hs

theorem segment_scale (hr : ∀ s, r s ≠ 0) (P : ℤ → ℕ → ℂ → ℂ) (c : ℤ) (l : ℕ) (s : ℂ) :
    string (scale r P) c l s / scale r P c l s = string P c l s / P c l s := by
  rw [string_scale, scale, mul_div_mul_left _ _ (pow_ne_zero _ (hr s))]

end Langlands.Endoscopy.CoTempered.JacquetGamma
