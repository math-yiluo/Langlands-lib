import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjacentLanding

/-! # The standard principal series of singleton blocks -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean BlockShape

open scoped NNReal

set_option backward.isDefEq.respectTransparency false

variable {F : Type} [RCLike F] {n : ℕ}

/-- The diagonal character of each singleton block after adding its spectral parameter. -/
def singletonTwistedCharacter (χ : Fin n → Langlands.GeneralLinear 1 F →* ℂˣ)
    (s : Fin n → ℂ) (k : ℕ) (a : Fˣ) : ℂ :=
  if h : k < n then singletonCoordinateWeight χ s 0 ⟨k, h⟩ a else 1

private theorem blockHalfExponent_singletons (i : Fin n) :
    (blockHalfExponent (singletons n).size i : ℂ) = ((n : ℂ) - 1) / 2 - (i.val : ℂ) := by
  have hstart : RealLeviChart.start (singletons n).size i = i.val := by
    unfold RealLeviChart.start
    calc
      _ = ∑ k ∈ Finset.range i.val, (1 : ℕ) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        simp [(Finset.mem_range.mp hk).trans i.isLt]
      _ = _ := by simp
  rw [blockHalfExponent_eq_rank, hstart]
  simp [Complex.ofReal_sub, Complex.ofReal_div]

/-- The multipliers of the scalar model and of singleton block induction coincide. -/
theorem principalSeriesCharacter_eq_singletonMultiplier
    (χ : Fin n → Langlands.GeneralLinear 1 F →* ℂˣ) (s : Fin n → ℂ) (a : Fin n → Fˣ) :
    principalSeriesCharacter F n (singletonTwistedCharacter χ s) a =
      characterInducingMultiplier (B := singletons n) χ s (singletonLevi F a) := by
  rw [characterInducingMultiplier_singletonLevi, principalSeriesCharacter]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [singletonTwistedCharacter, dite_eq_left i.isLt, singletonCoordinateWeight,
    Pi.zero_apply, add_zero, normalizedAbsUnits_apply]
  have hρ : (blockHalfExponent (fun _ : Fin n => 1) i : ℂ) =
      ((n : ℂ) - 1) / 2 - (i.val : ℂ) := blockHalfExponent_singletons i
  have hn : ((‖(a i : F)‖ ^ Module.finrank ℝ F : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr (a i).ne_zero))
  rw [hρ, Complex.cpow_add _ _ hn]
  ring

/-- When every compact-finite vector of each inducing singleton block `π i` satisfies
`v g = χ i g * v 1` and the character function `χ i` itself lies in the space of `π i`,
their induction has the same compact-finite carrier as the scalar principal series. -/
theorem inducedKFinite_singletons_eq_principalSeries
    {π : Blocks F (singletons n)} (χ : Fin n → Langlands.GeneralLinear 1 F →* ℂˣ)
    (hχ : ∀ i (v : (π i).KFinite) g, v.val g = (χ i g : ℂ) * v.val 1)
    (hχmem : ∀ i, (fun g => (χ i g : ℂ)) ∈ (π i).space) (s : Fin n → ℂ) :
    inducedKFinite π s = kFiniteFunctions (principalSeries F n (singletonTwistedCharacter χ s))
      (unitaryCompact F n) := by
  apply le_antisymm
  · intro f hf
    refine ⟨⟨hf.1.1, ?_⟩, hf.2⟩
    intro a u g
    have hu : u.val ∈ (singletons n).unipotentSubgroup F := by
      rw [singletons_unipotentSubgroup]
      exact u.property
    have hU : f (u.val * g) = f g := (hf.1.2 []).1 u.val hu g
    have hc : f ((singletons n).leviEmbedding F (singletonLevi F a) * (u.val * g)) =
        characterInducingMultiplier χ s (singletonLevi F a) * f (u.val * g) :=
      inducedKFinite_character_covariance χ hχ ⟨f, hf⟩ (singletonLevi F a) (u.val * g)
    change f (Iwasawa.diagonalUnits a * u.val * g) = _
    rw [mul_assoc, ← leviEmbedding_singletonLevi, hc, hU,
      principalSeriesCharacter_eq_singletonMultiplier]
  · intro f hf
    refine mem_inducedKFinite_of_character_covariance χ hχmem hf.1.1 ⟨?_, ?_⟩ hf.2
    · intro u hu g
      have hu' : u ∈ upperUnipotent n F := by
        rwa [← singletons_unipotentSubgroup F]
      have h1 : (Iwasawa.diagonalUnits (fun _ : Fin n => (1 : Fˣ)) :
          Langlands.GeneralLinear n F) = 1 := by
        apply Units.ext
        simp [Iwasawa.diagonalUnits_val]
      have h := hf.1.2 (fun _ => 1) ⟨u, hu'⟩ g
      simpa [h1, singletonTwistedCharacter, singletonCoordinateWeight, principalSeriesCharacter] using h
    · intro m g
      obtain ⟨a, rfl⟩ := exists_singletonLevi_eq m
      rw [leviEmbedding_singletonLevi, ← principalSeriesCharacter_eq_singletonMultiplier]
      simpa only [OneMemClass.coe_one, mul_one] using hf.1.2 a 1 g

end Langlands.NormalizedIntertwining.Archimedean
