import Langlands.Endoscopy.Generic.CompactStabilityStatement
import Langlands.Representation.Hecke.Corner

/-! # The support and mass of a triple convolution of compact types -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis Hecke MeasureTheory Filter
open Hecke.TestFunction

universe g

namespace CompactType
variable {G : Type g} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    {μ : Measure G} {C D : CompactType μ} {U P : Subgroup G} {χ : U →* ℂˣ}

private theorem value (h : C.Factored U χ P) (k : C.K) (u : U) (p : P)
    (hu : u.val ∈ C.K) (hp : p.val ∈ C.K) (he : k.val = u.val * p.val) :
    C.η k = χ u := by
  have hk : k = (⟨u.val, hu⟩ : C.K) * ⟨p.val, hp⟩ := Subtype.ext he
  rw [hk, map_mul, h.2.1 u hu, h.2.2 p hp, mul_one]

private theorem agree (h : C.Factored U χ P) (h' : D.Factored U χ P)
    (hn : C.Nested D U P) (x : G) (hx : x ∈ C.K) (hx' : x ∈ D.K) :
    C.η ⟨x, hx⟩ = D.η ⟨x, hx'⟩ := by
  obtain ⟨u, p, hu, hp, he⟩ := h.1 ⟨x, hx⟩
  have hu' := hn.1 u hu
  have hp' : p.val ∈ D.K := by
    change x = u.val * p.val at he
    rw [he] at hx'
    simpa using D.K.mul_mem (D.K.inv_mem hu') hx'
  exact (value h _ u p hu hp he).trans (value h' _ u p hu' hp' he).symm

private theorem testLeft (C : CompactType μ) (k : C.K) (x : G) :
    C.f (k.val * x) = (C.η k : ℂ)⁻¹ * C.f x := by
  by_cases hx : x ∈ C.K
  · let l : C.K := ⟨x, hx⟩
    change C.f ((k * l : C.K) : G) = (C.η k : ℂ)⁻¹ * C.f l
    rw [C.on_group (k * l), C.on_group l, map_mul, Units.val_mul, mul_inv_rev]
    ring
  · have hk : k.val * x ∉ C.K := fun h => hx (by
      simpa using C.K.mul_mem (C.K.inv_mem k.property) h)
    rw [C.off_group _ hk, C.off_group _ hx, mul_zero]

private theorem testRight (C : CompactType μ) (k : C.K) (x : G) :
    C.f (x * k.val) = (C.η k : ℂ)⁻¹ * C.f x := by
  by_cases hx : x ∈ C.K
  · let l : C.K := ⟨x, hx⟩
    change C.f ((l * k : C.K) : G) = (C.η k : ℂ)⁻¹ * C.f l
    rw [C.on_group (l * k), C.on_group l, map_mul, Units.val_mul, mul_inv_rev]
    ring
  · have hk : x * k.val ∉ C.K := fun h => hx (by
      simpa using C.K.mul_mem h (C.K.inv_mem k.property))
    rw [C.off_group _ hk, C.off_group _ hx, mul_zero]

variable [IsTopologicalGroup G]

private theorem convRight (f : SchwartzBruhat G) (C : CompactType μ) (k : C.K) (x : G) :
    convolution μ f C.f (x * k.val) =
      (C.η k : ℂ)⁻¹ * convolution μ f C.f x := by
  have hr : rightTranslate k.val C.f = (C.η k : ℂ)⁻¹ • C.f :=
    TestFunction.ext (testRight C k)
  rw [← rightTranslate_apply, ← convolution_rightTranslate, hr, convolution_smul_right]
  rfl

private def triple (C D : CompactType μ) :=
  convolution μ C.f (convolution μ D.f C.f)

private theorem tripleRight (C D : CompactType μ) (k : C.K) (x : G) :
    triple C D (x * k.val) = (C.η k : ℂ)⁻¹ * triple C D x := by
  have hr : rightTranslate k.val C.f = (C.η k : ℂ)⁻¹ • C.f :=
    TestFunction.ext (testRight C k)
  unfold triple
  rw [← rightTranslate_apply, ← convolution_rightTranslate, ← convolution_rightTranslate,
    hr, convolution_smul_right, convolution_smul_right]
  rfl

variable [BorelSpace G] [μ.IsHaarMeasure]

private theorem tripleLeft (C D : CompactType μ) (k : C.K) (x : G) :
    triple C D (k.val * x) = (C.η k : ℂ)⁻¹ * triple C D x := by
  have hl : leftTranslate k.val⁻¹ C.f = (C.η k : ℂ)⁻¹ • C.f := by
    apply TestFunction.ext
    intro y
    rw [leftTranslate_apply, inv_inv]
    exact testLeft C k y
  have he := convolution_leftTranslate μ C.f (convolution μ D.f C.f) k.val⁻¹
  rw [hl, convolution_smul_left] at he
  have hv := congrArg (fun t : SchwartzBruhat G => t x) he.symm
  simp only [leftTranslate_apply, inv_inv] at hv
  exact hv

private theorem intertwines_of_ne_zero (x : G) (hx : triple C D x ≠ 0) :
    C.Intertwines x := by
  intro k l h
  have he := tripleLeft C D k x
  rw [h, tripleRight] at he
  exact Units.ext (inv_injective (mul_right_cancel₀ hx he.symm))

private theorem support (h' : D.Factored U χ P) (hn : C.Nested D U P)
    (hd : ∀ u : U, u.val ∈ D.K → C.Intertwines u.val → u.val ∈ C.K)
    (x : G) (hx : triple C D x ≠ 0) : x ∈ C.K := by
  obtain ⟨y, hy, z, hz, rfl⟩ :=
    support_convolutionIntegral_subset μ C.f (convolution μ D.f C.f) hx
  obtain ⟨d, hd', w, hw, rfl⟩ := support_convolutionIntegral_subset μ D.f C.f hz
  have ky : y ∈ C.K := by_contra fun h => hy (C.off_group _ h)
  have kw : w ∈ C.K := by_contra fun h => hw (C.off_group _ h)
  have kd : d ∈ D.K := by_contra fun h => hd' (D.off_group _ h)
  obtain ⟨u, p, hu, hp, he⟩ := h'.1 ⟨d, kd⟩
  change d = u.val * p.val at he
  change triple C D (y * (d * w)) ≠ 0 at hx
  change y * (d * w) ∈ C.K
  rw [he, mul_assoc u.val] at hx ⊢
  have kpw := C.K.mul_mem (hn.2 p hp) kw
  have hne : triple C D u.val ≠ 0 := by
    intro hzero
    apply hx
    rw [tripleLeft C D ⟨y, ky⟩, tripleRight C D ⟨_, kpw⟩, hzero, mul_zero, mul_zero]
  exact C.K.mul_mem ky (C.K.mul_mem (hd u hu (intertwines_of_ne_zero _ hne)) kpw)

private theorem triple_one (C D : CompactType μ) :
    triple C D 1 = convolution μ D.f C.f 1 := by
  let f := convolution μ D.f C.f
  have hi : (fun x : G => C.f x * f (x⁻¹ * 1)) =
      (C.K : Set G).indicator (fun _ => (μ.real (C.K : Set G) : ℂ)⁻¹ * f 1) := by
    funext x
    by_cases hx : x ∈ C.K
    · rw [Set.indicator_of_mem hx, C.on_group ⟨x, hx⟩, mul_one]
      let k : C.K := ⟨x, hx⟩
      have hr := convRight D.f C k⁻¹ 1
      rw [one_mul, map_inv, Units.val_inv_eq_inv_val, inv_inv] at hr
      change f x⁻¹ = (C.η k : ℂ) * f 1 at hr
      rw [hr, mul_assoc, inv_mul_cancel_left₀ (Units.ne_zero _)]
    · rw [Set.indicator_of_notMem hx, C.off_group _ hx, zero_mul]
  change (∫ x, C.f x * f (x⁻¹ * 1) ∂μ) = _
  rw [hi, integral_indicator_const _ C.K.isOpen.measurableSet, Complex.real_smul]
  exact mul_inv_cancel_left₀ (HeckeAlgebra.compactOpen_complex_mass_ne_zero μ C.K C.compact) _

private def ratio (C D : CompactType μ) : ℂ :=
  (μ.real (↑(C.K ⊓ D.K) : Set G) : ℂ) / (μ.real (D.K : Set G) : ℂ)

omit [BorelSpace G] in
private theorem ratio_ne (C D : CompactType μ) : ratio C D ≠ 0 := by
  have hc : IsCompact (↑(C.K ⊓ D.K) : Set G) := by
    rw [OpenSubgroup.coe_inf]
    exact C.compact.inter_right D.K.isClosed
  exact div_ne_zero (HeckeAlgebra.compactOpen_complex_mass_ne_zero μ _ hc)
    (HeckeAlgebra.compactOpen_complex_mass_ne_zero μ D.K D.compact)

private theorem mass (h : C.Factored U χ P) (h' : D.Factored U χ P)
    (hn : C.Nested D U P) :
    triple C D 1 = ratio C D * C.f 1 := by
  have hi : (fun x : G => D.f x * C.f (x⁻¹ * 1)) =
      (↑(C.K ⊓ D.K) : Set G).indicator
        (fun _ => (μ.real (D.K : Set G) : ℂ)⁻¹ * C.f 1) := by
    funext x
    by_cases hx : x ∈ C.K ⊓ D.K
    · rw [Set.indicator_of_mem hx, D.on_group ⟨x, hx.2⟩,
        ← agree h h' hn x hx.1 hx.2]
      have he := testLeft C (⟨x, hx.1⟩ : C.K)⁻¹ 1
      rw [map_inv, Units.val_inv_eq_inv_val, inv_inv] at he
      change C.f (x⁻¹ * 1) = (C.η ⟨x, hx.1⟩ : ℂ) * C.f 1 at he
      rw [he, mul_assoc, inv_mul_cancel_left₀ (Units.ne_zero _)]
    · rw [Set.indicator_of_notMem hx]
      by_cases hd : x ∈ D.K
      · have he : x⁻¹ * 1 ∉ C.K := fun he => hx ⟨by simpa using C.K.inv_mem he, hd⟩
        rw [C.off_group _ he, mul_zero]
      · rw [D.off_group _ hd, zero_mul]
  rw [triple_one, convolution_apply, hi,
    integral_indicator_const _ (C.K ⊓ D.K).isOpen.measurableSet, Complex.real_smul,
    ratio, div_eq_mul_inv, mul_assoc]

private theorem identity (h : C.Factored U χ P) (h' : D.Factored U χ P)
    (hn : C.Nested D U P)
    (hd : ∀ u : U, u.val ∈ D.K → C.Intertwines u.val → u.val ∈ C.K) :
    triple C D = ratio C D • C.f := by
  apply TestFunction.ext
  intro x
  change triple C D x = ratio C D * C.f x
  by_cases hx : x ∈ C.K
  · have ht := tripleLeft C D ⟨x, hx⟩ 1
    have hf := testLeft C ⟨x, hx⟩ 1
    rw [mul_one, mass h h' hn] at ht
    rw [mul_one] at hf
    rw [ht, hf, mul_left_comm]
  · have hz : triple C D x = 0 := by_contra fun hne => hx (support h' hn hd x hne)
    rw [hz, C.off_group _ hx, mul_zero]

end CompactType

open CompactType

/-- Factored, nested compact types whose growing factor intertwines only inside
the smaller subgroup approximate the character and are stable, with the triple
convolution scalar given by the ratio of Haar volumes. -/
theorem compactStability : CompactStabilityStatement.{g} := by
  intro G _ _ _ _ _ μ _ C U χ P hU hP h
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  have he : ∀ᶠ n in atTop, triple (C n) (C (n+1)) = ratio (C n) (C (n+1)) • (C n).f := by
    filter_upwards [eventually_ge_atTop N] with n hn
    obtain ⟨hf, hm, hd⟩ := hN n hn
    exact identity hf (hN (n+1) (by omega)).1 (hm _ (by omega)) hd
  refine ⟨⟨?_, ?_⟩, ?_, he⟩
  · intro u
    filter_upwards [eventually_ge_atTop N, hU u] with n hn hu
    exact ⟨⟨u.val, hu⟩, rfl, (hN n hn).1.2.1 u hu⟩
  · intro H
    filter_upwards [eventually_ge_atTop N, hP H] with n hn hp
    intro k
    have hf := (hN n hn).1
    obtain ⟨u, p, hu, hp', hk⟩ := hf.1 k
    exact ⟨u, ⟨p.val, hp p hp'⟩, hk, value hf k u p hu hp' hk⟩
  · filter_upwards [eventually_ge_atTop N, he] with n hn he'
    refine ⟨?_, ratio (C n) (C (n+1)), ratio_ne _ _, he'⟩
    intro m hm l hl k
    have hfm := hN m (hn.trans hm)
    obtain ⟨u, p, hu, hp, hk⟩ := hfm.1.1 k
    have hu' := (hfm.2.1 l hl).1 u hu
    have hp' := ((hN n hn).2.1 m hm).2 p hp
    refine ⟨⟨u.val, hu'⟩, ⟨p.val, hp'⟩, hk, ?_⟩
    rw [value hfm.1 k u p hu hp hk, (hN l (hn.trans (hm.trans hl))).1.2.1 u hu',
      (hN n hn).1.2.2 p hp', mul_one]

end Langlands.Endoscopy.Generic
