import Langlands.Global.OrbitInvariance
import Langlands.Global.OrbitSection

/-! # Normalizing an orbit product on one rectangle -/

noncomputable section

set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace Langlands.Global.WeilSiegel

variable {H K X : Type*} [Group H] [Group K] (j : K →* H) (p : H → X)
    (s : Set H) (D : Set K) (A : Set X)

/-- A set over `A` whose fibers in suitable stabilizer coordinates are all `D`.
The local origins of the coordinates need no measurability assumption. -/
def IsOrbitRectangle : Prop :=
  MapsTo p s A ∧ ∀ x ∈ A, ∃ y, p y = x ∧ ∀ k, j k * y ∈ s ↔ k ∈ D

/-- Rectangles at the archimedean and finite places combine in the direct product. -/
theorem IsOrbitRectangle.prod {H' K' X' : Type*} [Group H'] [Group K']
    {j' : K' →* H'} {p' : H' → X'} {s' : Set H'} {D' : Set K'} {A' : Set X'}
    (h : IsOrbitRectangle j p s D A) (h' : IsOrbitRectangle j' p' s' D' A') :
    IsOrbitRectangle (j.prodMap j') (Prod.map p p') (s ×ˢ s') (D ×ˢ D') (A ×ˢ A') := by
  refine ⟨fun _ hx => ⟨h.1 hx.1,h'.1 hx.2⟩, ?_⟩
  rintro ⟨x,x'⟩ ⟨hx,hx'⟩
  obtain ⟨y,hy,hd⟩ := h.2 x hx
  obtain ⟨y',hy',hd'⟩ := h'.2 x' hx'
  exact ⟨(y,y'), Prod.ext hy hy', fun k => and_congr (hd k.1) (hd' k.2)⟩

/-- A rectangle in local coordinates can be specified by its image. -/
theorem isOrbitRectangle_image (hi : Function.Injective j) (hf : ∀ k y, p (j k * y) = p y)
    (u : X → H) (hu : ∀ x ∈ A, p (u x) = x) :
    IsOrbitRectangle j p ((fun z => j z.1 * u z.2) '' (D ×ˢ A)) D A := by
  constructor
  · rintro _ ⟨⟨k,x⟩,⟨_,hx⟩,rfl⟩
    simpa only [hf, hu x hx] using hx
  · intro x hx
    refine ⟨u x, hu x hx, fun k => ⟨?_, fun hk => ⟨(k,x),⟨hk,hx⟩,rfl⟩⟩⟩
    rintro ⟨⟨l,z⟩,⟨hl,hz⟩,he⟩
    change j l * u z = j k * u x at he
    have he' := congrArg p he
    rw [hf, hf, hu z hz, hu x hx] at he'
    subst z
    rwa [← hi (mul_right_cancel he)]

variable [MeasurableSpace H] [MeasurableMul₂ H] [MeasurableSpace X] [MeasurableSpace K]
    [MeasurableMul K] (κ : Measure K) (ξ : Measure X) [SFinite κ] [SFinite ξ]
    [κ.IsMulRightInvariant] (hj : Measurable j)

include hj in
/-- The product measure of a rectangle in orbit coordinates is independent of
the chosen measurable section. -/
theorem IsOrbitRectangle.product_mass (h : IsOrbitRectangle j p s D A)
    (hs : MeasurableSet s) (hA : MeasurableSet A) (c : X → H)
    (hc : IsInvariantOrbitSection j ξ p c) :
    (κ.prod ξ) ((fun z => j z.1 * c z.2) ⁻¹' s) = κ D * ξ A := by
  have hm : Measurable (fun z : K × X => j z.1 * c z.2) :=
    (hj.comp measurable_fst).mul (hc.2.1.comp measurable_snd)
  rw [prod_apply_symm (hm hs), ← setLIntegral_const, ← lintegral_indicator hA]
  apply lintegral_congr_ae
  filter_upwards [hc.2.2.1] with x hx
  by_cases ha : x ∈ A
  · rw [indicator_of_mem ha]
    obtain ⟨y,hy,hd⟩ := h.2 x ha
    obtain ⟨l,hl⟩ := hc.2.2.2.2.1 (c x) y (hx.trans hy.symm)
    rw [← measure_preimage_mul_right κ l D]
    apply congrArg κ
    ext k
    change j k * c x ∈ s ↔ k * l ∈ D
    rw [hl, ← mul_assoc, ← map_mul, hd]
  · rw [indicator_of_notMem ha, ← measure_empty (μ := κ)]
    apply congrArg κ
    ext k
    change j k * c x ∈ s ↔ k ∈ (∅ : Set K)
    refine iff_of_false (fun hk => ha ?_) (notMem_empty _)
    have ht := h.1 hk
    rwa [hc.2.2.2.1, hx] at ht

variable [TopologicalSpace H] [T2Space H] [SecondCountableTopology H] [SigmaCompactSpace H]
    [BorelSpace H] [MeasurableInv H] [TopologicalSpace X] [T2Space X] [BorelSpace X]
    (μ : Measure H) [SFinite μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]

include hj in
/-- Invariant integration over a conull orbit follows from a single normalized
rectangle. -/
theorem IsOrbitRectangle.orbitProduct (h : IsOrbitRectangle j p s D A)
    (hs : MeasurableSet s) (hA : MeasurableSet A) (h0 : μ s ≠ 0) (hf : μ s ≠ ∞)
    (he : κ D * ξ A = μ s) (hp : Continuous p) (hr : ∀ᵐ x ∂ξ, x ∈ range p)
    (hfix : ∀ k y, p (j k * y) = p y) (hfib : ∀ y z, p y = p z → ∃ k, y = j k * z)
    (ht : ∀ g, ∃ T : X → X, MeasurePreserving T ξ ξ ∧ ∀ y, p (y * g) = T (p y)) :
    IsOrbitProduct j μ κ ξ p := by
  obtain ⟨c,hc,hpc⟩ := exists_measurable_orbit_section p hp
  have hsec : IsInvariantOrbitSection j ξ p c :=
    ⟨hp.measurable,hc,hr.mono hpc,hfix,hfib,ht⟩
  exact hsec.orbitProduct μ j κ ξ p c hj hs h0 hf
    ((h.product_mass j p s D A κ ξ hj hs hA c hsec).trans he)

end Langlands.Global.WeilSiegel
