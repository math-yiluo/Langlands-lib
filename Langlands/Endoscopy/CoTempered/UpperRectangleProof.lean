import Langlands.Endoscopy.CoTempered.UpperRectangle

/-! # The upper rectangle on the line of standard exponents: proof -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open Filter _root_.Topology

universe g r w

variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace Rectangle

/-- At tempered data the two paths coincide: both composites lie in the graph of
one multiplicative system at the same Weyl word. -/
theorem leftPath_eq_rightPath {W : Type w} [Group W] {w₁ w₂ u : W}
    (A : Rectangle.{g,r} G) (hu : Commute u w₁) (hA : A.TemperedValues w₁ w₂ u) :
    A.leftPath = A.rightPath := by
  obtain ⟨T, h₂, h₁, hb, hs, h₂', h₁'⟩ := hA
  have hl := T.comp (T.comp h₂ h₁) hb
  have hr := T.comp (T.comp hs h₂') h₁'
  have hw : w₁ * (w₂ * (w₂⁻¹ * u * w₂)) = u * (w₁ * w₂) := by
    rw [mul_assoc w₂⁻¹, mul_inv_cancel_left, ← mul_assoc, ← mul_assoc, hu.eq]
  rw [hw] at hr
  exact T.unique hl hr

end Rectangle

/-- Two meromorphic functions on `ℂ` that agree on the imaginary axis and are
continuous at `1` take the same value at `1`. -/
theorem eq_one_of_eq_on_imaginary {a b : ℂ → ℂ} (ha : MeromorphicOn a Set.univ)
    (hb : MeromorphicOn b Set.univ) (ca : ContinuousAt a 1) (cb : ContinuousAt b 1)
    (hab : ∀ z : ℂ, z.re = 0 → a z = b z) : a 1 = b 1 := by
  have hd : MeromorphicOn (a - b) Set.univ := ha.sub hb
  have h0 : meromorphicOrderAt (a - b) 0 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    rcases (hd 0 trivial).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact h
    · exfalso
      have ht : Tendsto (fun t : ℝ => (t : ℂ) * Complex.I) (𝓝[≠] 0) (𝓝[≠] 0) := by
        apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        · have : Tendsto (fun t : ℝ => (t : ℂ) * Complex.I) (𝓝 0)
              (𝓝 (((0 : ℝ) : ℂ) * Complex.I)) :=
            (Complex.continuous_ofReal.mul continuous_const).tendsto 0
          simpa using this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t ht
          simpa using ht
      obtain ⟨t, ht⟩ := (ht.eventually h).exists
      apply ht
      have hz := hab ((t : ℂ) * Complex.I) (by simp)
      simp [hz]
  have h1 := hd.meromorphicOrderAt_eq_top_of_isPreconnected (y := 1) isPreconnected_univ
    trivial trivial h0
  rw [meromorphicOrderAt_eq_top_iff] at h1
  have hab1 : a =ᶠ[𝓝[≠] (1 : ℂ)] b := h1.mono fun z hz => sub_eq_zero.mp hz
  exact tendsto_nhds_unique (ca.tendsto.mono_left nhdsWithin_le_nhds)
    (Tendsto.congr' hab1.symm (cb.tendsto.mono_left nhdsWithin_le_nhds))

namespace Rectangle

/-- Coefficient continuation from the imaginary axis to the parameter `1`. -/
theorem path_eq_of_continues (Y : ℂ → Rectangle.{g,r} G) (hY : Rectangle.Continues Y)
    (htemp : ∀ z : ℂ, z.re = 0 → (Y z).leftPath = (Y z).rightPath)
    {R : Rectangle.{g,r} G} (hR : Y 1 = R) : ∀ f, R.leftPath f = R.rightPath f := by
  subst hR
  obtain ⟨input, output, h⟩ := hY
  intro f
  obtain ⟨f, rfl⟩ := (input 1).surjective f
  apply (output 1).injective
  rw [← sub_eq_zero]
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  rw [map_sub, sub_eq_zero]
  obtain ⟨ma, mb, ca, cb⟩ := h f l
  exact eq_one_of_eq_on_imaginary ma mb ca cb (fun z hz => by rw [htemp z hz])

end Rectangle

/-- The auxiliary line passes through the parameter at `1`. -/
theorem through_one {ι : Type*} (p : ι → ℂ) : through p 1 = p := by
  funext i
  apply Complex.ext <;> simp [through]

/-- At imaginary points of the auxiliary line every coordinate is purely imaginary. -/
theorem through_re {ι : Type*} (p : ι → ℂ) {z : ℂ} (hz : z.re = 0) (i : ι) :
    (through p z i).re = 0 := by
  simp [through, hz]

/-- AGIKMS, Theorem 6.5.1, Steps 1 and 2. -/
theorem upperRectangle : UpperRectangleStatement.{g,r,w} := by
  intro G _ _ _ W _ w₁ w₂ u b k e X F B hu htemp hcont hspec
  filter_upwards [hcont, hspec] with s hc hX
  have hpath : ∀ z : ℂ, z.re = 0 → (X (through (exponents b e s) z)).leftPath =
      (X (through (exponents b e s) z)).rightPath := fun z hz =>
    Rectangle.leftPath_eq_rightPath _ hu (htemp _ (through_re _ hz))
  have h := Rectangle.path_eq_of_continues _ hc hpath (R := (F s).rectangle (B s))
    (by rw [through_one]; exact hX)
  intro f
  exact h f

end Langlands.Endoscopy.CoTempered.MainDiagram
