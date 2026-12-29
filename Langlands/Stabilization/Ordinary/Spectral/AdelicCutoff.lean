import Langlands.Stabilization.Ordinary.Spectral.SmoothedNormalization
import Langlands.Global.AdelicRightConvolutionDifferentiation

/-! Compactly supported adelic test functions normalized along a closed subgroup. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

open AlgebraicGeometry CategoryTheory MeasureTheory Set Filter
open scoped CategoryTheory.MonObj CompactlySupported Pointwise Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions

namespace Langlands.Stabilization.Ordinary.Spectral.CompactReproduction

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left]

local notation "B" => AdelicGroupPoints F G
local notation "D" => FiniteAdelicGroupPoints F G

/-- Stabilizer for the left action of the finite adelic factor. -/
def leftLevel (f : B → ℂ) : Subgroup D where
  carrier := {k | ∀ x, f (ofFinite F G k * x) = f x}
  one_mem' x := by rw [map_one, one_mul]
  mul_mem' {k l} hk hl x := by rw [map_mul, mul_assoc, hk, hl]
  inv_mem' {k} hk x := by
    have h := hk (ofFinite F G k⁻¹ * x)
    rw [map_inv, mul_inv_cancel_left] at h
    rw [map_inv, h.symm]

/-- On compact support the right finite level gives a uniform left finite level. -/
theorem test_of_smooth {f : B → ℂ} (hf : IsAdelicSmoothFunction F G f)
    (hc : HasCompactSupport f) : IsAdelicTestFunction F G f := by
  refine ⟨hf,hc,leftLevel f,?_,fun _ h => h⟩
  obtain ⟨L,ho,hr⟩ := hf.2.2
  let u (p : D × B) := (finite F G p.2)⁻¹ * p.1 * finite F G p.2
  have hu : Continuous u :=
    (((finite F G).continuous.comp continuous_snd).inv.mul continuous_fst).mul
      ((finite F G).continuous.comp continuous_snd)
  have hsub : ({1} : Set D) ×ˢ tsupport f ⊆ u ⁻¹' (L : Set D) := by
    rintro ⟨k,x⟩ ⟨hk,-⟩
    change k = 1 at hk
    subst k
    simp [u]
  obtain ⟨U,V,hU,-,h1,hV,hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hc.isCompact (ho.preimage hu) hsub
  have he (k : D) (hk : k ∈ U) (x : B) (hx : x ∈ tsupport f) :
      f (ofFinite F G k * x) = f x := by
    have hm : u (k,x) ∈ L := hUV (Set.mk_mem_prod hk (hV hx))
    have e : ofFinite F G k * x = x * ofFinite F G (u (k,x)) := by
      apply (split F G).injective
      rw [split_apply,split_apply,map_mul (infinite F G),map_mul (infinite F G),
        map_mul (finite F G),map_mul (finite F G),infinite_ofFinite,infinite_ofFinite,
        finite_ofFinite,finite_ofFinite,one_mul,mul_one]
      simp only [u, ← mul_assoc, mul_inv_cancel, one_mul]
    rw [e,hr _ hm]
  have hs : U ∩ U⁻¹ ⊆ (leftLevel f : Set D) := by
    rintro k ⟨hk,hk'⟩ x
    by_cases hx : x ∈ tsupport f
    · exact he k hk x hx
    by_cases hy : ofFinite F G k * x ∈ tsupport f
    · have h := he k⁻¹ hk' _ hy
      rw [map_inv, inv_mul_cancel_left] at h
      exact h.symm
    rw [image_eq_zero_of_notMem_tsupport hy, image_eq_zero_of_notMem_tsupport hx]
  have h1' : (1 : D) ∈ U := h1 rfl
  exact Subgroup.isOpen_of_mem_nhds _ (g := 1)
    (Filter.mem_of_superset ((hU.inter hU.inv).mem_nhds ⟨h1',by simpa using h1'⟩) hs)

/-- Multiplying a smooth function by an adelic cutoff gives a test function. -/
theorem cutoff_mul_test {f g : B → ℂ} (hf : IsAdelicTestFunction F G f)
    (hg : IsAdelicSmoothFunction F G g) : IsAdelicTestFunction F G (fun x => f x * g x) := by
  apply test_of_smooth _ hf.2.1.mul_right
  refine ⟨hf.1.1.mul hg.1, ?_, ?_⟩
  · intro b E _ _ M _ _ p hp
    exact (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp
      ((hf.1.2.1 b E M p hp).prodMk_space (hg.2.1 b E M p hp))
  · obtain ⟨L,hL,hfL⟩ := hf.1.2.2
    obtain ⟨R,hR,hgR⟩ := hg.2.2
    exact ⟨L ⊓ R,hL.inter hR,fun l hl x => by simp only [Pi.mul_apply, hfL _ hl.1, hgR _ hl.2]⟩

variable [LocallyOfFiniteType G.X.hom]

/-- A nonnegative adelic test with mass one on all left fibres meeting a
specified compact subset, for a closed subgroup with regular bi-invariant Haar measure. -/
theorem adelic_cutoff {d : ℕ} (hd : SmoothOfRelativeDimension d G.X.hom)
    {Z : Subgroup B} (hz : IsClosed (Z : Set B)) (dz : Measure Z)
    [dz.IsHaarMeasure] [dz.Regular] [dz.IsMulRightInvariant] {C : Set B} (hc : IsCompact C) :
    ∃ a : B → ℝ, IsAdelicTestFunction F G (fun x => (a x : ℂ)) ∧ (∀ x, 0 ≤ a x) ∧
      ∀ x ∈ (Z : Set B) * C, (∫ z : Z, a (z.val * x) ∂dz) = 1 := by
  obtain ⟨h,hh,-,hn,hi⟩ := exists_normalizedAdelicTestFunction hd (V := Set.univ) univ_mem
  have ht : Continuous h := by
    simpa only [Function.comp_def, Complex.ofReal_re] using Complex.continuous_re.comp hh.1.1
  have hs : HasCompactSupport h := by
    simpa only [Function.comp_def, Complex.ofReal_re] using
      hh.2.1.comp_left (g := Complex.re) Complex.zero_re
  let k : C_c(B, ℝ) := ⟨⟨h,ht⟩,hs⟩
  let dg : Measure B := Measure.haar
  obtain ⟨b,hb,he⟩ := exists_cutoff dg hz dz k hn hi hc
  refine ⟨smoothCutoff dg k b, test_of_smooth ?_ ((cutoff_support dg k b).comp_left
    Complex.ofReal_zero), hb, he⟩
  have hbc := Complex.continuous_ofReal.comp b.continuous
  have eq : (fun x => (smoothCutoff dg k b x : ℂ)) =
      rightConvolution F G (fun x => (h x : ℂ)) (fun x => (b x : ℂ)) := by
    funext x
    simp only [smoothCutoff, rightConvolution, ← Complex.ofReal_mul, integral_complex_ofReal]
    rfl
  rw [eq]
  exact (adelicRightConvolutionDifferentiation F G d hd _ _ hh hbc.measurable
    hbc.locallyIntegrable).2.1

end Langlands.Stabilization.Ordinary.Spectral.CompactReproduction
