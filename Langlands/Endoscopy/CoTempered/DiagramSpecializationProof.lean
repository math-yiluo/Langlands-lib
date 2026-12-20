import Langlands.Endoscopy.CoTempered.DiagramSpecialization
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Specialization of the intertwining diagram on the image of the long map -/

namespace Langlands.Endoscopy.CoTempered.MainDiagram
open Filter _root_.Topology
open Langlands.Endoscopy.LocalFactor

universe g r

/-- A single nonvanishing coefficient of the right path recovers the scalar germ.
All coefficients together then recover the identity at the origin. -/
private theorem specialize_paths {X Y : Type*} [AddCommGroup Y] [Module ℂ Y]
    (L R : ℂ → X → Y) (q : ℂ → ℂ)
    (hL : ∀ x (l : Module.Dual ℂ Y), AnalyticAt ℂ (fun s => l (L s x)) 0)
    (hR : ∀ x (l : Module.Dual ℂ Y), AnalyticAt ℂ (fun s => l (R s x)) 0)
    (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ x, L s x = q s • R s x)
    (hl : ∃ x, L 0 x ≠ 0) (hr : ∃ x, R 0 x ≠ 0) :
    ∃ c, ExtendsAtZero q c ∧ c ≠ 0 ∧ ∀ x, L 0 x = c • R 0 x := by
  obtain ⟨y, hy⟩ := hr
  obtain ⟨m, hm⟩ := Module.Projective.exists_dual_ne_zero ℂ hy
  let u := fun s => m (L s y) / m (R s y)
  have hu : AnalyticAt ℂ u 0 := (hL y m).div (hR y m) hm
  have he : q =ᶠ[𝓝[≠] 0] u := by
    filter_upwards [h, ((hR y m).continuousAt.eventually_ne hm).filter_mono
      nhdsWithin_le_nhds] with s hs hs0
    unfold u
    rw [hs, map_smul, smul_eq_mul, mul_div_cancel_right₀ _ hs0]
  have hzero : ∀ x, L 0 x = u 0 • R 0 x := by
    intro x
    apply Module.eval_apply_injective ℂ
    apply LinearMap.ext
    intro l
    change l (L 0 x) = l (u 0 • R 0 x)
    rw [map_smul, smul_eq_mul]
    have hleft : ExtendsAtZero (fun s => l (L s x)) (l (L 0 x)) :=
      ⟨_, hL x l, rfl, EventuallyEq.rfl⟩
    apply hleft.unique
    refine ⟨_, hu.mul (hR x l), rfl, ?_⟩
    filter_upwards [h, he] with s hs es
    change l (L s x) = u s * l (R s x)
    rw [hs, es, map_smul, smul_eq_mul]
  refine ⟨u 0, ⟨u, hu, rfl, he⟩, ?_, hzero⟩
  obtain ⟨x, hx⟩ := hl
  exact fun hz => hx (by rw [hzero, hz, zero_smul])

variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Cancel the common factor on the image, then the inclusion in the upper rectangle. -/
private theorem compare_paths {D : Fiber.{g,r} G} {B : D.Bottom} {a b h n d : ℂ}
    (upper : D.Upper B) (raw : D.RawComparison B a b)
    (factors : a = h * n ∧ b = h * d ∧ h ≠ 0 ∧ n ≠ 0 ∧ d ≠ 0) :
    (∀ x, D.maximal (D.left.vertical x) = (n / d) • D.right.vertical (D.sorted x)) ∧
    ∀ y, B (D.left.includeImage y) = (n / d)⁻¹ • D.right.includeImage (D.maximal y) := by
  obtain ⟨J, J₀, hM, hB, hi⟩ := raw
  obtain ⟨ha, hb, hh, hn, hd⟩ := factors
  have hscale : a = (n / d) * b := by
    rw [ha, hb, ← mul_div_mul_left n d hh, div_mul_cancel₀ _ (mul_ne_zero hh hd)]
  have image : ∀ y, D.right.includeImage (D.maximal y) = (n / d) • B (D.left.includeImage y) := by
    intro y
    rw [hM, hB, hi, map_smul, smul_smul, hscale]
  constructor
  · intro x
    apply D.right.injective
    rw [image, map_smul]
    exact congrArg ((n / d) • ·) (upper x)
  · intro y
    rw [image, inv_smul_smul₀ (div_ne_zero hn hd)]

private theorem natural_vertical {D : Fiber.{g,r} G} {e : D.Identification}
    (he : e.Natural) (x : D.P₂.Sec) :
    e.atMaximal (D.right.vertical (D.sorted x)) = D.left.vertical (e.top x) := by
  change e.atMaximal (D.right.quotient (D.right.reorder (D.sorted x))) = _
  rw [he.2, he.1]
  rfl

/-- On the included image the dotted arrow has the coefficients of the
regular included maximal operator times the inverse of an analytic unit. -/
private theorem extend_on_image {F : ℂ → Fiber.{g,r} G} {H : Charts F}
    {B : ∀ s, (F s).Bottom} {q : ℂ → ℂ} {c : ℂ}
    (reg : H.Regular) (hc : ExtendsAtZero q c) (hc0 : c ≠ 0)
    (image : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ y, B s ((F s).left.includeImage y) =
      (q s)⁻¹ • (F s).right.includeImage ((F s).maximal y)) :
    H.OnImage B c := by
  obtain ⟨u, hu, rfl, he⟩ := hc
  intro y l
  refine ⟨_, (hu.inv hc0).mul (reg.2.2 y l), ?_, ?_⟩
  · simp only [Pi.mul_apply, Pi.inv_apply, H.source_zero, H.bottom_zero, map_smul, smul_eq_mul]
  · filter_upwards [image, he] with s hs es
    simp only [hs, es, map_smul, smul_eq_mul, Pi.mul_apply, Pi.inv_apply]

/-- Specialize the two paths, extend the bottom arrow on the image and
identify the Weyl translates in the resulting diagram. -/
theorem specialization : SpecializationStatement.{g,r} := by
  intro G _ _ _ F H B a b common num den e upper raw factors reg inj hV htop he
  let q := fun s => num s / den s
  have comparison : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      (∀ x, (F s).maximal ((F s).left.vertical x) =
        q s • (F s).right.vertical ((F s).sorted x)) ∧
      ∀ y, B s ((F s).left.includeImage y) =
        (q s)⁻¹ • (F s).right.includeImage ((F s).maximal y) := by
    filter_upwards [upper, raw, factors] with s hU hR hf using compare_paths hU hR hf
  let L := fun s x => H.target s ((F s).maximal ((F s).left.vertical (H.sorted s x)))
  let R := fun s x => H.target s ((F s).right.vertical ((F s).sorted (H.sorted s x)))
  have hpaths : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ x, L s x = q s • R s x := by
    filter_upwards [comparison] with s hs x
    unfold L R
    rw [hs.1, map_smul]
  have hl : ∃ x, L 0 x ≠ 0 := by
    obtain ⟨x, hx⟩ := hV
    refine ⟨x, ?_⟩
    unfold L
    rw [H.sorted_zero, H.target_zero]
    exact fun hz => hx (inj (hz.trans (map_zero (F 0).maximal).symm))
  have hr : ∃ x, R 0 x ≠ 0 := by
    obtain ⟨x, hx⟩ := htop
    refine ⟨x, ?_⟩
    unfold R
    rw [H.sorted_zero, H.target_zero]
    intro hz
    apply hx
    rw [← natural_vertical he, hz]
    exact map_zero e.atMaximal.toIntertwiningMap
  obtain ⟨c, hc, hc0, hzero⟩ := specialize_paths L R q reg.1 reg.2.1 hpaths hl hr
  have hspec : ∀ x, (F 0).maximal ((F 0).left.vertical x) =
      c • (F 0).right.vertical ((F 0).sorted x) := by
    simpa only [L, R, H.sorted_zero, H.target_zero] using hzero
  refine ⟨⟨c, hc, hc0, ?_⟩, c, hc, hc0,
    extend_on_image reg hc hc0 (comparison.mono fun _ hs => hs.2), ?_⟩
  · intro x
    change e.atMaximal ((F 0).maximal ((F 0).left.vertical x)) =
      c • (F 0).left.vertical (e.top x)
    rw [hspec, map_smul, natural_vertical he]
  · intro x
    rw [hspec, inv_smul_smul₀ hc0]

end Langlands.Endoscopy.CoTempered.MainDiagram
