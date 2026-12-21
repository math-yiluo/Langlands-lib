import Langlands.Endoscopy.CoTempered.ClassicalProducts
import Langlands.Endoscopy.CoTempered.MixedLineProof

/-! # Comparing the two paths away from auxiliary polar loci -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining Filter _root_.Topology

universe g r
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {K : OpenSubgroup G}

namespace Rectangle

/-- The partial products along each path and the common direct lift.
The four witnesses identify individual arrows in compatible coordinates. -/
structure FourProducts (X : Rectangle.{g,r} G) where
  a : WeylValue X.P₂ X.P₁
  b : WeylValue X.P₁ X.P₀
  c : WeylValue X.P₀ X.wP₀
  s : WeylValue X.P₂ X.wP₂
  a' : WeylValue X.wP₂ X.wP₁
  b' : WeylValue X.wP₁ X.wP₀
  left : WeylValue X.P₂ X.P₀
  right : WeylValue X.P₂ X.wP₁
  direct : WeylValue X.P₂ X.wP₀
  left₁ : a.Compatible b left
  left₂ : left.Compatible c direct
  right₁ : s.Compatible a' right
  right₂ : right.Compatible b' direct
  ha : X.reorder = a.op
  hb : X.long = b.op
  hc : X.bottom = c.op
  hs : X.sorted = s.op
  ha' : X.reorder' = a'.op
  hb' : X.long' = b'.op

theorem FourProducts.paths {X : Rectangle.{g,r} G} (P : X.FourProducts)
    (law : NormalizedProductOnStatement.{g,r}) : X.leftPath = X.rightPath := by
  unfold leftPath rightPath
  rw [P.ha, P.hb, P.hc, P.hs, P.ha', P.hb', P.left₁.comp law, P.left₂.comp law,
    P.right₁.comp law, P.right₂.comp law]

end Rectangle

namespace Mixed
variable {b : ℕ+} {k : ℕ} {g₀ : Parameters b k → ℂ}

/-- An exceptional denominator can vanish identically on the final
affine line. Cancel it on the full parameter space first. -/
theorem eq_zero_of_imaginary {a : Parameters b k → ℂ} (ha : AnalyticOnNhd ℂ a Set.univ)
    (hg : AnalyticOnNhd ℂ g₀ Set.univ) (hn : ∃ p, g₀ p ≠ 0)
    (hi : ∀ p, (∀ i, (p i).re = 0) → g₀ p ≠ 0 → a p = 0) : ∀ p, a p = 0 := by
  have h : ∀ p, g₀ p * a p = 0 := by
    intro p
    have hl : AnalyticOnNhd ℂ (through p) Set.univ := by
      intro z _
      apply analyticAt_pi_iff.mpr
      exact fun i => analyticAt_const.add (analyticAt_id.mul analyticAt_const)
    have hf := (hg.mul ha).comp hl (Set.mapsTo_univ _ _)
    have he : (fun z => g₀ (through p z) * a (through p z)) 1 = (fun _ : ℂ => (0 : ℂ)) 1 := by
      apply eq_one_of_eq_on_imaginary (fun z hz => (hf z hz).meromorphicAt)
        (fun _ _ => analyticAt_const.meromorphicAt) (hf 1 trivial).continuousAt continuousAt_const
      intro z hz
      by_cases h₀ : g₀ (through p z) = 0
      · exact mul_eq_zero.mpr (.inl h₀)
      · exact mul_eq_zero.mpr (.inr (hi _ (through_re p hz) h₀))
    simpa only [through_one] using he
  obtain ⟨t, ht⟩ := hn
  have hv : a =ᶠ[𝓝 t] 0 := by
    filter_upwards [(hg t trivial).continuousAt.eventually_ne ht] with p hp
    exact (mul_eq_zero.mp (h p)).resolve_left hp
  exact fun p => ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ t) hv (Set.mem_univ p)

variable {A B : Parameters b k → Inducing.{g,r} G}
  {U : Frame K A} {V : Frame K B}
  {S T : ∀ p, (A p).act.IntertwiningMap (B p).act} {d d' : Parameters b k → ℂ}

set_option maxHeartbeats 800000 in
omit [LocallyCompactSpace G] in
theorem Cleared.eq_of_imaginary (hS : Cleared U V S d) (hT : Cleared U V T d')
    (hd : AnalyticOnNhd ℂ d Set.univ) (hd' : AnalyticOnNhd ℂ d' Set.univ)
    (hg : AnalyticOnNhd ℂ g₀ Set.univ) (hn : ∃ p, g₀ p ≠ 0)
    (hi : ∀ p, (∀ i, (p i).re = 0) → g₀ p ≠ 0 → d p ≠ 0 → d' p ≠ 0 → S p = T p)
    (p : Parameters b k) (hp : d p ≠ 0) (hp' : d' p ≠ 0) : S p = T p := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  obtain ⟨f, rfl⟩ := (U.chart p).surjective f
  apply (V.chart p).symm.injective
  rw [← sub_eq_zero]
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro ℓ
  rw [map_sub, sub_eq_zero]
  obtain ⟨a, ha, ea⟩ := hS f ℓ
  obtain ⟨b₁, hb, eb⟩ := hT f ℓ
  have hc : ∀ q, d q * d' q * (d' q * a q - d q * b₁ q) = 0 := by
    refine eq_zero_of_imaginary ((hd.mul hd').mul ((hd'.mul ha).sub (hd.mul hb))) hg hn ?_
    intro q hq hgq
    by_cases h₀ : d q * d' q = 0
    · exact mul_eq_zero.mpr (.inl h₀)
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp h₀
    apply mul_eq_zero.mpr
    right
    rw [← ea q h₁, ← eb q h₂, hi q hq hgq h₁ h₂, mul_left_comm, sub_self]
  have h := sub_eq_zero.mp ((mul_eq_zero.mp (hc p)).resolve_left (mul_ne_zero hp hp'))
  rw [← ea p hp, ← eb p hp', mul_left_comm] at h
  exact mul_left_cancel₀ hp' (mul_left_cancel₀ hp h)

namespace UpperSeries.Presentations
variable {Y : UpperSeries.{g,r} b k K} {e : Fin k → ℝ}

set_option maxHeartbeats 1600000 in
/-- Four pairwise multiplication laws at generic imaginary parameters suffice
for the upper rectangle on the punctured exponent line. -/
theorem upper_of_four (R : Y.Presentations e) (J : Y.Images e)
    (law : NormalizedProductOnStatement.{g,r})
    (hg : AnalyticOnNhd ℂ g₀ Set.univ) (hn : ∃ p, g₀ p ≠ 0)
    (hi : ∀ p, (∀ i, (p i).re = 0) → g₀ p ≠ 0 →
      R.common p * poles (R.roots.map Euler.factor) p ≠ 0 →
      Nonempty (Y.rectangle p).FourProducts) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), (J.diagram.compact.fiber s).Upper (J.bottom s) := by
  obtain ⟨hr, hl, hs, hr', hl'⟩ := R.five
  have hleft := R.bottom.comp (hl.comp hr Y.models.admOne) Y.models.admZero
  have hright := hl'.comp (hr'.comp hs Y.models.admTwo') Y.models.admOne'
  refine (mixedLine b e Y.rectangle K Y.models R.common (R.roots.map Euler.factor)
    R.entire R.nonzero R.five R.bottom).2.mono fun s h => ?_
  have h₀ := left_ne_zero_of_mul h.1
  have hpaths : (Y.rectangle (exponents b e s)).leftPath =
      (Y.rectangle (exponents b e s)).rightPath := by
    apply hleft.eq_of_imaginary hright
      ((R.entire.mul R.entire).mul (R.entire.mul (poles_entire _)))
      ((R.entire.mul R.entire).mul R.entire) hg hn _
      _ (mul_ne_zero (mul_ne_zero h₀ h₀) h.1) (mul_ne_zero (mul_ne_zero h₀ h₀) h₀)
    intro p hp hg₀ hd₁ _
    exact (Classical.choice (hi p hp hg₀ (right_ne_zero_of_mul hd₁))).paths law
  rw [J.restrict] at hpaths
  intro f
  exact congrArg (fun T => T f) hpaths

end UpperSeries.Presentations

end Mixed
end Langlands.Endoscopy.CoTempered.MainDiagram
