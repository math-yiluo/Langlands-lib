import Langlands.Endoscopy.Weighted.WeylSupport

/-! # Testing the centralizer on a single period -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup
open Principal TorusLogarithm ReflectionNorm

variable {H M U V A B R S : Type*} [Group H] [CommGroup M] [MulDistribMulAction H M]
  [CommGroup U] [CommGroup V] [CommGroup A] [CommGroup B] [CommGroup R] [CommGroup S]
  {X : TorusComplex H U V} {L : TorusComplex H A B} {Y : TorusComplex H R S}
  {p : L.Map Y} {x : (H → U) × V} {z : (H → R) × S} {s : H}

/-- Compatibility of pointwise norms after evaluation by a character. -/
structure PeriodNorm (X : TorusComplex H U V) (s : H) (x : (H → U) × V) (χ : V →* M) where
  v : V
  point : x.2 = v * X.act₁ s v
  at_s : x.1 s = 1
  lift : ∀ g, g * s = s * g → ∃ u, x.1 g = u * X.act₀ s u ∧ χ (X.d u) = χ (X.act₁ g v / v)

variable (D : TorusCupBoundary X M) (hs : s * s = 1) (hm : ∀ a : M, s • a = a)
  (hx : X.IsCycle x) (hz : Y.IsCycle z)

include hs hm hx in
theorem PeriodNorm.localLift (N : PeriodNorm X s x (period D s)) :
    LocalLift (D.cup x) s (period D s N.v)⁻¹ := by
  constructor
  · have hx₁ : x.1 1 = 1 := by
      have h := hx.2.1 1 1
      rw [one_mul, map_one, MulAut.one_apply] at h
      exact mul_left_cancel (h.symm.trans (mul_one _).symm)
    have he : D.cup x (s, s) * D.cup x (1, 1) = period D s N.v * period D s N.v := by
      simp only [TorusCupBoundary.cup, hx₁, N.at_s, map_one, one_mul]
      change period D s x.2 = _
      rw [N.point, map_mul, period_fixed D hs hm]
    rw [← mul_inv, ← he, mul_inv, inv_mul_cancel_comm]
  · intro g hg
    obtain ⟨u, hu, hd⟩ := N.lift g hg
    simp only [TorusCupBoundary.cup, N.at_s, map_one, one_mul, hu, period_d D hs hm,
      hd, map_div, N.point, smul_inv']
    rw [div_eq_iff_eq_mul.mp (quotient D hs hm g hg N.v)]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_inv]
    abel

variable (E : TorusLogCup X p M) (t : TorusLogarithm p z)

include hs in
theorem log_period (k : p.f₀.ker) (hk : k.val = t.l s * L.act₀ s (t.l s)) :
    period (E.boundary t hz) s = E.right k := by
  have h : t.c hz s s * t.c hz 1 1 = k := by
    apply Subtype.ext
    change t.l s * L.act₀ s (t.l s) / t.l (s * s) *
      (t.l 1 * L.act₀ 1 (t.l 1) / t.l (1 * 1)) = _
    rw [hs, hk, map_one, MulAut.one_apply, one_mul, mul_div_cancel_right, div_mul_cancel]
  ext v
  change E.right (t.c hz s s) (X.act₁ (s * s) v) * E.right (t.c hz 1 1) (X.act₁ (1 * 1) v) = _
  rw [hs, one_mul, map_one, MulAut.one_apply, ← h, map_mul, MonoidHom.mul_apply]

include hs hm hx in
theorem PeriodNorm.of_log (l : A) (hl : p.f₀ l = z.1 s) (k : p.f₀.ker)
    (hk : k.val = l * L.act₀ s l) (N : PeriodNorm X s x (E.right k)) :
    ∃ a, LocalLift ((E.boundary t hz).cup x) s a := by
  classical
  let u : TorusLogarithm p z := {
    l := Function.update t.l s l
    s := t.s
    exp_l := by
      intro g
      by_cases h : g = s
      · subst g; simpa using hl
      · simpa [h] using t.exp_l g
    exp_s := t.exp_s }
  have h : period (E.boundary u hz) s = E.right k := log_period hs hz E u k (by simpa [u] using hk)
  rw [← h] at N
  exact (N.localLift _ hs hm hx).change hs hm ((E.change t hz u).cup_div hx)

/-- Two subgroups on which the reflection norm covers the fixed part.
Only stability of the point group under the centralizer is needed. -/
structure NormKernel (X : TorusComplex H U V) (s : H) where
  cochain : Subgroup U
  point : Subgroup V
  stable : ∀ g, g * s = s * g → ∀ v ∈ point, X.act₁ g v ∈ point
  differential : ∀ u ∈ cochain, X.d u ∈ point
  norm₀ : ∀ u ∈ cochain, X.act₀ s u = u → ∃ a ∈ cochain, u = a * X.act₀ s a
  norm₁ : ∀ v ∈ point, X.act₁ s v = v → ∃ b ∈ point, v = b * X.act₁ s b

omit [MulDistribMulAction H M] in
include hx in
theorem NormKernel.exists_periodNorm (P : NormKernel X s) (χ : V →* M)
    (hc : ∀ v ∈ P.point, χ v = 1) (hr : x.1 s = 1)
    (hp : x.2 ∈ P.point) (hg : ∀ g, g * s = s * g → x.1 g ∈ P.cochain) :
    Nonempty (PeriodNorm X s x χ) := by
  have hv := hx.2.2 s
  rw [hr, map_one, eq_inv_mul_iff_mul_eq, mul_one] at hv
  obtain ⟨v, hv', h⟩ := P.norm₁ _ hp hv.symm
  refine ⟨⟨v, h, hr, fun g he => ?_⟩⟩
  have hu := hx.2.1 s g
  rw [← he, hx.2.1 g s, hr, map_one, mul_one, one_mul] at hu
  obtain ⟨u, hu', h'⟩ := P.norm₀ _ (hg g he) hu.symm
  exact ⟨u, h', (hc _ (P.differential u hu')).trans
    (hc _ (P.point.div_mem (P.stable g he v hv') hv')).symm⟩

/-- The two representatives can be changed independently for this test. -/
def PeriodCriterion (E : TorusLogCup X p M) (s : H) (x : (H → U) × V) (z : (H → R) × S) : Prop :=
  ∃ u a, X.IsCycle (x * X.boundary u) ∧ Y.IsCycle (z * Y.boundary a) ∧
    ∃ (l : A) (k : p.f₀.ker), p.f₀ l = (z * Y.boundary a).1 s ∧ k.val = l * L.act₀ s l ∧
      Nonempty (PeriodNorm X s (x * X.boundary u) (E.right k))

include hs hm hz in
theorem PeriodCriterion.localLift (h₀ : Function.Surjective p.f₀) (P : PeriodCriterion E s x z) :
    ∃ a, LocalLift ((E.boundary t hz).cup x) s a := by
  obtain ⟨u, a, hx', hz', l, k, hl, hk, ⟨N⟩⟩ := P
  obtain ⟨b, rfl⟩ := h₀ a
  obtain ⟨c, hc⟩ := PeriodNorm.of_log hs hm hx' hz' E (t.shift b) l hl k hk N
  rw [E.cup_shift t hz b hz'] at hc
  apply hc.change hs hm
  rw [TorusCupBoundary.cup_mul, mul_div_cancel_left]
  exact TorusCupBoundary.cup_boundary _ _

end Langlands.Endoscopy.Weighted.WeylCup
