import Langlands.Endoscopy.Weighted.WeylDualNorm

/-! # Local support of logarithmic periods at a reflection -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup
open Principal TorusLogarithm groupCohomology

variable {H M U V A B R S : Type*} [Group H] [CommGroup M] [MulDistribMulAction H M]
  [CommGroup U] [CommGroup V] [CommGroup A] [CommGroup B] [CommGroup R] [CommGroup S]
  {X : TorusComplex H U V} {L : TorusComplex H A B} {Y : TorusComplex H R S}
  {p : L.Map Y} {x : (H → U) × V} {z : (H → R) × S} {s : H}

/-- A subcomplex of the logarithms stable under the centralizer of `s`. -/
structure LogSupport (L : TorusComplex H A B) (s : H) where
  cochain : Subgroup A
  point : Subgroup B
  stable₀ : ∀ g, g * s = s * g → ∀ a ∈ cochain, L.act₀ g a ∈ cochain
  stable₁ : ∀ g, g * s = s * g → ∀ b ∈ point, L.act₁ g b ∈ point
  differential : ∀ a ∈ cochain, L.d a ∈ point

namespace LogSupport
variable (P : LogSupport L s) (E : TorusLogCup X p M)

def kills₀ (u : U) : Prop := ∀ b : p.f₁.ker, b.val ∈ P.point → E.left b u = 1
def kills₁ (v : V) : Prop := ∀ a : p.f₀.ker, a.val ∈ P.cochain → E.right a v = 1

theorem kills₀_act {u : U} (h : P.kills₀ E u) (g : H) (hg : g * s = s * g) :
    P.kills₀ E (X.act₀ g u) := by
  intro b hb
  have hi : g⁻¹ * s = s * g⁻¹ := (show Commute g s from hg).inv_left
  have he : act₁ p g (act₁ p g⁻¹ b) = b := by
    apply Subtype.ext
    change L.act₁ g (L.act₁ g⁻¹ b.val) = _
    rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
  rw [← he, E.eq_left, h _ (P.stable₁ _ hi _ hb), smul_one]

theorem kills₁_act {v : V} (h : P.kills₁ E v) (g : H) (hg : g * s = s * g) :
    P.kills₁ E (X.act₁ g v) := by
  intro a ha
  have hi : g⁻¹ * s = s * g⁻¹ := (show Commute g s from hg).inv_left
  have he : act₀ p g (act₀ p g⁻¹ a) = a := by
    apply Subtype.ext
    change L.act₀ g (L.act₀ g⁻¹ a.val) = _
    rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
  rw [← he, E.eq_right, h _ (P.stable₀ _ hi _ ha), smul_one]

end LogSupport

/-- The smaller support contains the logarithm at the reflection and
the differences under the reflection. The larger support suffices for
the entire centralizer. -/
structure LocalSupport (E : TorusLogCup X p M) (s : H)
    (x : (H → U) × V) (z : (H → R) × S) where
  small : LogSupport L s
  large : LogSupport L s
  nested : small.cochain ≤ large.cochain
  diff₀ : ∀ a ∈ large.cochain, L.act₀ s a / a ∈ small.cochain
  diff₁ : ∀ b ∈ large.point, L.act₁ s b / b ∈ small.point
  refl : ∃ a ∈ small.cochain, p.f₀ a = z.1 s
  central : ∀ g, g * s = s * g → ∃ a ∈ large.cochain, p.f₀ a = z.1 g
  point : ∃ b ∈ large.point, p.f₁ b = z.2
  kill_refl : large.kills₀ E (x.1 s)
  kill_central : ∀ g, g * s = s * g → small.kills₀ E (x.1 g)
  kill_point : small.kills₁ E x.2

namespace LocalSupport
variable {E : TorusLogCup X p M} (P : LocalSupport E s x z)
  (h₀ : Function.Surjective p.f₀) (hz : Y.IsCycle z)

private theorem one {Y : TorusComplex H R S} {z : (H → R) × S} (h : Y.IsCycle z) :
    z.1 1 = 1 := by
  have e := h.2.1 1 1
  rw [one_mul, map_one, MulAut.one_apply] at e
  exact mul_left_cancel (e.symm.trans (mul_one _).symm)

include hz h₀ in
theorem exists_log :
    ∃ t : TorusLogarithm p z, t.l 1 = 1 ∧ t.l s ∈ P.small.cochain ∧
      t.s ∈ P.large.point ∧ ∀ g, g * s = s * g → t.l g ∈ P.large.cochain := by
  have hl (g : H) : ∃ a, p.f₀ a = z.1 g ∧ (g = 1 → a = 1) ∧
      (g = s → a ∈ P.small.cochain) ∧ (g * s = s * g → a ∈ P.large.cochain) := by
    by_cases h : g = 1
    · subst g
      exact ⟨1, by rw [map_one, one hz], fun _ => rfl, fun _ => one_mem _, fun _ => one_mem _⟩
    by_cases e : g = s
    · subst g
      obtain ⟨a, ha, he⟩ := P.refl
      exact ⟨a, he, fun f => (h f).elim, fun _ => ha, fun _ => P.nested ha⟩
    by_cases c : g * s = s * g
    · obtain ⟨a, ha, he⟩ := P.central g c
      exact ⟨a, he, fun f => (h f).elim, fun f => (e f).elim, fun _ => ha⟩
    obtain ⟨a, he⟩ := h₀ (z.1 g)
    exact ⟨a, he, fun f => (h f).elim, fun f => (e f).elim, fun f => (c f).elim⟩
  choose l h using hl
  obtain ⟨b, hb, he⟩ := P.point
  exact ⟨⟨l, b, fun g => (h g).1, he⟩, (h 1).2.1 rfl, (h s).2.2.1 rfl, hb,
    fun g => (h g).2.2.2⟩

variable (hs : s * s = 1) (hm : ∀ a : M, s • a = a)
  (hx : X.IsCycle x) (t : TorusLogarithm p z)

include P hs in
private theorem normalized (h1 : t.l 1 = 1) (hr : t.l s ∈ P.small.cochain)
    (hb : t.s ∈ P.large.point) (hc : ∀ g, g * s = s * g → t.l g ∈ P.large.cochain) :
    LocalLift ((E.boundary t hz).cup x) s 1 := by
  have formula (g h : H) : (E.boundary t hz).cup x (g, h) =
      E.left (t.b hz g) (X.act₀ g (x.1 h)) * E.right (t.c hz g h) (X.act₁ (g * h) x.2) := rfl
  have hbs (g : H) (hg : g * s = s * g) : E.left (t.b hz s) (X.act₀ s (x.1 g)) = 1 :=
    P.small.kills₀_act E (P.kill_central g hg) s rfl _
      (P.small.point.div_mem (P.diff₁ _ hb) (P.small.differential _ hr))
  have hcs : E.right (t.c hz s s) (X.act₁ (s * s) x.2) = 1 := by
    apply P.small.kills₁_act E P.kill_point _ (by rw [hs, one_mul, mul_one])
    change t.l s * L.act₀ s (t.l s) / t.l (s * s) ∈ _
    rw [hs, h1, div_one]
    exact mul_mem hr (P.small.stable₀ s rfl _ hr)
  have eb : t.b hz 1 = 1 := by
    apply Subtype.ext
    change L.act₁ 1 t.s / t.s / L.d (t.l 1) = 1
    rw [map_one, MulAut.one_apply, div_self', h1, map_one, div_one]
  have ec : t.c hz 1 1 = 1 := by
    apply Subtype.ext
    change t.l 1 * L.act₀ 1 (t.l 1) / t.l (1 * 1) = 1
    rw [one_mul, h1, map_one, one_mul, div_one]
  constructor
  · rw [formula, formula, hbs s rfl, hcs, eb, ec]
    simp
  · intro g hg
    have hbg : E.left (t.b hz g) (X.act₀ g (x.1 s)) = 1 :=
      P.large.kills₀_act E P.kill_refl g hg _
        (P.large.point.div_mem (P.large.point.div_mem (P.large.stable₁ g hg _ hb) hb)
          (P.large.differential _ (hc g hg)))
    have hcg : E.right (t.c hz g s / t.c hz s g) (X.act₁ (g * s) x.2) = 1 := by
      apply P.small.kills₁_act E P.kill_point _ (by rw [← mul_assoc s g s, ← hg])
      change t.l g * L.act₀ g (t.l s) / t.l (g * s) /
        (t.l s * L.act₀ s (t.l g) / t.l (s * g)) ∈ _
      rw [hg, div_div_div_cancel_right, mul_comm (t.l g), mul_div_mul_comm,
        ← inv_div (L.act₀ s (t.l g)) (t.l g)]
      exact mul_mem (P.small.cochain.div_mem (P.small.stable₀ g hg _ hr) hr)
        (P.small.cochain.inv_mem (P.diff₀ _ (hc g hg)))
    rw [map_div, MonoidHom.div_apply, div_eq_one] at hcg
    rw [formula, formula, hbs g hg, hbg, hcg, hg, smul_one]

include P h₀ hs hm hx in
theorem localLift : ∃ a, LocalLift ((E.boundary t hz).cup x) s a := by
  obtain ⟨l, h1, hr, hb, hc⟩ := P.exists_log h₀ hz
  exact (P.normalized hz hs l h1 hr hb hc).change hs hm ((E.change t hz l).cup_div hx)

end LocalSupport

/-- Sufficient conditions at a single simple reflection. -/
inductive LocalCriterion (E : TorusLogCup X p M) (s : H)
    (x : (H → U) × V) (z : (H → R) × S) : Prop
  | geometric (N : ReflectionNorm X s x)
  | dual (N : ReflectionNorm Y s z)
  | points (P : PointNorm X s x) (Q : PointNorm Y s z)
  | support (P : LocalSupport E s x z)

def LocalCriterionUpToBoundary (E : TorusLogCup X p M) (s : H)
    (x : (H → U) × V) (z : (H → R) × S) : Prop :=
  ∃ u a, X.IsCycle (x * X.boundary u) ∧ Y.IsCycle (z * Y.boundary a) ∧
    LocalCriterion E s (x * X.boundary u) (z * Y.boundary a)

theorem LocalCriterionUpToBoundary.localLift {E : TorusLogCup X p M}
    (P : LocalCriterionUpToBoundary E s x z)
    (h₀ : Function.Surjective p.f₀) (h₁ : Function.Surjective p.f₁)
    (hz : Y.IsCycle z) (hs : s * s = 1) (hm : ∀ a : M, s • a = a)
    (t : TorusLogarithm p z) : ∃ a, LocalLift ((E.boundary t hz).cup x) s a := by
  obtain ⟨u, a, hx', hz', h⟩ := P
  obtain ⟨b, rfl⟩ := h₀ a
  have hl : ∃ c, LocalLift ((E.boundary (t.shift b) hz').cup (x * X.boundary u)) s c := by
    cases h with
    | geometric N => exact ⟨_, N.localLift _ hs hm hx'⟩
    | dual N => exact N.dual_localLift E h₀ h₁ _ hx' hz' hs hm
    | points P Q => exact of_point_norms E h₀ h₁ _ hx' hz' hs hm P Q
    | support P => exact P.localLift h₀ hz' hs hm hx' _
  rw [E.cup_shift t hz b hz'] at hl
  obtain ⟨c, hc⟩ := hl
  apply hc.change hs hm
  rw [TorusCupBoundary.cup_mul, mul_div_cancel_left]
  exact TorusCupBoundary.cup_boundary _ _

theorem comparison_of_local {Γ N : Type} [Group Γ] [CommGroup N] [MulDistribMulAction H N]
    [MulDistribMulAction Γ N] (E : TorusLogCup X p N) (h₀ : Function.Surjective p.f₀)
    (h₁ : Function.Surjective p.f₁) (ι : H2 (Rep.ofMulDistribMulAction Γ N) →+ Additive ℂˣ)
    {j i : Γ →* H} (hj : ∀ g (a : N), j g • a = g • a)
    {K I : Type*} [Group K] {ρ : K →* H} {α : Γ →* MulAut K} {m : CoxeterMatrix I}
    (T : Twist ρ j i α) (hm : ∀ k (a : N), ρ k • a = a) (cs : CoxeterSystem m K)
    (hp : ∀ g b, ∃ c, α g (cs.simple b) = cs.simple c ∧
      j g * ρ (cs.simple b) = ρ (cs.simple c) * j g)
    (hx : X.IsCycle x) (hz : Y.IsCycle z)
    (h : ∀ b, LocalCriterionUpToBoundary E (ρ (cs.simple b)) x z) :
    value E h₀ h₁ ι j hj x z = value E h₀ h₁ ι i (twist_action hj T hm) x z := by
  let t : TorusLogarithm p z := ⟨fun g => (h₀ (z.1 g)).choose, (h₁ z.2).choose,
    fun g => (h₀ (z.1 g)).choose_spec, (h₁ z.2).choose_spec⟩
  have hl (b) := (h b).localLift h₀ h₁ hz
    (by rw [← map_mul, cs.simple_mul_simple_self, map_one]) (hm _) t
  obtain ⟨S⟩ := exists_splitting ((E.boundary t hz).cup_cycle hx) cs hm hp hl
  exact value_eq E h₀ h₁ ι hj _ t hx hz (S.coboundary T hm hj)

end Langlands.Endoscopy.Weighted.WeylCup
