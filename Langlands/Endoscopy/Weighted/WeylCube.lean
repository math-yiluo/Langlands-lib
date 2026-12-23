import Langlands.Endoscopy.Weighted.WeylSupport

/-! # Removing the cube in the fixed logarithm test -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup
open Principal TorusLogarithm groupCohomology

variable {H M : Type*} [Group H] [CommGroup M] [MulDistribMulAction H M]
  {s : H} {f : H × H → M} (hf : IsMulCocycle₂ f) (hs : s * s = 1) (hm : ∀ a : M, s • a = a)

include hf hs hm in
theorem LocalLift.square : LocalLift (f ^ 2) s (f (s, s) * f (1, 1))⁻¹ := by
  constructor
  · simp only [Pi.pow_apply, mul_inv, pow_two]
    apply Additive.ofMul.injective
    simp only [ofMul_inv, ofMul_mul]
    abel
  · intro g hg
    have h₁ := hf g s s
    have h₂ := hf s g s
    have h₃ := hf s s g
    rw [hs, map_one_snd_of_isMulCocycle₂ hf, ← smul_mul'] at h₁
    rw [hg, hm] at h₂
    rw [hg] at h₁
    rw [hs, map_one_fst_of_isMulCocycle₂ hf, hm, mul_comm (f (1, 1))] at h₃
    rw [Pi.pow_apply, Pi.pow_apply, smul_inv', inv_mul_eq_div, inv_mul_eq_div,
      div_eq_div_iff_mul_eq_mul, ← h₁, h₃, pow_two, pow_two]
    calc
      _ = (f (g, s) * f (s, g)) * (f (g, s) * f (s, s * g)) := by ac_rfl
      _ = _ := by rw [← h₂]; ac_rfl

include hf hs hm in
theorem LocalLift.of_cube {a : M} (h : LocalLift (f ^ 3) s a) :
    LocalLift f s (a / (f (s, s) * f (1, 1))⁻¹) := by
  have t := LocalLift.square hf hs hm
  have e (x : M) : x ^ 3 / x ^ 2 = x := by rw [pow_succ, mul_div_cancel_left]
  have hc : LocalLift (f ^ 3 / f ^ 2) s (a / (f (s, s) * f (1, 1))⁻¹) := by
    constructor
    · rw [Pi.div_apply, Pi.div_apply, div_mul_div_comm, div_mul_div_comm, h.1, t.1]
      simp only [div_eq_mul_inv, mul_inv, inv_inv]
    · intro g hg
      rw [smul_div', Pi.div_apply, Pi.div_apply, div_mul_div_comm, div_mul_div_comm, h.2 g hg, t.2 g hg]
  rwa [show f ^ 3 / f ^ 2 = f by funext x; simp only [Pi.div_apply, Pi.pow_apply, e]] at hc

variable {U V A B R S : Type*} [CommGroup U] [CommGroup V] [CommGroup A] [CommGroup B]
  [CommGroup R] [CommGroup S] {X : TorusComplex H U V} {L : TorusComplex H A B}
  {Y : TorusComplex H R S} {p : L.Map Y} {x : (H → U) × V} {z : (H → R) × S}
  (E : TorusLogCup X p M) (t : TorusLogarithm p z) (hx : X.IsCycle x) (hz : Y.IsCycle z)

def cubeLog : TorusLogarithm p (z ^ 3) where
  l g := t.l g ^ 3
  s := t.s ^ 3
  exp_l g := by rw [map_pow, t.exp_l]; rfl
  exp_s := by rw [map_pow, t.exp_s]; rfl

variable (hc : Y.IsCycle (z ^ 3))

theorem cup_cube (x : (H → U) × V) :
    (E.boundary (cubeLog t) hc).cup x = ((E.boundary t hz).cup x) ^ 3 := by
  have hb (g : H) : (cubeLog t).b hc g = t.b hz g ^ 3 := by
    apply Subtype.ext
    simp only [TorusLogarithm.b, cubeLog, Subgroup.coe_pow, map_pow, div_pow]
  have hl (g h : H) : (cubeLog t).c hc g h = t.c hz g h ^ 3 := by
    apply Subtype.ext
    simp only [TorusLogarithm.c, cubeLog, Subgroup.coe_pow, map_pow, div_pow, mul_pow]
  funext a
  simp only [TorusLogCup.boundary, TorusCupBoundary.cup, Pi.pow_apply, MonoidHom.comp_apply,
    hb, hl, map_pow E.left, map_pow E.right, MonoidHom.pow_apply, mul_pow]

include hs hm hx hc in
theorem LocalSupport.of_cube (h₀ : Function.Surjective p.f₀) (P : LocalSupport E s x (z ^ 3)) :
    ∃ a, LocalLift ((E.boundary t hz).cup x) s a := by
  have h := P.localLift h₀ hc hs hm hx (cubeLog t)
  rw [cup_cube E t hz hc] at h
  obtain ⟨a, ha⟩ := h
  exact ⟨_, ha.of_cube ((E.boundary t hz).cup_cycle hx) hs hm⟩

private def fixedPart {T : Type*} [CommGroup T] (w : MulAut T) (P : Subgroup T) :
    Subgroup T where
  carrier := {a | a ∈ P ∧ w a = a}
  one_mem' := ⟨one_mem _, map_one _⟩
  mul_mem' ha hb := ⟨mul_mem ha.1 hb.1, by rw [map_mul, ha.2, hb.2]⟩
  inv_mem' ha := ⟨inv_mem ha.1, by rw [map_inv, ha.2]⟩

private theorem stable_fixed {T : Type*} [CommGroup T] (w : H →* MulAut T)
    (P : Subgroup T) {g : H} (hg : g * s = s * g) (h : ∀ a ∈ P, w g a ∈ P)
    (a : T) (ha : a ∈ fixedPart (w s) P) : w g a ∈ fixedPart (w s) P := by
  refine ⟨h _ ha.1, ?_⟩
  rw [← MulAut.mul_apply, ← map_mul, ← hg, map_mul, MulAut.mul_apply, ha.2]

namespace LogSupport
variable (P : LogSupport L s)

def fixed : LogSupport L s where
  cochain := fixedPart (L.act₀ s) P.cochain
  point := fixedPart (L.act₁ s) P.point
  stable₀ g hg := stable_fixed _ _ hg (P.stable₀ g hg)
  stable₁ g hg := stable_fixed _ _ hg (P.stable₁ g hg)
  differential a ha := ⟨P.differential _ ha.1, by rw [← L.equivariant, ha.2]⟩

def trivial (L : TorusComplex H A B) (s : H) : LogSupport L s where
  cochain := ⊥
  point := ⊥
  stable₀ _ _ _ h := by rw [Subgroup.mem_bot] at h ⊢; rw [h, map_one]
  stable₁ _ _ _ h := by rw [Subgroup.mem_bot] at h ⊢; rw [h, map_one]
  differential _ h := by rw [Subgroup.mem_bot] at h ⊢; rw [h, map_one]

/-- It suffices to lift the cubes to the fixed part of the complementary
support when the dual cochain is trivial at the reflection. -/
def cubeSupport (hr : z.1 s = 1) (hk : P.kills₀ E (x.1 s))
    (h₀ : ∀ g, g * s = s * g → ∃ a ∈ P.cochain, L.act₀ s a = a ∧ p.f₀ a = z.1 g ^ 3)
    (h₁ : ∃ b ∈ P.point, L.act₁ s b = b ∧ p.f₁ b = z.2 ^ 3) :
    LocalSupport E s x (z ^ 3) where
  small := trivial L s
  large := P.fixed
  nested := bot_le
  diff₀ a ha := Subgroup.mem_bot.mpr (div_eq_one.mpr ha.2)
  diff₁ b hb := Subgroup.mem_bot.mpr (div_eq_one.mpr hb.2)
  refl := ⟨1, one_mem _, by change p.f₀ 1 = z.1 s ^ 3; rw [map_one, hr, one_pow]⟩
  central g hg := by
    obtain ⟨a, ha, he, hp⟩ := h₀ g hg
    exact ⟨a, ⟨ha, he⟩, hp⟩
  point := by
    obtain ⟨b, hb, he, hp⟩ := h₁
    exact ⟨b, ⟨hb, he⟩, hp⟩
  kill_refl b hb := hk b hb.1
  kill_central _ _ b hb := by
    rw [show b = 1 from Subtype.ext (Subgroup.mem_bot.mp hb), map_one, MonoidHom.one_apply]
  kill_point a ha := by
    rw [show a = 1 from Subtype.ext (Subgroup.mem_bot.mp ha), map_one, MonoidHom.one_apply]

end LogSupport
end Langlands.Endoscopy.Weighted.WeylCup
