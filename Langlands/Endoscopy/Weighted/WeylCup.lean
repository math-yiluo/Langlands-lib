import Langlands.Endoscopy.Weighted.TorusCupBoundary
import Mathlib.GroupTheory.Coxeter.Basic

/-! # Pullback of an evaluation cup along a Weyl twist -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup
open groupCohomology

variable {H G K M : Type*} [Group H] [Group G] [Group K] [CommGroup M]
  [MulDistribMulAction H M] {f : H × H → M}

/-- Coordinates in the extension defined by the two-cocycle. We use only
the monoid structure, and allow unnormalized cocycles. -/
@[ext] structure Extension (hf : IsMulCocycle₂ f) where
  base : H
  scalar : M

namespace Extension
variable {hf : IsMulCocycle₂ f}

instance : Monoid (Extension hf) where
  mul a b := ⟨a.base * b.base, a.scalar * a.base • b.scalar * f (a.base, b.base)⟩
  one := ⟨1, (f (1, 1))⁻¹⟩
  mul_assoc a b c := by
    apply Extension.ext
    · exact mul_assoc _ _ _
    · change a.scalar * a.base • b.scalar * f (a.base, b.base) *
          (a.base * b.base) • c.scalar * f (a.base * b.base, c.base) =
        a.scalar * a.base • (b.scalar * b.base • c.scalar * f (b.base, c.base)) *
          f (a.base, b.base * c.base)
      simp only [smul_mul', mul_smul, mul_assoc]
      rw [← hf]
      ac_rfl
  one_mul a := by
    apply Extension.ext
    · exact one_mul _
    · change (f (1, 1))⁻¹ * (1 : H) • a.scalar * f (1, a.base) = a.scalar
      rw [one_smul, map_one_fst_of_isMulCocycle₂ hf a.base, inv_mul_cancel_comm]
  mul_one a := by
    apply Extension.ext
    · exact mul_one _
    · change a.scalar * a.base • (f (1, 1))⁻¹ * f (a.base, 1) = a.scalar
      rw [map_one_snd_of_isMulCocycle₂ hf a.base, smul_inv', inv_mul_cancel_right]

theorem base_mul (a b : Extension hf) : (a * b).base = a.base * b.base := rfl
theorem scalar_mul (a b : Extension hf) :
    (a * b).scalar = a.scalar * a.base • b.scalar * f (a.base, b.base) := rfl

variable (hf)

def proj : Extension hf →* H where
  toFun := base
  map_one' := rfl
  map_mul' _ _ := rfl

def sectionOf (g : H) : Extension hf := ⟨g, 1⟩

end Extension

open Extension
variable {ρ : K →* H} {j i : G →* H} {α : G →* MulAut K}
  {hf : IsMulCocycle₂ f}

/-- With the reference map `j`, the twist `i` comes from the cocycle `w`. -/
structure Twist (ρ : K →* H) (j i : G →* H) (α : G →* MulAut K) where
  w : G → K
  cocycle : ∀ g h, w (g * h) = w g * α g (w h)
  eq : ∀ g, i g = ρ (w g) * j g

/-- The splitting is equivariant under conjugation by the reference lifts. -/
structure Splitting (hf : IsMulCocycle₂ f) (ρ : K →* H) (j : G →* H) (α : G →* MulAut K) where
  lift : K →* Extension hf
  over : ∀ k, (lift k).base = ρ k
  equiv : ∀ g k, sectionOf hf (j g) * lift k = lift (α g k) * sectionOf hf (j g)

namespace Splitting
variable (S : Splitting hf ρ j α) (T : Twist ρ j i α)

def twisted (g : G) : Extension hf := S.lift (T.w g) * sectionOf hf (j g)

theorem base_twisted (g : G) : (S.twisted T g).base = i g := by
  rw [twisted, base_mul, S.over, T.eq]
  rfl

theorem twisted_mul (g h : G) :
    S.twisted T g * S.twisted T h =
      S.lift (T.w (g * h)) * (sectionOf hf (j g) * sectionOf hf (j h)) := by
  rw [twisted, twisted, T.cocycle, map_mul, mul_assoc, ← mul_assoc (sectionOf hf (j g)),
    S.equiv, mul_assoc, mul_assoc]

variable [MulDistribMulAction G M]
include S T in
theorem coboundary (hρ : ∀ k (a : M), ρ k • a = a) (hj : ∀ g (a : M), j g • a = g • a) :
    IsMulCoboundary₂ ((fun t : G × G => f (j t.1, j t.2)) /
      (fun t : G × G => f (i t.1, i t.2))) := by
  refine ⟨fun g => (S.twisted T g).scalar, fun g h => ?_⟩
  have he := congrArg Extension.scalar (S.twisted_mul T g h)
  rw [scalar_mul, S.base_twisted, S.base_twisted, scalar_mul, S.over, hρ, scalar_mul] at he
  have ha (a : M) : i g • a = g • a := by rw [T.eq, mul_smul, hρ, hj]
  have hb : (S.twisted T (g * h)).scalar =
      (S.lift (T.w (g * h))).scalar * f (ρ (T.w (g * h)), j g * j h) := by
    rw [twisted, scalar_mul, S.over, hρ, sectionOf, map_mul, mul_one]
  simp only [sectionOf, base_mul, ha, smul_one, one_mul] at he
  rw [mul_right_comm (S.lift (T.w (g * h))).scalar, ← hb] at he
  change g • (S.twisted T h).scalar / (S.twisted T (g * h)).scalar * (S.twisted T g).scalar =
    f (j g, j h) / f (i g, i h)
  rw [div_mul_eq_mul_div, div_eq_div_iff_mul_eq_mul, mul_comm (g • _), he, mul_comm]

end Splitting

variable {I : Type*} {m : CoxeterMatrix I} (cs : CoxeterSystem m K)

/-- It suffices to lift the simple reflections subject to the Coxeter
relations and the reference action on these generators. -/
def ofSimple (s : I → Extension hf) (hr : m.IsLiftable s)
    (hs : ∀ a, (s a).base = ρ (cs.simple a))
    (he : ∀ g a, ∃ b, α g (cs.simple a) = cs.simple b ∧
      sectionOf hf (j g) * s a = s b * sectionOf hf (j g)) :
    Splitting hf ρ j α where
  lift := cs.lift ⟨s, hr⟩
  over k := by
    have eq : (proj hf).comp (cs.lift ⟨s, hr⟩) = ρ := by
      apply cs.ext_simple
      intro a
      rw [MonoidHom.comp_apply, cs.lift_apply_simple]
      exact hs a
    exact DFunLike.congr_fun eq k
  equiv g k := by
    induction k using cs.simple_induction with
    | simple a =>
      obtain ⟨b, h, h'⟩ := he g a
      rw [h, cs.lift_apply_simple, cs.lift_apply_simple]
      exact h'
    | one => rw [map_one, map_one, map_one, one_mul, mul_one]
    | mul a b ha hb => rw [map_mul, ← mul_assoc, ha, mul_assoc, hb, map_mul, map_mul, mul_assoc]

theorem simple_equiv (g : G) (a b : Extension hf) (hb : b.base = j g * a.base * (j g)⁻¹)
    (h : j g • a.scalar * f (j g, a.base) = b.scalar * f (b.base, j g)) :
    sectionOf hf (j g) * a = b * sectionOf hf (j g) := by
  apply Extension.ext
  · change j g * a.base = b.base * j g
    rw [hb, inv_mul_cancel_right]
  · simpa only [scalar_mul, sectionOf, one_mul, smul_one, mul_one] using h

end Langlands.Endoscopy.Weighted.WeylCup
