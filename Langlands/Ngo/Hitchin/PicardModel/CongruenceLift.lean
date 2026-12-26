import Langlands.GroupScheme.Dilatation.Algebra
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.FiniteType

/-! # Lifting points sufficiently close to the image of a generic isomorphism -/

noncomputable section
universe u
open Langlands.GroupScheme.Dilatation

namespace Langlands.Ngo.Hitchin.CongruenceLift

variable {R A B T : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing T]
  [Algebra R A] [Algebra R B] [Algebra R T] {r : R} {f : A →ₐ[R] B}

/-- The map of affine schemes is invertible on the principal open of `r`,
expressed on the functors of points. -/
def OnOpen (r : R) (f : A →ₐ[R] B) : Prop :=
  ∀ (T : Type u) [CommRing T] [Algebra R T], IsUnit (algebraMap R T r) →
    Function.Bijective fun p : B →ₐ[R] T => p.comp f

private abbrev Loc (r : R) (A : Type u) [CommRing A] [Algebra R A] :=
  Localization.Away (algebraMap R A r)

private abbrev loc (r : R) (A : Type u) [CommRing A] [Algebra R A] : A →ₐ[R] Loc r A :=
  IsScalarTower.toAlgHom R A _

private theorem unit (r : R) (A : Type u) [CommRing A] [Algebra R A] :
    IsUnit (algebraMap R (Loc r A) r) := by
  rw [IsScalarTower.algebraMap_apply R A (Loc r A)]
  exact IsLocalization.Away.algebraMap_isUnit _

variable [IsDomain R]

/-- Injectivity on all flat tests, even when the morphism is not a monomorphism. -/
theorem injective [Module.Flat R T] (hr : r ≠ 0) (hf : OnOpen r f) :
    Function.Injective fun p : B →ₐ[R] T => p.comp f := by
  intro x y h
  have he : (loc r T).comp x = (loc r T).comp y :=
    (hf (Loc r T) (unit r T)).1 (congrArg (fun g => (loc r T).comp g) h)
  exact AlgHom.ext fun b => away_injective hr (DFunLike.congr_fun he b)

/-- A single power of the base element clears all denominators in any
finite set of coordinates of the source. -/
theorem denominators [Module.Flat R B] (hr : r ≠ 0) (hf : OnOpen r f) (s : Finset B) :
    ∃ n : ℕ, ∀ b ∈ s, ∃ a : A, f a = algebraMap R B (r ^ n) * b := by
  obtain ⟨g, hg⟩ := (hf (Loc r A) (unit r A)).2 (loc r A)
  let v := (loc r B).comp f
  have hv : IsUnit (v (algebraMap R A r)) := by rw [v.commutes]; exact unit r B
  let w : Loc r A →ₐ[R] Loc r B := IsLocalization.Away.liftAlgHom _ hv
  have hw (a : A) : w (loc r A a) = loc r B (f a) :=
    IsLocalization.Away.lift_eq _ hv _
  have he : w.comp g = loc r B := by
    apply (hf (Loc r B) (unit r B)).1
    change (w.comp g).comp f = _
    rw [AlgHom.comp_assoc, show g.comp f = loc r A from hg]
    exact AlgHom.ext hw
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := IsLocalization.exist_integer_multiples
    (Submonoid.powers (algebraMap R A r)) s g
  refine ⟨n, fun b hb => ?_⟩
  obtain ⟨a, ha⟩ := hn b hb
  change loc r A a = (algebraMap R A r) ^ n • g b at ha
  refine ⟨a, away_injective hr ?_⟩
  change loc r B (f a) = loc r B (algebraMap R B (r ^ n) * b)
  have heb : w (g b) = loc r B b := DFunLike.congr_fun he b
  rw [← hw, ha, Algebra.smul_def, ← map_pow, ← IsScalarTower.algebraMap_apply,
    map_mul, w.commutes, heb, map_mul, AlgHom.commutes]

omit [IsDomain R] in
private theorem descend {L : Type u} [CommRing L] [Algebra R L]
    (j : T →ₐ[R] L) (hj : Function.Injective j) (x : B →ₐ[R] L)
    {s : Set B} (hs : Algebra.adjoin R s = ⊤) (hx : ∀ b ∈ s, x b ∈ j.range) :
    ∃ p : B →ₐ[R] T, j.comp p = x := by
  have h : Algebra.adjoin R s ≤ j.range.comap x := Algebra.adjoin_le fun b hb => hx b hb
  rw [hs] at h
  let e := AlgEquiv.ofInjective j hj
  let z := x.codRestrict j.range (fun b => h (show b ∈ (⊤ : Subalgebra R B) from trivial))
  refine ⟨e.symm.toAlgHom.comp z, AlgHom.ext fun b => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply (z b))

/-- For a finite type flat source, points congruent modulo a fixed power to
an image point lift uniquely. The exponent is independent of the flat test
algebra, the point and its chosen approximation. -/
theorem lift [Module.Flat R B] [Algebra.FiniteType R B] (hr : r ≠ 0) (hf : OnOpen r f) :
    ∃ n : ℕ, ∀ (T : Type u) [CommRing T] [Algebra R T] [Module.Flat R T]
      (y : A →ₐ[R] T) (e : B →ₐ[R] T),
      (∀ a, algebraMap R T (r ^ n) ∣ y a - e (f a)) → ∃! p : B →ₐ[R] T, p.comp f = y := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := B)
  obtain ⟨n, hn⟩ := denominators hr hf s
  refine ⟨n, ?_⟩
  intro T _ _ _ y e hy
  let j := loc r T
  have hj : Function.Injective j := away_injective hr
  obtain ⟨x, hx⟩ := (hf (Loc r T) (unit r T)).2 (j.comp y)
  change x.comp f = j.comp y at hx
  have h (b : B) (hb : b ∈ s) : x b ∈ j.range := by
    obtain ⟨a, ha⟩ := hn b hb
    obtain ⟨t, ht⟩ := hy a
    have hey : y a = algebraMap R T (r ^ n) * (t + e b) := by
      rw [ha, map_mul, AlgHom.commutes] at ht
      rw [sub_eq_iff_eq_add.mp ht, mul_add]
    refine ⟨t + e b, ?_⟩
    have he : x (f a) = j (y a) := DFunLike.congr_fun hx a
    rw [ha, map_mul, AlgHom.commutes, hey, map_mul, AlgHom.commutes] at he
    exact (show IsUnit (algebraMap R (Loc r T) (r ^ n)) by
      rw [map_pow]; exact (unit r T).pow n).mul_left_cancel he.symm
  obtain ⟨p, hp⟩ := descend j hj x hs h
  have he : p.comp f = y := by
    rw [← hp, AlgHom.comp_assoc] at hx
    exact AlgHom.ext fun a => hj (DFunLike.congr_fun hx a)
  exact ⟨p, he, fun q hq => injective hr hf (hq.trans he.symm)⟩

end Langlands.Ngo.Hitchin.CongruenceLift
