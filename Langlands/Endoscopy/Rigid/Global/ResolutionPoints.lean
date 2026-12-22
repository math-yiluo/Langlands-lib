import Langlands.Endoscopy.Rigid.Global.Resolution
import Mathlib.Algebra.Module.Projective

/-! # Split points of the two-term rigid resolution

Kaletha, *Global rigid inner forms*, §3.5, Lemma 3.5.1 and (3.17).
The point sequence is left exact over a general coefficient ring.
The vertical transitions are surjective for both tori.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.Resolution

open Galois

universe u w

/-- Split points with character group `L`, given the discrete topology at each level. -/
def Points (L : Type u) [AddCommGroup L] (R : Type w) [CommRing R] := Multiplicative L →* Rˣ

namespace Points

variable (L : Type u) [AddCommGroup L] (R : Type w) [CommRing R]

instance : CommGroup (Points L R) := inferInstanceAs (CommGroup (Multiplicative L →* Rˣ))
instance : TopologicalSpace (Points L R) := ⊥
instance : DiscreteTopology (Points L R) := ⟨rfl⟩

variable {L R} {L' : Type u} [AddCommGroup L']

/-- Evaluate the character `a`. -/
def eval (p : Points L R) (a : L) : Rˣ := (show Multiplicative L →* Rˣ from p) (.ofAdd a)

@[ext] theorem ext {p q : Points L R} (h : ∀ a, p.eval a = q.eval a) : p = q :=
  MonoidHom.ext fun a => h a.toAdd

@[simp] theorem one_eval (a : L) : (1 : Points L R).eval a = 1 := rfl
@[simp] theorem mul_eval (p q : Points L R) (a : L) :
    (p * q).eval a = p.eval a * q.eval a := rfl

theorem eval_zero (p : Points L R) : p.eval 0 = 1 :=
  map_one (show Multiplicative L →* Rˣ from p)

theorem eval_add (p : Points L R) (a b : L) : p.eval (a + b) = p.eval a * p.eval b :=
  map_mul (show Multiplicative L →* Rˣ from p) (.ofAdd a) (.ofAdd b)

variable (R) in
/-- Precompose by a map on character groups. -/
def pull (f : L →ₗ[ℤ] L') : Points L' R →* Points L R where
  toFun p := (show Multiplicative L' →* Rˣ from p).comp
    (AddMonoidHom.toMultiplicative f.toAddMonoidHom)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem pull_eval (f : L →ₗ[ℤ] L') (p : Points L' R) (a : L) :
    (pull R f p).eval a = p.eval (f a) := rfl

private theorem split (f : L →ₗ[ℤ] L') (hf : Function.Injective f)
    [Module.Free ℤ (L' ⧸ LinearMap.range f)] : ∃ g : L' →ₗ[ℤ] L, Function.LeftInverse g f := by
  let B := LinearMap.range f
  obtain ⟨s, hs⟩ := Module.projective_lifting_property B.mkQ LinearMap.id B.mkQ_surjective
  let r : L' →ₗ[ℤ] L' := LinearMap.id - s.comp B.mkQ
  have hm (x : L') : r x ∈ B := by
    apply (Submodule.Quotient.mk_eq_zero B).mp
    change B.mkQ (x - s (B.mkQ x)) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (LinearMap.congr_fun hs (B.mkQ x)).symm
  let p := LinearMap.codRestrict B r hm
  let e := LinearEquiv.ofInjective f hf
  refine ⟨e.symm.toLinearMap.comp p, fun x => ?_⟩
  change e.symm (p (f x)) = x
  apply e.symm_apply_eq.mpr
  apply Subtype.ext
  change f x - s (B.mkQ (f x)) = f x
  have hzero : B.mkQ (f x) = 0 := (Submodule.Quotient.mk_eq_zero B).mpr ⟨x, rfl⟩
  rw [hzero, map_zero, sub_zero]

variable (R) in
theorem pull_surjective (f : L →ₗ[ℤ] L') (hf : Function.Injective f)
    [Module.Free ℤ (L' ⧸ LinearMap.range f)] : Function.Surjective (pull R f) := by
  obtain ⟨g, hg⟩ := split f hf
  intro p
  refine ⟨pull R g p, ext fun a => ?_⟩
  rw [pull_eval, pull_eval, hg]

end Points

variable {F : Type u} [Field F] [NumberField F] (ι : PlaceEmbeddings F (AlgebraicClosure F))
  (i : Index F) (R : Type w) [CommRing R]

/-- The split coordinates of `Tᵢ(R)` in (3.17). -/
abbrev TPoints := Points (Y ι i) R

/-- The split coordinates of `Uᵢ(R)` in (3.17). -/
abbrev UPoints := Points (X ι i) R

/-- The inclusion of the rigid band at level `i`. -/
def embed : LevelPoints ι i R →* TPoints ι i R := Points.pull R (present ι i)

/-- The isogeny on split coordinates. -/
def isogeny : TPoints ι i R →* UPoints ι i R := Points.pull R (X ι i).subtype

theorem embed_eval (p : LevelPoints ι i R) (y : Y ι i) :
    (embed ι i R p).eval y = p.eval (present ι i y) := rfl

theorem isogeny_eval (t : TPoints ι i R) (x : X ι i) :
    (isogeny ι i R t).eval x = t.eval x.val := rfl

theorem embed_injective : Function.Injective (embed ι i R) := by
  intro p q e
  apply LevelPoints.ext
  intro φ
  obtain ⟨y, rfl⟩ := present_surjective ι i φ
  exact congrArg (fun t : TPoints ι i R => t.eval y) e

theorem isogeny_embed (p : LevelPoints ι i R) : isogeny ι i R (embed ι i R p) = 1 := by
  apply Points.ext
  intro x
  rw [isogeny_eval, embed_eval, show present ι i x.val = 0 from x.property,
    LevelPoints.eval_zero, Points.one_eval]

/-- The point sequence (3.17) is exact at the middle torus. -/
theorem isogeny_eq_one_iff (t : TPoints ι i R) :
    isogeny ι i R t = 1 ↔ ∃ p : LevelPoints ι i R, embed ι i R p = t := by
  refine ⟨fun ht => ?_, ?_⟩
  · let f := AddMonoidHom.toMultiplicative (present ι i).toAddMonoidHom
    let g : Multiplicative (Y ι i) →* Rˣ := t
    have hf : Function.Surjective f := by
      intro φ
      obtain ⟨y, hy⟩ := present_surjective ι i φ.toAdd
      exact ⟨.ofAdd y, congrArg Multiplicative.ofAdd hy⟩
    have hk : f.ker ≤ g.ker := by
      intro y hy
      let x : X ι i := ⟨y.toAdd, show present ι i y.toAdd = 0 from hy⟩
      exact congrArg (fun u : UPoints ι i R => u.eval x) ht
    obtain ⟨s, hs⟩ := hf.hasRightInverse
    exact ⟨f.liftOfRightInverseAux s hs g hk,
      Points.ext fun y => f.liftOfRightInverseAux_comp_apply s hs g hk (.ofAdd y)⟩
  · rintro ⟨p, rfl⟩
    exact isogeny_embed ι i R p

variable {i} {j k : Index F}

/-- Transition on the first torus. -/
def downT (h : i ≤ j) : TPoints ι j R →* TPoints ι i R := Points.pull R (incY ι h)

/-- Transition on the second torus. -/
def downU (h : i ≤ j) : UPoints ι j R →* UPoints ι i R := Points.pull R (incX ι h)

theorem downT_surjective (h : i ≤ j) : Function.Surjective (downT ι R h) := by
  let := free_coker_incY ι h
  exact Points.pull_surjective R _ (incY_injective ι h)

theorem downU_surjective (h : i ≤ j) : Function.Surjective (downU ι R h) := by
  let := free_coker_incX ι h
  exact Points.pull_surjective R _ (incX_injective ι h)

theorem downT_embed (h : i ≤ j) (p : LevelPoints ι j R) :
    downT ι R h (embed ι j R p) = embed ι i R (LevelPoints.transition ι R h p) := by
  apply Points.ext
  intro y
  exact congrArg p.eval (present_incY ι h y)

theorem downU_isogeny (h : i ≤ j) (t : TPoints ι j R) :
    downU ι R h (isogeny ι j R t) = isogeny ι i R (downT ι R h t) := rfl

theorem downT_trans (h : i ≤ j) (h' : j ≤ k) (h'' : i ≤ k) (t : TPoints ι k R) :
    downT ι R h (downT ι R h' t) = downT ι R h'' t :=
  Points.ext fun y => congrArg t.eval (incY_trans ι h h' h'' y)

theorem downU_trans (h : i ≤ j) (h' : j ≤ k) (h'' : i ≤ k) (u : UPoints ι k R) :
    downU ι R h (downU ι R h' u) = downU ι R h'' u :=
  Points.ext fun x => congrArg u.eval (incX_trans ι h h' h'' x)

theorem downT_self (h : i ≤ i) (t : TPoints ι i R) : downT ι R h t = t :=
  Points.ext fun y => congrArg t.eval (incY_self ι h y)

theorem downU_self (h : i ≤ i) (u : UPoints ι i R) : downU ι R h u = u :=
  Points.ext fun x => congrArg u.eval (incX_self ι h x)

end Langlands.Endoscopy.Rigid.Global.Resolution
