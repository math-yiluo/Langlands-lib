import Langlands.CommutativeAlgebra.BeauvilleLaszlo.Flat
import Langlands.CommutativeAlgebra.BeauvilleLaszlo.Square
import Mathlib.RingTheory.Localization.BaseChange

/-! # Patching flat algebras along a principal divisor -/

open CategoryTheory CategoryTheory.Limits Function

noncomputable section
universe u
namespace Langlands.CommutativeAlgebra.BeauvilleLaszlo

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {A L B K X Y Z P : CommRingCat.{u}}

/-- Local algebraic hypotheses for a patch with open part `L` and neighbourhood `B`.
The common quotient is specified using a map out of `B`. -/
def Patch (u : A ⟶ L) (v : A ⟶ B) : Prop :=
  ∃ (t : A) (R : CommRingCat.{u}) (r : B ⟶ R),
    letI := u.hom.toAlgebra
    letI := v.hom.toAlgebra
    letI := r.hom.toAlgebra
    letI := (v ≫ r).hom.toAlgebra
    IsRegular t ∧ IsRegular (v t) ∧ IsLocalization.Away t L ∧ Residue t R ∧ Residue (v t) R

variable {u : A ⟶ L} {v : A ⟶ B}

private lemma localization_iff (t : A) (h : letI := u.hom.toAlgebra; IsLocalization.Away t L)
    (m : A ⟶ X) (n : L ⟶ Z) (e : X ⟶ Z) (w : m ≫ e = u ≫ n) :
    letI := m.hom.toAlgebra
    letI := (u ≫ n).hom.toAlgebra
    IsPushout u m n e ↔ IsLocalizedModule.Away t (linear m (u ≫ n) e w) := by
  let := u.hom.toAlgebra
  let := m.hom.toAlgebra
  let := n.hom.toAlgebra
  let := (u ≫ n).hom.toAlgebra
  let : IsScalarTower A L Z := .of_algebraMap_eq' rfl
  exact (pushout_iff_baseChange u m n e w).trans
    (isLocalizedModule_iff_isBaseChange (.powers t) L _).symm

/-- A pullback of compatible flat algebras is flat and induces the two given algebras. -/
lemma Patch.flat (H : Patch u v) (p : A ⟶ P) (x : L ⟶ X) (y : B ⟶ Y)
    (hx : x.hom.Flat) (hy : y.hom.Flat) {f : P ⟶ X} {g : P ⟶ Y} {e : X ⟶ Z} {d : Y ⟶ Z}
    (h : IsPullback f g e d) (hf : p ≫ f = u ≫ x) (hg : p ≫ g = v ≫ y)
    (he : IsPushout v (u ≫ x) (y ≫ d) e) (hd : IsPushout u (v ≫ y) (x ≫ e) d) :
    p.hom.Flat ∧ IsPushout u p x f ∧ IsPushout v p y g := by
  obtain ⟨t, R, r, ht, htv, hL, ha, hb⟩ := H
  let := u.hom.toAlgebra
  let := v.hom.toAlgebra
  let := r.hom.toAlgebra
  let := (v ≫ r).hom.toAlgebra
  let : IsScalarTower A B R := .of_algebraMap_eq' rfl
  let := p.hom.toAlgebra
  let := x.hom.toAlgebra
  let := y.hom.toAlgebra
  let := (u ≫ x).hom.toAlgebra
  let := (v ≫ y).hom.toAlgebra
  let := (y ≫ d).hom.toAlgebra
  let := (v ≫ y ≫ d).hom.toAlgebra
  let : IsScalarTower A L X := .of_algebraMap_eq' rfl
  let : IsScalarTower A B Y := .of_algebraMap_eq' rfl
  let : IsScalarTower A B Z := .of_algebraMap_eq' rfl
  have hu : u.hom.Flat := IsLocalization.flat L (.powers t)
  have : Module.Flat A X := hu.comp hx
  have : Module.Flat B Y := hy
  have htx : Bijective (fun a : X => t • a) := by
    simpa only [algebraMap_smul] using
      (IsLocalization.Away.algebraMap_isUnit (S := L) t).smul_bijective (β := X)
  let f₀ := linear p (u ≫ x) f hf
  let g₀ := linear p (v ≫ y) g hg
  let e₀ := linear (u ≫ x) (v ≫ y ≫ d) e he.w.symm
  let d₀ := linear y (y ≫ d) d rfl
  have h₁ : IsBaseChange B e₀ := (pushout_iff_baseChange v (u ≫ x) (y ≫ d) e he.w.symm).mp he
  have h₂ : IsLocalizedModule.Away t (d₀.restrictScalars A) := by
    let := (x ≫ e).hom.toAlgebra
    let := d.hom.toAlgebra
    let : IsScalarTower A L Z := .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom hd.w.symm)
    let : IsScalarTower A Y Z := .of_algebraMap_eq' rfl
    have HZ : Algebra.IsPushout A L Y Z := CommRingCat.isPushout_iff_isPushout.mp hd
    exact (isLocalizedModule_iff_isBaseChange (.powers t) L _).mpr HZ.out
  have H' := flatPatching (B := B) ha hb ht htv htx f₀ g₀ e₀ d₀ h₁ h₂
    (fun a => congrArg (fun k : P ⟶ Z => k a) h.w)
    (fun _ _ h₁ h₂ => Types.ext_of_isPullback (h.map (forget CommRingCat)) h₁ h₂)
    (fun a b hab => Types.exists_of_isPullback (h.map (forget CommRingCat)) a b hab)
  exact ⟨H'.2.2, (localization_iff (u := u) t hL p x f hf).mpr H'.1,
    (pushout_iff_baseChange v p y g hg).mpr H'.2.1⟩

private lemma saturated (t : A) (hv : IsRegular (v t)) {R : CommRingCat.{u}} (r : B ⟶ R)
    (ha : letI := (v ≫ r).hom.toAlgebra; Residue t R)
    (hb : letI := r.hom.toAlgebra; Residue (v t) R)
    (n : ℕ) (a : A) (b : B) (h : v t ^ n * b = v a) :
    ∃ c : A, t ^ n * c = a ∧ v c = b := by
  let := (v ≫ r).hom.toAlgebra
  let := r.hom.toAlgebra
  induction n generalizing a with
  | zero => exact ⟨a, by simp, by simpa using h.symm⟩
  | succ n ih =>
    rw [pow_succ', mul_assoc] at h
    have hd : t ∣ a := by
      apply (ha.ker a).mp
      change r (v a) = 0
      rw [← h]
      exact (hb.ker _).mpr (dvd_mul_right _ _)
    obtain ⟨a, rfl⟩ := hd
    rw [map_mul] at h
    obtain ⟨c, hc, hc'⟩ := ih a (hv.left h)
    exact ⟨c, by rw [pow_succ', mul_assoc, hc], hc'⟩

/-- The base ring is recovered as the pullback of its two restrictions. -/
lemma Patch.pullback (H : Patch u v) {i : L ⟶ K} {j : B ⟶ K}
    (h : IsPushout u v i j) : IsPullback u v i j := by
  obtain ⟨t, R, r, ht, htv, hL, ha, hb⟩ := H
  let := u.hom.toAlgebra
  let := v.hom.toAlgebra
  let := (u ≫ i).hom.toAlgebra
  have hu : Injective u := by
    intro a b hab
    obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (S := L) t hab
    exact (ht.pow n).left hn
  have hj : Injective j := by
    have := (localization_iff (u := u) t hL v i j h.w.symm).mp h
    intro a b hab
    obtain ⟨n, hn⟩ := IsLocalizedModule.Away.exists_of_eq t
      (f := linear v (u ≫ i) j h.w.symm) (x := a) (y := b) hab
    simp only [Algebra.smul_def, map_pow] at hn
    exact (htv.pow n).left hn
  have : ReflectsLimit (cospan i j) (forget CommRingCat) :=
    reflectsLimit_of_reflectsIsomorphisms _ _
  refine IsPullback.of_map (forget CommRingCat) h.w ?_
  refine (Types.isPullback_iff _ _ _ _).mpr ⟨?_, fun _ _ hab => hu hab.1, ?_⟩
  · rw [← Functor.map_comp, ← Functor.map_comp, h.w]
  intro x y hxy
  change i x = j y at hxy
  obtain ⟨n, a, hx⟩ := IsLocalization.Away.surj t x
  change x * u t ^ n = u a at hx
  have e (a : A) : i (u a) = j (v a) := congrArg (fun k : A ⟶ K => k a) h.w
  have he : v t ^ n * y = v a := by
    apply hj
    rw [map_mul, map_pow, ← hxy, ← e, ← e, mul_comm, ← map_pow, ← map_mul, hx]
  obtain ⟨c, hc, hc'⟩ := saturated t htv r ha hb n a y he
  refine ⟨c, ?_, hc'⟩
  change u c = x
  apply ((IsLocalization.Away.algebraMap_isUnit (S := L) t).pow n).mul_right_cancel
  change u c * u t ^ n = x * u t ^ n
  rw [hx, mul_comm, ← map_pow, ← map_mul, hc]

/-- The ring pullback remains a pullback on extension by any flat algebra. -/
lemma Patch.pullback_flat (H : Patch u v) {i : L ⟶ K} {j : B ⟶ K}
    (h : IsPushout u v i j) (p : A ⟶ P) (hp : p.hom.Flat)
    {f : P ⟶ X} {g : P ⟶ Y} {e : X ⟶ Z} {d : Y ⟶ Z}
    {x : L ⟶ X} {y : B ⟶ Y} {z : K ⟶ Z}
    (hx : IsPushout p u f x) (hy : IsPushout p v g y) (hz : IsPushout p (u ≫ i) (f ≫ e) z)
    (he : i ≫ z = x ≫ e) (hd : j ≫ z = y ≫ d) (w : f ≫ e = g ≫ d) :
    IsPullback f g e d := by
  let m := pullback.lift f g w
  have hm : IsPushout p (𝟙 A) m (p ≫ m) :=
    pushout_pullbacks p hp (𝟙 A) u v (u ≫ i) m f g (f ≫ e) (H.pullback h)
      (.of_hasPullback e d) (Category.id_comp _) (Category.id_comp _) rfl h.w.symm
      (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) rfl w.symm
      (p ≫ m) x y z (Category.id_comp _) hx hy hz
      (by simp [m, hx.w]) (by simp [m, hy.w]) he hd
  have : IsIso m := hm.isIso_inl_of_isIso
  exact .of_iso_pullback ⟨w⟩ (asIso m) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

end Langlands.CommutativeAlgebra.BeauvilleLaszlo
