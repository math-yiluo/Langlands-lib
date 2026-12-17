import Langlands.CommutativeAlgebra.BeauvilleLaszlo.Proof
import Langlands.CommutativeAlgebra.BeauvilleLaszlo.Patch

/-! # Matching modules on a principal patch -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits TensorProduct Function
open Langlands.CommutativeAlgebra.BeauvilleLaszlo Patching

namespace Langlands.AlgebraicGeometry.BundlePatch

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

variable {A B C D : CommRingCat.{u}} {i : A ⟶ B} {j : A ⟶ C} {p : B ⟶ D} {q : C ⟶ D}

private lemma square (h : Patch i j) (w : IsPushout i j p q) :
    letI := i.hom.toAlgebra
    letI := j.hom.toAlgebra
    letI := p.hom.toAlgebra
    letI := q.hom.toAlgebra
    ∃ t : A, Square t B C D := by
  have hpb := (h.pullback w).map (forget CommRingCat)
  obtain ⟨t, R, r, ht, ht', hB, ha, hc⟩ := h
  let := i.hom.toAlgebra
  let := j.hom.toAlgebra
  let := p.hom.toAlgebra
  let := q.hom.toAlgebra
  let := (i ≫ p).hom.toAlgebra
  let := r.hom.toAlgebra
  let := (j ≫ r).hom.toAlgebra
  have : IsScalarTower A B D := .of_algebraMap_eq' rfl
  have : IsScalarTower A C D := .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom w.w)
  have hD : IsLocalization.Away (j t) D := by
    have W : Algebra.IsPushout A C B D := CommRingCat.isPushout_iff_isPushout.mp w.flip
    have H : IsLocalization (Algebra.algebraMapSubmonoid C (.powers t)) D :=
      (Algebra.isLocalization_iff_isPushout _ B).mpr W
    rw [Algebra.algebraMapSubmonoid_powers] at H
    exact H
  refine ⟨t, congrArg CommRingCat.Hom.hom w.w, ?_, ?_, IsLocalization.Away.algebraMap_isUnit t,
    fun b c hbc => Types.exists_of_isPullback hpb b c hbc, ?_, ?_⟩
  · intro a b hab
    obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (S := B) t hab
    exact (ht.pow n).left hn
  · intro a b hab
    obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (S := D) (j t) hab
    exact (ht'.pow n).left hn
  · change ∀ c : C, ∀ n : ℕ, ∃ a : A, j t ^ n ∣ c - j a
    intro c n
    induction n generalizing c with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨a, he⟩ := ha.surj (r c)
      change r (j a) = r c at he
      obtain ⟨d, hd⟩ := (hc.ker (c - j a)).mp (by change r _ = 0; rw [map_sub, he, sub_self])
      obtain ⟨b, e, hb⟩ := ih d
      exact ⟨a + t * b, e, by rw [map_add, map_mul, ← sub_sub, hd, pow_succ', mul_assoc,
        ← hb, mul_sub]⟩
  · intro d
    obtain ⟨n, c, hc⟩ := IsLocalization.Away.surj (j t) d
    exact ⟨n, c, (mul_comm _ _).trans hc⟩

variable {M X Y Z : Type u} [AddCommGroup M] [Module A M] [AddCommGroup X] [Module B X]
  [AddCommGroup Y] [Module C Y] [AddCommGroup Z] [Module D Z]

/-- A function identifies its target with scalar extension, taking each vector
 to the tensor with first factor one. -/
def Extends (i : A ⟶ B) (a : M → X) : Prop :=
  letI := i.hom.toAlgebra
  ∃ e : B ⊗[A] M ≃ₗ[B] X, ∀ m, e (1 ⊗ₜ[A] m) = a m

/-- The given module realizes the matching pairs, via its two specified maps. -/
def Pairs (a : M → X) (b : M → Y) (c : X → Z) (d : Y → Z) : Prop :=
  (∀ z, c (a z) = d (b z)) ∧ (∀ x y, c x = d y → ∃! z, a z = x ∧ b z = y)

lemma Extends.bijective {X' : Type u} [AddCommGroup X'] [Module B X']
    {a : M → X} {b : M → X'} (ha : Extends i a) (hb : Extends i b)
    (g : X →ₗ[B] X') (hg : ∀ m, g (a m) = b m) : Bijective g := by
  let := i.hom.toAlgebra
  obtain ⟨e, he⟩ := ha
  obtain ⟨e', he'⟩ := hb
  have eq : g.comp e.toLinearMap = e'.toLinearMap := from_one fun m => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, he, he', hg]
  apply (Bijective.of_comp_iff _ e.bijective).mp
  change Bijective (g.comp e.toLinearMap)
  rw [eq]
  exact e'.bijective

lemma Extends.post {X' : Type u} [AddCommGroup X'] [Module B X']
    {a : M → X} (ha : Extends i a) (g : X →ₗ[B] X') (hg : Bijective g) :
    Extends i (fun m => g (a m)) := by
  let := i.hom.toAlgebra
  obtain ⟨e, he⟩ := ha
  exact ⟨e.trans (LinearEquiv.ofBijective _ hg), fun m => congrArg g (he m)⟩

lemma pairs_effective (h : Patch i j) (w : IsPushout i j p q)
    [Module.Finite B X] [Module.Projective B X] [Module.Finite C Y] [Module.Projective C Y]
    {a : M → X} {b : M → Y} {c : X → Z} {d : Y → Z}
    (ha : ∀ x y, a (x + y) = a x + a y) (ha' : ∀ r : A, ∀ x, a (r • x) = i r • a x)
    (hb : ∀ x y, b (x + y) = b x + b y) (hb' : ∀ r : A, ∀ x, b (r • x) = j r • b x)
    (hc : Extends p c) (hd : Extends q d) (H : Pairs a b c d) :
    (Module.Finite A M ∧ Module.Projective A M) ∧ Extends i a ∧ Extends j b := by
  let := i.hom.toAlgebra
  let := j.hom.toAlgebra
  let := p.hom.toAlgebra
  let := q.hom.toAlgebra
  let := Module.compHom X i.hom
  let := Module.compHom Y j.hom
  have := IsScalarTower.of_compHom A B X
  have := IsScalarTower.of_compHom A C Y
  obtain ⟨t, s⟩ := square h w
  obtain ⟨l, hl⟩ := hc
  obtain ⟨r, hr⟩ := hd
  let e := l.trans r.symm
  have hm (x y) : Match e x y ↔ c x = d y := by
    simp only [Match, e, LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq, hl, hr]
  let a' : M →ₗ[A] X := { toFun := a, map_add' := ha, map_smul' := ha' }
  let b' : M →ₗ[A] Y := { toFun := b, map_add' := hb, map_smul' := hb' }
  obtain ⟨hf, hu, hv⟩ := s.matchingPairs e a' b' (fun z => (hm _ _).mpr (H.1 z))
    (fun u v h₁ h₂ => (H.2 _ _ (H.1 v)).unique ⟨h₁, h₂⟩ ⟨rfl, rfl⟩)
    (fun x y he => (H.2 _ _ ((hm x y).mp he)).exists)
  exact ⟨hf, ⟨LinearEquiv.ofBijective _ hu, LinearMap.liftBaseChange_one_tmul _ _⟩,
    ⟨LinearEquiv.ofBijective _ hv, LinearMap.liftBaseChange_one_tmul _ _⟩⟩

lemma pairs_of_extensions (h : Patch i j) (w : IsPushout i j p q)
    [Module.Finite A M] [Module.Projective A M]
    {a : M → X} {b : M → Y} {c : X → Z} {d : Y → Z}
    (ha : Extends i a) (hb : Extends j b) (hc : Extends p c) (hd : Extends q d)
    (hw : ∀ m, c (a m) = d (b m)) : Pairs a b c d := by
  let := i.hom.toAlgebra
  let := j.hom.toAlgebra
  let := p.hom.toAlgebra
  let := q.hom.toAlgebra
  obtain ⟨t, s⟩ := square h w
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  obtain ⟨l, hl⟩ := hc
  obtain ⟨r, hr⟩ := hd
  let E := ((u.baseChange B D _ _).trans l).trans ((v.baseChange C D _ _).trans r).symm
  have hm (x y) : Match E x y ↔ c (u x) = d (v y) := by
    simp only [Match, E, LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq,
      LinearEquiv.baseChange_tmul, hl, hr]
  have H : ∀ z : M, Match E (1 ⊗ₜ[A] z) (1 ⊗ₜ[A] z) := by simp only [hm, hu, hv, hw, implies_true]
  refine ⟨hw, fun x y hxy => ?_⟩
  obtain ⟨x, rfl⟩ := u.surjective x
  obtain ⟨y, rfl⟩ := v.surjective y
  simpa only [← hu, ← hv, EmbeddingLike.apply_eq_iff_eq] using
    s.uniqueMatch E H x y ((hm x y).mpr hxy)

end Langlands.AlgebraicGeometry.BundlePatch
