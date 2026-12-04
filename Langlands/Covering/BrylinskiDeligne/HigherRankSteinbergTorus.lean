import Langlands.Covering.BrylinskiDeligne.HigherRankSteinbergWeyl
import Langlands.LinearAlgebra.RootDatumSimpleCorootEquiv
import Mathlib.GroupTheory.Subgroup.Centralizer

/-! # The torus subgroup of the Steinberg presentation -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Matrix
open scoped CategoryTheory.MonObj

namespace Langlands.Covering.BrylinskiDeligne.HigherRankSteinberg

open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence

variable {J X Y : Type u} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum J X Y}
  {b : P.Base} [Finite J] [P.IsReduced] (D : ChevalleyLieData P b) {k : Type u} [Field k]
  (M : D.toChevalleyData.ChevGroup k)

local notation "f" => matrixProjection D M
local notation "opp" => negIndex P
local notation "ω" i:max => w D i (1 : kˣ)

/-- Conjugation induces the indicated permutation of the root lines with unit scales. -/
def ConjugatesRoots (g : ChevQuotient D k) (p : Equiv.Perm J) : Prop :=
  ∀ j, ∃ c : kˣ, ∀ t : k, g * x D j t * g⁻¹ = x D (p j) ((c : k) * t)

namespace ConjugatesRoots

protected theorem one : ConjugatesRoots D (1 : ChevQuotient D k) 1 := by
  intro j
  refine ⟨1, fun t => ?_⟩
  simp

protected theorem mul {g z : ChevQuotient D k} {p q : Equiv.Perm J}
    (hg : ConjugatesRoots D g p) (hz : ConjugatesRoots D z q) :
    ConjugatesRoots D (g * z) (p * q) := by
  intro j
  obtain ⟨c, hc⟩ := hz j
  obtain ⟨d, hd⟩ := hg (q j)
  refine ⟨d * c, fun t => ?_⟩
  calc
    _ = g * (z * x D j t * z⁻¹) * g⁻¹ := by group
    _ = x D (p (q j)) ((d : k) * ((c : k) * t)) := by rw [hc, hd]
    _ = _ := by simp only [Equiv.Perm.mul_apply, Units.val_mul, mul_assoc]

protected theorem inv {g : ChevQuotient D k} {p : Equiv.Perm J}
    (hg : ConjugatesRoots D g p) : ConjugatesRoots D g⁻¹ p⁻¹ := by
  intro j
  obtain ⟨c, hc⟩ := hg (p.symm j)
  refine ⟨c⁻¹, fun t => ?_⟩
  have he := hc (((c⁻¹ : kˣ) : k) * t)
  rw [← mul_assoc, show (c : k) * ((c⁻¹ : kˣ) : k) = 1 from c.mul_inv,
    one_mul, Equiv.apply_symm_apply] at he
  change _ = x D (p.symm j) (((c⁻¹ : kˣ) : k) * t)
  rw [← he]
  group

end ConjugatesRoots

/-- Conjugation carries a root-generated subgroup into another if it carries the generators. -/
theorem conj_mem_rootsSub {g z : ChevQuotient D k} {S T : Set J}
    (h : ∀ j ∈ S, ∀ t : k, g * x D j t * g⁻¹ ∈ rootsSub D T) (hz : z ∈ rootsSub D S) :
    g * z * g⁻¹ ∈ rootsSub D T :=
  rootsSub_le D (H := (rootsSub D T).comap (MulAut.conj g).toMonoidHom) h hz

/-- The permutation of the root indices induced by a list of simple reflections. -/
def wordPerm : List b.support → Equiv.Perm J
  | [] => 1
  | i :: l => P.reflectionPerm i * wordPerm l

omit [Finite J] [P.IsReduced] in
@[simp] theorem wordPerm_nil : (wordPerm ([] : List b.support)) = 1 := rfl

omit [Finite J] [P.IsReduced] in
@[simp] theorem wordPerm_cons (i : b.support) (l : List b.support) :
    wordPerm (i :: l) = P.reflectionPerm i * wordPerm l := rfl

omit [Finite J] [P.IsReduced] in
@[simp] theorem wordPerm_append_singleton (l : List b.support) (i : b.support) :
    wordPerm (l ++ [i]) = wordPerm l * P.reflectionPerm i := by
  induction l with
  | nil => simp
  | cons j l ih => simp only [List.cons_append, wordPerm_cons, ih, mul_assoc]

omit [Finite J] [P.IsReduced] in
@[simp] theorem wordPerm_opp (l : List b.support) (j : J) :
    wordPerm l (opp j) = opp (wordPerm l j) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [wordPerm_cons, Equiv.Perm.mul_apply, ih, reflect_opp]

omit [Finite J] [P.IsReduced] in
private theorem root_wordPerm (l : List b.support) (j : J) :
    P.root (wordPerm l j) = weylWord P b l (P.root j) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [wordPerm_cons, Equiv.Perm.mul_apply, RootPairing.root_reflectionPerm, ih, weylWord_cons]

/-- Every root index is obtained by a simple reflection word from a simple root. -/
theorem exists_wordPerm_simple (j : J) : ∃ (l : List b.support) (i : b.support), wordPerm l i = j := by
  obtain ⟨l, i, hi⟩ := exists_weylWord_root (b := b) j
  exact ⟨l, i, P.root.injective ((root_wordPerm l i).trans hi.symm)⟩

/-- The product of simple Weyl representatives along a list. -/
def liftWord (l : List b.support) : ChevQuotient D k := (l.map fun i : b.support => ω i).prod

@[simp] theorem liftWord_nil : liftWord (k := k) D [] = 1 := rfl

@[simp] theorem liftWord_cons (i : b.support) (l : List b.support) :
    liftWord (k := k) D (i :: l) = ω i * liftWord D l := rfl

@[simp] theorem liftWord_append_singleton (l : List b.support) (i : b.support) :
    liftWord (k := k) D (l ++ [i]) = liftWord D l * ω i := by
  simp [liftWord]

omit [Finite J] [P.IsReduced] in
/-- An element normalizes a generated subgroup when it and its inverse conjugate every
generator into that subgroup. -/
theorem mem_normalizer_closure_of_conj {G : Type*} [Group G] {s : Set G} {g : G}
    (h₁ : ∀ z ∈ s, g * z * g⁻¹ ∈ Subgroup.closure s)
    (h₂ : ∀ z ∈ s, g⁻¹ * z * g ∈ Subgroup.closure s) :
    g ∈ Subgroup.normalizer (Subgroup.closure s : Set G) := by
  have c₁ : Subgroup.closure s ≤ (Subgroup.closure s).comap (MulAut.conj g).toMonoidHom :=
    (Subgroup.closure_le _).mpr h₁
  have c₂ : Subgroup.closure s ≤ (Subgroup.closure s).comap (MulAut.conj g⁻¹).toMonoidHom := by
    refine (Subgroup.closure_le _).mpr fun z hz => ?_
    change g⁻¹ * z * g⁻¹⁻¹ ∈ Subgroup.closure s
    rw [inv_inv]
    exact h₂ z hz
  refine Subgroup.mem_normalizer_iff.mpr fun z => ⟨fun hz => c₁ hz, fun hz => ?_⟩
  have h₃ : g⁻¹ * (g * z * g⁻¹) * g⁻¹⁻¹ ∈ Subgroup.closure s := c₂ hz
  rwa [show g⁻¹ * (g * z * g⁻¹) * g⁻¹⁻¹ = z by group] at h₃

/-- The subgroup generated by the torus words. -/
def torusSub : Subgroup (ChevQuotient D k) := Subgroup.closure {g | ∃ j a, h D j a = g}

theorem h_mem_torusSub (j : J) (a : kˣ) : h D j a ∈ torusSub D :=
  Subgroup.subset_closure ⟨j, a, rfl⟩

theorem torusSub_le {S : Subgroup (ChevQuotient D k)} (hs : ∀ j a, h D j a ∈ S) : torusSub D ≤ S :=
  (Subgroup.closure_le _).mpr (by rintro _ ⟨j, a, rfl⟩; exact hs j a)

theorem matrixProjection_mem_torusSub {g : ChevQuotient D k} (hg : g ∈ torusSub D) :
    f g ∈ D.toChevalleyData.torusSub k := by
  refine torusSub_le D (S := (D.toChevalleyData.torusSub k).comap f) ?_ hg
  intro j a
  change f (h D j a) ∈ D.toChevalleyData.torusSub k
  rw [matrixProjection_h]
  exact ChevalleyData.torusHom_mem_torusSub _

theorem simpleWeyl_inv (i : b.support) : (ω i)⁻¹ = h D i (-1 : kˣ) * ω i :=
  (w_inv D i (1 : kˣ)).trans (w_eq_h_mul D i (-1 : kˣ))

theorem simpleWeyl_square (i : b.support) : ω i * ω i = h D i (-1 : kˣ) := by
  have he : h D i (-1 : kˣ) = (ω i)⁻¹ * (ω i)⁻¹ := by
    change w D i (-1 : kˣ) * w D i (-1 : kˣ) = _
    rw [w_inv D i (1 : kˣ)]
  calc
    _ = (h D i (-1 : kˣ))⁻¹ := by rw [he, _root_.mul_inv_rev, inv_inv]
    _ = _ := by
      change (hHom D i (-1 : kˣ))⁻¹ = hHom D i (-1 : kˣ)
      have hn : (-1 : kˣ)⁻¹ = -1 := by
        apply Units.ext
        simp
      rw [← map_inv (hHom D i), hn]

/-- Root scaling by a coroot point. -/
def torusScale (i : J) (a : kˣ) (j : J) : kˣ :=
  ChevalleyData.corootChar (P := P) i a (Multiplicative.ofAdd (P.root j))

omit [Finite J] [P.IsReduced] in
private theorem torusScale_opp (i : J) (a : kˣ) (j : J) :
    torusScale (P := P) i a (opp j) = (torusScale (P := P) i a j)⁻¹ := by
  simp only [torusScale, root_negIndex, ofAdd_neg, map_inv]

section ConnectedBase

variable (hconn : b.cartanMatrix.IsIndecomposable) [Nontrivial b.support]

include M hconn

theorem simpleWeyl_conjugatesRoots (i : b.support) (a : kˣ) :
    ConjugatesRoots D (w D i a) (P.reflectionPerm i) :=
  fun j => ⟨weylScale D M i a j, simpleWeyl_conj D M hconn i a j⟩

theorem liftWord_conjugatesRoots (l : List b.support) :
    ConjugatesRoots D (liftWord (k := k) D l) (wordPerm l) := by
  induction l with
  | nil => exact ConjugatesRoots.one D
  | cons i l ih => exact (simpleWeyl_conjugatesRoots D M hconn i 1).mul D ih

private theorem simpleTorus_conjugatesRoots (i : b.support) (a : kˣ) :
    ConjugatesRoots D (h D i a) 1 := by
  have hw := (simpleWeyl_conjugatesRoots D M hconn i a).mul D
    (simpleWeyl_conjugatesRoots D M hconn i (-1))
  have hp : P.reflectionPerm (i : J) * P.reflectionPerm i = 1 := by
    ext j
    exact P.reflectionPerm_self _ _
  rw [hp] at hw
  exact hw

variable [Module.Finite ℤ X] [Module.Free ℤ X]

theorem liftWord_conj_h (l : List b.support) (j : J) (a : kˣ) :
    liftWord D l * h D j a * (liftWord D l)⁻¹ = h D (wordPerm l j) a := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [liftWord_cons]
    calc
      _ = ω i * (liftWord D l * h D j a * (liftWord D l)⁻¹) * (ω i)⁻¹ := by group
      _ = _ := by simp only [wordPerm_cons, Equiv.Perm.mul_apply, ih, simpleWeyl_conj_h D M hconn]

theorem liftWord_conj_w (l : List b.support) (j : J) (a : kˣ) :
    ∃ c : kˣ, liftWord D l * w D j a * (liftWord D l)⁻¹ = w D (wordPerm l j) (c * a) := by
  induction l with
  | nil => exact ⟨1, by simp⟩
  | cons i l ih =>
    obtain ⟨c, hc⟩ := ih
    let d := weylScale D M i (1 : kˣ) (wordPerm l j)
    refine ⟨d * c, ?_⟩
    rw [liftWord_cons]
    calc
      _ = ω i * (liftWord D l * w D j a * (liftWord D l)⁻¹) * (ω i)⁻¹ := by group
      _ = _ := by
        rw [hc, simpleWeyl_conj_w D M hconn]
        simp only [d, wordPerm_cons, Equiv.Perm.mul_apply, mul_assoc]

theorem simpleWeyl_mem_normalizer_torusSub (i : b.support) (a : kˣ) :
    w D i a ∈ Subgroup.normalizer (↑(torusSub (k := k) D) : Set (ChevQuotient D k)) := by
  unfold torusSub
  apply mem_normalizer_closure_of_conj
  · rintro _ ⟨j, t, rfl⟩
    rw [simpleWeyl_conj_h D M hconn]
    exact h_mem_torusSub D _ _
  · rintro _ ⟨j, t, rfl⟩
    have e : (w D i a)⁻¹ * h D j t * w D i a = w D i (-a) * h D j t * (w D i (-a))⁻¹ := by
      rw [w_inv D i a, w_inv D i (-a), neg_neg]
    rw [e, simpleWeyl_conj_h D M hconn]
    exact h_mem_torusSub D _ _

theorem liftWord_mem_normalizer_torusSub (l : List b.support) :
    liftWord (k := k) D l ∈ Subgroup.normalizer (↑(torusSub (k := k) D) : Set (ChevQuotient D k)) := by
  induction l with
  | nil => exact (Subgroup.normalizer _).one_mem
  | cons i l ih =>
    exact (Subgroup.normalizer _).mul_mem (simpleWeyl_mem_normalizer_torusSub D M hconn i 1) ih

theorem torusWord_conjugatesRoots (j : J) (a : kˣ) : ConjugatesRoots D (h D j a) 1 := by
  obtain ⟨l, i, hi⟩ := exists_wordPerm_simple (b := b) j
  have hword := liftWord_conjugatesRoots D M hconn l
  have hsimple := simpleTorus_conjugatesRoots D M hconn i a
  have hconj := (hword.mul D hsimple).mul D (hword.inv D)
  rw [mul_one, mul_inv_cancel, liftWord_conj_h D M hconn, hi] at hconj
  exact hconj

theorem torusSub_conjugatesRoots {g : ChevQuotient D k} (hg : g ∈ torusSub D) : ConjugatesRoots D g 1 := by
  change g ∈ Subgroup.closure {g | ∃ j a, h D j a = g} at hg
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨j, a, rfl⟩ := hg
    exact torusWord_conjugatesRoots D M hconn j a
  | one => exact ConjugatesRoots.one D
  | mul g z _ _ hg hz => simpa only [mul_one] using hg.mul D hz
  | inv g _ hg => simpa only [inv_one] using hg.inv D

theorem torusWord_conj_x (i : J) (a : kˣ) (j : J) (t : k) :
    h D i a * x D j t * (h D i a)⁻¹ = x D j ((torusScale (P := P) i a j : k) * t) := by
  obtain ⟨c, hc⟩ := torusWord_conjugatesRoots D M hconn i a j
  have he := congrArg f (hc (1 : k))
  simp only [map_mul, map_inv, matrixProjection_h, matrixProjection_x, Equiv.Perm.one_apply,
    mul_one] at he
  rw [D.toChevalleyData.torusHom_conj_x] at he
  have e := D.toChevalleyData.x_injective j he
  rw [mul_comm _ (ChevalleyData.signUnit (k := k) (D.toChevalleyData.steinbergSign j) : k)] at e
  have hcs : torusScale (P := P) i a j = c := Units.ext (mul_left_cancel₀ (Units.ne_zero _) e)
  simpa only [hcs, Equiv.Perm.one_apply] using hc t

theorem torusWord_conj_w (i : J) (a : kˣ) (j : J) (t : kˣ) :
    h D i a * w D j t * (h D i a)⁻¹ = w D j (torusScale (P := P) i a j * t) := by
  apply conj_w_of_conj_x
  · exact torusWord_conj_x D M hconn i a j
  · intro s
    rw [torusWord_conj_x D M hconn, torusScale_opp]

theorem torusWord_commute (i j : J) (a t : kˣ) : Commute (h D i a) (h D j t) := by
  have he := conj_h_of_conj_w D t (torusWord_conj_w D M hconn i a j)
  change h D i a * h D j t = h D j t * h D i a
  exact (mul_inv_eq_iff_eq_mul.mp he)

private theorem torusSub_le_centralizer :
    torusSub (k := k) D ≤ Subgroup.centralizer (↑(torusSub (k := k) D) : Set (ChevQuotient D k)) := by
  unfold torusSub
  rw [Subgroup.centralizer_closure]
  refine (Subgroup.closure_le _).mpr ?_
  rintro _ ⟨i, a, rfl⟩
  apply Subgroup.mem_centralizer_iff.mpr
  rintro _ ⟨j, t, rfl⟩
  exact (torusWord_commute D M hconn j i t a).eq

private theorem h_reflect (i : b.support) (j : J) (a : kˣ) :
    h D (P.reflectionPerm i j) a = h D j a * h D i (torusScale (P := P) j a⁻¹ i) := by
  have he := torusWord_conj_w D M hconn j a⁻¹ i (1 : kˣ)
  have hinv : h D j a⁻¹ = (h D j a)⁻¹ := map_inv (hHom D j) a
  rw [hinv, inv_inv, mul_one] at he
  rw [← simpleWeyl_conj_h D M hconn i (1 : kˣ) j a]
  calc
    _ = h D j a * ((h D j a)⁻¹ * ω i * h D j a) * (ω i)⁻¹ := by group
    _ = _ := by
      rw [he, w_eq_h_mul D i (torusScale (P := P) j a⁻¹ i)]
      group

/-- The torus words attached to the simple roots generate the full torus subgroup. -/
theorem torusSub_le_of_simple {S : Subgroup (ChevQuotient D k)} (hS : ∀ i : b.support, ∀ a, h D i a ∈ S) :
    torusSub D ≤ S := by
  apply torusSub_le D
  intro j a
  obtain ⟨l, i, rfl⟩ := exists_wordPerm_simple (b := b) j
  induction l with
  | nil => exact hS i a
  | cons r l ih =>
    change h D (P.reflectionPerm r (wordPerm l i)) a ∈ S
    rw [h_reflect D M hconn]
    exact S.mul_mem ih (hS r _)

/-- A torus word in the kernel is trivial when simple coroots span the cocharacter lattice. -/
theorem eq_one_of_mem_torusSub (hspan : P.corootSpan ℤ = ⊤)
    {g : ChevQuotient D k} (hg : g ∈ torusSub D) (hfg : f g = 1) : g = 1 := by
  classical
  let H : Subgroup (ChevQuotient D k) := torusSub D
  let _ : CommGroup H :=
    { (inferInstance : Group H) with
      mul_comm := fun a c => Subtype.ext
        ((Subgroup.mem_centralizer_iff.mp (torusSub_le_centralizer D M hconn c.property)) _ a.property) }
  let hSimple : b.support → kˣ →* H := fun i =>
    (hHom D i).codRestrict H (h_mem_torusSub D i)
  let F : (b.support → kˣ) →* H :=
    { toFun := fun a => ∏ i, hSimple i (a i)
      map_one' := by simp
      map_mul' := by intro a c; simp only [Pi.mul_apply, map_mul, Finset.prod_mul_distrib] }
  have hle : H ≤ (H.subtype.comp F).range := by
    refine torusSub_le_of_simple D M hconn ?_
    intro i a
    refine ⟨Function.update (1 : b.support → kˣ) i a, ?_⟩
    change ((∏ j, hSimple j (Function.update (1 : b.support → kˣ) i a j)) : H).val = h D i a
    rw [Finset.prod_eq_single i]
    · simp [hSimple, hHom]
    · intro j _ hj
      simp [Function.update_of_ne hj]
    · exact fun hi => (hi (Finset.mem_univ _)).elim
  obtain ⟨a, ha⟩ := hle hg
  have hchars : (∏ i : b.support, ChevalleyData.corootChar (P := P) i (a i)) = 1 := by
    apply D.toChevalleyData.torusHom_injective
    have he := congrArg f ha
    change ((matrixProjection D M).comp H.subtype) (∏ i, hSimple i (a i)) = f g at he
    rw [← Finset.prod_map_toList] at he
    rw [← Finset.prod_map_toList, map_list_prod, map_one, ← hfg, ← he, map_list_prod]
    simp only [List.map_map, Function.comp_def]
    apply congrArg List.prod
    exact List.map_congr_left fun i _ => (matrixProjection_h D M i (a i)).symm
  let B := Langlands.RootDatumSimpleCorootEquiv.simpleCorootBasis b hspan
  have ha1 : a = 1 := by
    funext i
    obtain ⟨ξ, hξ⟩ := P.toPerfPair.surjective (B.coord i)
    have hx (j : b.support) : P.toLinearMap ξ (P.coroot j) = if j = i then 1 else 0 := by
      have hj : B j = P.coroot j := Langlands.RootDatumSimpleCorootEquiv.simpleCorootBasis_apply b hspan j
      rw [show P.toLinearMap ξ (P.coroot j) = B.coord i (P.coroot j) from
        LinearMap.congr_fun hξ _, ← hj]
      change B.repr (B j) i = _
      rw [B.repr_self, Finsupp.single_apply]
    have he := congrArg (ChevalleyData.evalChar ξ k) hchars
    rw [map_prod, map_one, Finset.prod_eq_single i] at he
    · simpa [ChevalleyData.evalChar, ChevalleyData.corootChar, hx] using he
    · intro j _ hj
      simp [ChevalleyData.evalChar, ChevalleyData.corootChar, hx, hj]
    · exact fun hi => (hi (Finset.mem_univ _)).elim
  rw [← ha, ha1, map_one]

end ConnectedBase

end Langlands.Covering.BrylinskiDeligne.HigherRankSteinberg
