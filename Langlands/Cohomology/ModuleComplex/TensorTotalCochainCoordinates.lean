import Langlands.Cohomology.ModuleComplex.TotalCochainCoordinates
import Mathlib.Algebra.Homology.Bifunctor
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! # Coordinates for the tensor product of two total cochain complexes -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 1024

namespace Langlands.Cohomology.ModuleComplex

local notation "up" => ComplexShape.up ℕ

variable {R : Type u} [CommRing R]

/-- Four degrees arranged as two pairs whose total is `n`. -/
abbrev DoubleTotalCochainIndex (n : ℕ) :=
  Σ i : TotalCochainIndex n, TotalCochainIndex i.1.1 × TotalCochainIndex i.1.2

private def regroupIndexFun {n : ℕ} (i : DoubleTotalCochainIndex n) : DoubleTotalCochainIndex n :=
  let a := i.2.1.1.1
  let b := i.2.1.1.2
  let c := i.2.2.1.1
  let d := i.2.2.1.2
  ⟨⟨(a + c, b + d), by
      have hi : i.1.1.1 + i.1.1.2 = n := i.1.2
      have h₁ : a + b = i.1.1.1 := i.2.1.2
      have h₂ : c + d = i.1.1.2 := i.2.2.2
      change a + c + (b + d) = n
      omega⟩, ⟨(a, c), rfl⟩, ⟨(b, d), rfl⟩⟩

private lemma regroupIndexFun_involutive (n : ℕ) :
    Function.Involutive (regroupIndexFun (n := n)) := by
  rintro ⟨⟨⟨e, f⟩, h⟩, ⟨⟨p, r⟩, hp⟩, ⟨⟨q, s⟩, hq⟩⟩
  change p + r = e at hp
  change q + s = f at hq
  subst e
  subst f
  rfl

/-- Regroup `(p,r),(q,s)` as `(p,q),(r,s)`, or conversely. -/
def regroupDoubleTotalCochainIndex (n : ℕ) : DoubleTotalCochainIndex n ≃ DoubleTotalCochainIndex n where
  toFun := regroupIndexFun
  invFun := regroupIndexFun
  left_inv := regroupIndexFun_involutive n
  right_inv := regroupIndexFun_involutive n

/-- Only finitely many pairs of nonnegative degrees have a given sum. -/
theorem finiteTotalCochainIndex (n : ℕ) : Finite (TotalCochainIndex n) :=
  Finite.of_injective
    (fun i : TotalCochainIndex n => (⟨i.1.1, by have h : i.1.1 + i.1.2 = n := i.2; omega⟩ : Fin (n + 1)))
    (fun i j h => by
      have h₁ : i.1.1 = j.1.1 := congrArg Fin.val h
      have hi : i.1.1 + i.1.2 = n := i.2
      have hj : j.1.1 + j.1.2 = n := j.2
      exact Subtype.ext (Prod.ext h₁ (by omega)))

variable (K L : HomologicalComplex₂ (ModuleCat.{u} R) up up)

private abbrev tensorBi :=
  (((curriedTensor (ModuleCat.{u} R)).mapBifunctorHomologicalComplex up up).obj
    (K.total up)).obj (L.total up)

private abbrev unregroupedFamily (n : ℕ) (i : DoubleTotalCochainIndex n) :=
  (K.X i.2.1.1.1).X i.2.1.1.2 ⊗[R] (L.X i.2.2.1.1).X i.2.2.1.2

private abbrev regroupedFamily (n : ℕ) (i : DoubleTotalCochainIndex n) :=
  (K.X i.2.1.1.1).X i.2.2.1.1 ⊗[R] (L.X i.2.1.1.2).X i.2.2.1.2

private def tensorTermCoordinates (p q : ℕ) :
    ((K.total up).X p ⊗[R] (L.total up).X q) ≃ₗ[R]
      ∀ (a : TotalCochainIndex p) (b : TotalCochainIndex q),
        (K.X a.1.1).X a.1.2 ⊗[R] (L.X b.1.1).X b.1.2 := by
  let := finiteTotalCochainIndex p
  let := finiteTotalCochainIndex q
  let := Fintype.ofFinite (TotalCochainIndex p)
  let := Fintype.ofFinite (TotalCochainIndex q)
  let M (a : TotalCochainIndex p) := (K.X a.1.1).X a.1.2
  let N (b : TotalCochainIndex q) := (L.X b.1.1).X b.1.2
  exact (TensorProduct.congr (totalCochainCoordinates K p) (totalCochainCoordinates L q)).trans
    ((TensorProduct.piLeft (R := R) (N := ∀ b, N b) (fun a => (M a : Type u))).trans
      (LinearEquiv.piCongrRight fun a => TensorProduct.piRight R R (M a) (fun b => (N b : Type u))))

private lemma tensorTermCoordinates_tmul (p q : ℕ) (x : (K.total up).X p) (y : (L.total up).X q)
    (a : TotalCochainIndex p) (b : TotalCochainIndex q) :
    tensorTermCoordinates K L p q (x ⊗ₜ[R] y) a b =
      totalCochainCoordinates K p x a ⊗ₜ[R] totalCochainCoordinates L q y b := rfl

/-- Regard a dependent family over three bidegree indices as a family
over the single index of a double total cochain. -/
def doubleTotalCochainPiUncurry (n : ℕ) (M : DoubleTotalCochainIndex n → Type u)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] :
    (∀ (i : TotalCochainIndex n) (a : TotalCochainIndex i.1.1) (b : TotalCochainIndex i.1.2),
      M ⟨i, a, b⟩) ≃ₗ[R] ∀ i : DoubleTotalCochainIndex n, M i where
  toFun z i := z i.1 i.2.1 i.2.2
  invFun z i a b := z ⟨i, a, b⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def unregroupedCoordinates (n : ℕ) :
    ((tensorBi K L).total up).X n ≃ₗ[R] ∀ i : DoubleTotalCochainIndex n, unregroupedFamily K L n i :=
  (totalCochainCoordinates (tensorBi K L) n).trans
    ((LinearEquiv.piCongrRight fun i : TotalCochainIndex n =>
      tensorTermCoordinates K L i.1.1 i.1.2).trans
      (doubleTotalCochainPiUncurry n (unregroupedFamily K L n)))

private abbrev crossSign (n : ℕ) (i : DoubleTotalCochainIndex n) :=
  (-1 : Rˣ) ^ (i.2.2.1.1 * i.2.1.1.2)

private def signedRegroup (n : ℕ) :
    (∀ i : DoubleTotalCochainIndex n, unregroupedFamily K L n i) ≃ₗ[R]
      ∀ i : DoubleTotalCochainIndex n, regroupedFamily K L n i :=
  (LinearEquiv.piCongrLeft' R (unregroupedFamily K L n) (regroupDoubleTotalCochainIndex n)).trans
    (LinearEquiv.piCongrRight fun i => LinearEquiv.smulOfUnit (crossSign (R := R) n i))

/-- In each degree the tensor of two totals is a sum over the two first
degrees and the two second degrees. The coordinate comparison uses the
sign from interchanging the second degree of the left factor and the
first degree of the right factor. -/
def tensorTotalCochainCoordinates (n : ℕ) :
    (mapBifunctor (K.total up) (L.total up) (curriedTensor (ModuleCat.{u} R)) up).X n ≃ₗ[R]
      ∀ i : DoubleTotalCochainIndex n, regroupedFamily K L n i :=
  (unregroupedCoordinates K L n).trans (signedRegroup K L n)

private lemma unregroupedCoordinates_ι_tmul (n : ℕ) (i : DoubleTotalCochainIndex n)
    (x : (K.X i.2.1.1.1).X i.2.1.1.2) (y : (L.X i.2.2.1.1).X i.2.2.1.2) :
    unregroupedCoordinates K L n ((tensorBi K L).ιTotal up i.1.1.1 i.1.1.2 n i.1.2
      (K.ιTotal up i.2.1.1.1 i.2.1.1.2 i.1.1.1 i.2.1.2 x ⊗ₜ[R]
        L.ιTotal up i.2.2.1.1 i.2.2.1.2 i.1.1.2 i.2.2.2 y)) =
      Pi.single (M := unregroupedFamily K L n) i (x ⊗ₜ[R] y) := by
  classical
  obtain ⟨i, a, b⟩ := i
  funext j
  obtain ⟨j, c, d⟩ := j
  change tensorTermCoordinates K L j.1.1 j.1.2 (totalCochainCoordinates (tensorBi K L) n
    ((tensorBi K L).ιTotal up i.1.1 i.1.2 n i.2
      (K.ιTotal up a.1.1 a.1.2 i.1.1 a.2 x ⊗ₜ[R] L.ιTotal up b.1.1 b.1.2 i.1.2 b.2 y)) j) c d = _
  rw [totalCochainCoordinates_ι]
  by_cases hij : j = i
  · subst j
    rw [Pi.single_eq_same, tensorTermCoordinates_tmul, totalCochainCoordinates_ι, totalCochainCoordinates_ι]
    by_cases hca : c = a
    · subst c
      by_cases hdb : d = b
      · subst d
        simp only [Pi.single_eq_same]
      · have hjd : (⟨i, a, d⟩ : DoubleTotalCochainIndex n) ≠ ⟨i, a, b⟩ := by
          intro h
          have he : (a, d) = (a, b) := eq_of_heq (Sigma.mk.inj h).2
          exact hdb (congrArg Prod.snd he)
        rw [Pi.single_eq_same, Pi.single_eq_of_ne hdb, TensorProduct.tmul_zero, Pi.single_eq_of_ne hjd]
    · have hjc : (⟨i, c, d⟩ : DoubleTotalCochainIndex n) ≠ ⟨i, a, b⟩ := by
        intro h
        have he : (c, d) = (a, b) := eq_of_heq (Sigma.mk.inj h).2
        exact hca (congrArg Prod.fst he)
      rw [Pi.single_eq_of_ne hca, TensorProduct.zero_tmul, Pi.single_eq_of_ne hjc]
  · rw [Pi.single_eq_of_ne hij, map_zero, Pi.zero_apply, Pi.zero_apply,
      Pi.single_eq_of_ne (fun h => hij (congrArg Sigma.fst h))]

private lemma signedRegroup_single (n : ℕ) (i : DoubleTotalCochainIndex n)
    (z : unregroupedFamily K L n i) :
    signedRegroup K L n (Pi.single (M := unregroupedFamily K L n) i z) =
      Pi.single (M := regroupedFamily K L n) (regroupDoubleTotalCochainIndex n i)
        ((-1 : R) ^ (i.2.1.1.2 * i.2.2.1.1) • z) := by
  classical
  funext j
  let e := regroupDoubleTotalCochainIndex n
  change crossSign (R := R) n j • (Pi.single (M := unregroupedFamily K L n) i z) (e.symm j) = _
  by_cases hj : j = e i
  · subst j
    obtain ⟨⟨⟨p, q⟩, h⟩, ⟨⟨a, b⟩, hab⟩, ⟨⟨c, d⟩, hcd⟩⟩ := i
    change a + b = p at hab
    change c + d = q at hcd
    subst p
    subst q
    erw [Pi.single_eq_same, Pi.single_eq_same]
    simp only [Units.smul_def, crossSign, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    rfl
  · have hi : e.symm j ≠ i := fun h => hj ((e.apply_symm_apply j).symm.trans (congrArg e h))
    rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hj, smul_zero]

/-- The comparison sends a pure tensor in four included degrees to the
single regrouped coordinate, with its interchange sign. -/
lemma tensorTotalCochainCoordinates_ι_tmul (n : ℕ) (i : DoubleTotalCochainIndex n)
    (x : (K.X i.2.1.1.1).X i.2.1.1.2) (y : (L.X i.2.2.1.1).X i.2.2.1.2) :
    tensorTotalCochainCoordinates K L n (ιMapBifunctor (K.total up) (L.total up)
      (curriedTensor (ModuleCat.{u} R)) up i.1.1.1 i.1.1.2 n i.1.2
        (K.ιTotal up i.2.1.1.1 i.2.1.1.2 i.1.1.1 i.2.1.2 x ⊗ₜ[R]
          L.ιTotal up i.2.2.1.1 i.2.2.1.2 i.1.1.2 i.2.2.2 y)) =
      Pi.single (M := regroupedFamily K L n) (regroupDoubleTotalCochainIndex n i)
        ((-1 : R) ^ (i.2.1.1.2 * i.2.2.1.1) • (x ⊗ₜ[R] y)) := by
  change signedRegroup K L n (unregroupedCoordinates K L n _) = _
  erw [unregroupedCoordinates_ι_tmul K L n i x y, signedRegroup_single K L n i]

section IteratedTotal

variable (B : HomologicalComplex₂ (ModuleCat.{u} R) up up)
  (C : ℕ → HomologicalComplex₂ (ModuleCat.{u} R) up up)
  (e : ∀ k m, (B.X k).X m ≃ₗ[R] ((C m).total up).X k)
  (M : ∀ (_p _q m : ℕ), TotalCochainIndex m → Type u)
  [∀ p q m b, AddCommGroup (M p q m b)] [∀ p q m b, Module R (M p q m b)]
  (F : ∀ p q m, ((C m).X p).X q ≃ₗ[R] ∀ b, M p q m b)

/-- Include a term first in its row total and then in the iterated total. -/
def iteratedTotalCochainInclusion (n : ℕ)
    (i : TotalCochainIndex n) (j : TotalCochainIndex i.1.1) :
    ((C i.1.2).X j.1.1).X j.1.2 ⟶ (B.total up).X n :=
  (C i.1.2).ιTotal up j.1.1 j.1.2 i.1.1 j.2 ≫
    (e i.1.1 i.1.2).symm.toModuleIso.hom ≫ B.ιTotal up i.1.1 i.1.2 n i.2

/-- Take coordinates in each of the two totals, then in the summands of
each remaining term. -/
def iteratedTotalCochainCoordinates (n : ℕ) :
    (B.total up).X n ≃ₗ[R] ∀ i : DoubleTotalCochainIndex n, M i.2.1.1.1 i.2.1.1.2 i.1.1.2 i.2.2 :=
  (totalCochainCoordinates B n).trans
    ((LinearEquiv.piCongrRight fun i : TotalCochainIndex n =>
      (e i.1.1 i.1.2).trans ((totalCochainCoordinates (C i.1.2) i.1.1).trans
        (LinearEquiv.piCongrRight fun j : TotalCochainIndex i.1.1 => F j.1.1 j.1.2 i.1.2))).trans
      (doubleTotalCochainPiUncurry n (fun i => M i.2.1.1.1 i.2.1.1.2 i.1.1.2 i.2.2)))

/-- A summand included at each of the two totalizations is supported at
those two indices. A further single coordinate in the summand gives a
single coordinate in the combined index. -/
lemma iteratedTotalCochainCoordinates_ι_ι_single (n : ℕ) (i : DoubleTotalCochainIndex n)
    (z : ((C i.1.1.2).X i.2.1.1.1).X i.2.1.1.2)
    (v : M i.2.1.1.1 i.2.1.1.2 i.1.1.2 i.2.2)
    (hv : F i.2.1.1.1 i.2.1.1.2 i.1.1.2 z = Pi.single i.2.2 v) :
    iteratedTotalCochainCoordinates B C e M F n
      (iteratedTotalCochainInclusion B C e n i.1 i.2.1 z) =
      Pi.single (M := fun j => M j.2.1.1.1 j.2.1.1.2 j.1.1.2 j.2.2) i v := by
  classical
  obtain ⟨i, j, k⟩ := i
  funext w
  obtain ⟨i', j', k'⟩ := w
  let a := (C i.1.2).ιTotal up j.1.1 j.1.2 i.1.1 j.2 z
  change F j'.1.1 j'.1.2 i'.1.2
    (totalCochainCoordinates (C i'.1.2) i'.1.1
      (e i'.1.1 i'.1.2 (totalCochainCoordinates B n
        (B.ιTotal up i.1.1 i.1.2 n i.2 ((e i.1.1 i.1.2).symm a)) i')) j') k' = _
  rw [totalCochainCoordinates_ι]
  by_cases hi : i' = i
  · subst i'
    rw [Pi.single_eq_same, LinearEquiv.apply_symm_apply]
    dsimp only [a]
    rw [totalCochainCoordinates_ι]
    by_cases hj : j' = j
    · subst j'
      rw [Pi.single_eq_same, hv]
      by_cases hk : k' = k
      · subst k'
        simp only [Pi.single_eq_same]
      · have hh : (⟨i, j, k'⟩ : DoubleTotalCochainIndex n) ≠ ⟨i, j, k⟩ := by
          intro he
          have he' : (j, k') = (j, k) := eq_of_heq (Sigma.mk.inj he).2
          exact hk (congrArg Prod.snd he')
        rw [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hh]
    · have hh : (⟨i, j', k'⟩ : DoubleTotalCochainIndex n) ≠ ⟨i, j, k⟩ := by
        intro he
        have he' : (j', k') = (j, k) := eq_of_heq (Sigma.mk.inj he).2
        exact hj (congrArg Prod.fst he')
      rw [Pi.single_eq_of_ne hj, map_zero, Pi.zero_apply, Pi.single_eq_of_ne hh]
  · rw [Pi.single_eq_of_ne hi, map_zero, map_zero, Pi.zero_apply, map_zero, Pi.zero_apply,
      Pi.single_eq_of_ne (fun he => hi (congrArg Sigma.fst he))]

end IteratedTotal

section Comparison

variable (B : HomologicalComplex₂ (ModuleCat.{u} R) up up)
  (C : ℕ → HomologicalComplex₂ (ModuleCat.{u} R) up up)
  (e : ∀ k m, (B.X k).X m ≃ₗ[R] ((C m).total up).X k)

private abbrev formFamily (p q m : ℕ) (b : TotalCochainIndex m) :=
  (K.X p).X b.1.1 ⊗[R] (L.X q).X b.1.2

variable (F : ∀ p q m, ((C m).X p).X q ≃ₗ[R] ∀ b, formFamily K L p q m b)

/-- If the terms in each row split by form bidegree as tensors, the
iterated total terms identify with the terms of the tensor of the totals. -/
def tensorToIteratedTotalEquiv (n : ℕ) :
    ((tensorBi K L).total up).X n ≃ₗ[R] (B.total up).X n :=
  (tensorTotalCochainCoordinates K L n).trans
    (iteratedTotalCochainCoordinates B C e (formFamily K L) F n).symm

/-- The term comparison on an included pure tensor is the corresponding
included product, with the interchange sign. -/
lemma tensorToIteratedTotalEquiv_ι_tmul (p q a b n : ℕ) (h : p + a + (q + b) = n)
    (x : (K.X p).X a) (y : (L.X q).X b) (z : ((C (a + b)).X p).X q)
    (hz : F p q (a + b) z =
      Pi.single (M := formFamily K L p q (a + b)) ⟨(a, b), rfl⟩ (x ⊗ₜ[R] y)) :
    tensorToIteratedTotalEquiv K L B C e F n
      ((tensorBi K L).ιTotal up (p + a) (q + b) n h
        (K.ιTotal up p a (p + a) rfl x ⊗ₜ[R] L.ιTotal up q b (q + b) rfl y)) =
      (-1 : R) ^ (a * q) • iteratedTotalCochainInclusion B C e n
        ⟨(p + q, a + b), by change p + q + (a + b) = n; omega⟩ ⟨(p, q), rfl⟩ z := by
  let g := iteratedTotalCochainCoordinates B C e (formFamily K L) F n
  let i : DoubleTotalCochainIndex n := ⟨⟨(p + a, q + b), h⟩, ⟨(p, a), rfl⟩, ⟨(q, b), rfl⟩⟩
  let j : DoubleTotalCochainIndex n := regroupDoubleTotalCochainIndex n i
  let w := (tensorBi K L).ιTotal up (p + a) (q + b) n h
    (K.ιTotal up p a (p + a) rfl x ⊗ₜ[R] L.ιTotal up q b (q + b) rfl y)
  let v := iteratedTotalCochainInclusion B C e n j.1 j.2.1 z
  have hw : tensorTotalCochainCoordinates K L n w =
      Pi.single (M := regroupedFamily K L n) j ((-1 : R) ^ (a * q) • (x ⊗ₜ[R] y)) :=
    tensorTotalCochainCoordinates_ι_tmul K L n i x y
  have hv : g v = Pi.single (M := regroupedFamily K L n) j (x ⊗ₜ[R] y) :=
    iteratedTotalCochainCoordinates_ι_ι_single B C e (formFamily K L) F n j z (x ⊗ₜ[R] y) hz
  calc
    tensorToIteratedTotalEquiv K L B C e F n w = g.symm (tensorTotalCochainCoordinates K L n w) := rfl
    _ = g.symm ((-1 : R) ^ (a * q) • g v) := congrArg g.symm
      (hw.trans ((Pi.single_smul _ _ _).trans (congrArg (fun c => (-1 : R) ^ (a * q) • c) hv.symm)))
    _ = (-1 : R) ^ (a * q) • v := (g.symm.map_smul _ _).trans (congrArg _ (g.symm_apply_apply v))

end Comparison

end Langlands.Cohomology.ModuleComplex
