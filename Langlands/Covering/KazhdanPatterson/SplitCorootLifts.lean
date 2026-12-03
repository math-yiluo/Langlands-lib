import Langlands.Covering.KazhdanPatterson.CorootDefectConjugation
import Mathlib.GroupTheory.NoncommPiCoprod
import Mathlib.SetTheory.Cardinal.Finite

/-! # Diagonal splittings when the type A coroot defects vanish -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Matrix (SpecialLinearGroup)
open Matrix.SpecialLinearGroup (toGL)
open GeneralLinear (monomialRepresentative)
open GeneralLinear.Iwasawa (diagonalUnits)

variable {r : ℕ} {F W : Type*} [Field F] [Group W]
  {q : W →* SpecialLinearGroup (Fin (r + 1)) F}
  (e : ℕ) (hq : Function.Surjective q) (he : (e : F) ≠ 0)
  (hc : q.ker ≤ Subgroup.center W) (hk : ∀ z ∈ q.ker, z ^ e = 1)

/-- The canonical coroot words multiply on each root when all their defects vanish. -/
abbrev HasTrivialCorootDefects : Prop :=
  ∀ (i j : Fin (r + 1)) (hij : i ≠ j) (a b : Fˣ),
    rootCorootPowerDefect e hq he hc hk hij a b = 1

variable (h : HasTrivialCorootDefects e hq he hc hk)

/-- The coroot word of a fixed root is then a group homomorphism in its parameter. -/
def splitCorootHom {i j : Fin (r + 1)} (hij : i ≠ j) : Fˣ →* W where
  toFun := rootCorootPowerLift e hq hij
  map_one' := mul_inv_cancel _
  map_mul' a b := by
    have hh := congrArg Subtype.val (h i j hij a b)
    change rootCorootPowerLift e hq hij a * rootCorootPowerLift e hq hij b *
      (rootCorootPowerLift e hq hij (a * b))⁻¹ = 1 at hh
    exact (mul_inv_eq_one.mp hh).symm

/-- Monomial conjugation permutes the lifted coroot homomorphisms. -/
theorem conj_splitCorootHom (g : W) (w : Equiv.Perm (Fin (r + 1))) (d : Fin (r + 1) → Fˣ)
    (hg : toGL (q g) = monomialRepresentative w d) {i j : Fin (r + 1)} (hij : i ≠ j) (a : Fˣ) :
    g * splitCorootHom e hq he hc hk h hij a * g⁻¹ =
      splitCorootHom e hq he hc hk h (w.injective.ne hij) a := by
  have hw := monomial_conj_rootCorootPowerLift e hq hc hk g w d hg hij a
  let f := splitCorootHom e hq he hc hk h (w.injective.ne hij)
  change g * splitCorootHom e hq he hc hk h hij a * g⁻¹ = f (d i / d j * a) * (f (d i / d j))⁻¹ at hw
  rw [hw, mul_comm (d i / d j) a, map_mul, mul_assoc, mul_inv_cancel, mul_one]

/-- The coroot homomorphisms commute because they project to diagonals and
trivial defects remove the change of parameter in monomial conjugation. -/
theorem commute_splitCorootHom {i j a b : Fin (r + 1)} (hij : i ≠ j) (hab : a ≠ b) (x y : Fˣ) :
    Commute (splitCorootHom e hq he hc hk h hij x) (splitCorootHom e hq he hc hk h hab y) := by
  let g := splitCorootHom e hq he hc hk h hij x
  let t (j' : Fin (r + 1)) : Fˣ := if j' = i then x else if j' = j then x⁻¹ else 1
  have hg : toGL (q g) = monomialRepresentative 1 t := by
    change toGL (q (rootCorootPowerLift e hq hij x)) = _
    rw [toGL_rootCorootPowerLift e hq he hc hk, monomialRepresentative, map_one, one_mul]
  have heq := conj_splitCorootHom e hq he hc hk h g 1 t hg hab y
  apply mul_right_cancel (b := g⁻¹)
  change g * splitCorootHom e hq he hc hk h hab y * g⁻¹ =
    splitCorootHom e hq he hc hk h hab y * g * g⁻¹
  rw [mul_assoc (splitCorootHom e hq he hc hk h hab y), mul_inv_cancel, mul_one]
  exact heq

private def simpleCorootFamily : (Fin r → Fˣ) →* W :=
  MonoidHom.noncommPiCoprod (fun i => splitCorootHom e hq he hc hk h
    (Fin.castSucc_lt_succ (i := i)).ne)
    (fun _ _ _ a b => commute_splitCorootHom e hq he hc hk h _ _ a b)

private theorem simpleCorootFamily_mulSingle (i : Fin r) (a : Fˣ) :
    simpleCorootFamily e hq he hc hk h (Pi.mulSingle i a) =
      rootCorootPowerLift e hq (Fin.castSucc_lt_succ (i := i)).ne a :=
  MonoidHom.noncommPiCoprod_mulSingle
    (fun j : Fin r => splitCorootHom e hq he hc hk h (Fin.castSucc_lt_succ (i := j)).ne) i a

/-- The commuting simple coroot homomorphisms give a splitting of the whole
special-linear diagonal. -/
def splitCorootDiagonal : slDiagonalTorus r F →* W :=
  (simpleCorootFamily e hq he hc hk h).comp (slDiagonalCorootEquiv r F).symm.toMonoidHom

@[simp]
theorem splitCorootDiagonal_mulSingle (i : Fin r) (a : Fˣ) :
    splitCorootDiagonal e hq he hc hk h (slDiagonalCorootEquiv r F (Pi.mulSingle i a)) =
      rootCorootPowerLift e hq (Fin.castSucc_lt_succ (i := i)).ne a := by
  simp only [splitCorootDiagonal, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply, simpleCorootFamily_mulSingle]

@[simp]
theorem splitCorootDiagonal_projects (t : slDiagonalTorus r F) :
    q (splitCorootDiagonal e hq he hc hk h t) = t.val := by
  have hcomp : q.comp (simpleCorootFamily e hq he hc hk h) =
      (slDiagonalTorus r F).subtype.comp (slDiagonalCorootEquiv r F).toMonoidHom := by
    apply MonoidHom.pi_ext
    intro i a
    change q (simpleCorootFamily e hq he hc hk h (Pi.mulSingle i a)) = _
    rw [simpleCorootFamily_mulSingle]
    exact (powerMonomialLiftData e hq he).simpleCoroot_projects i a
  change (q.comp (simpleCorootFamily e hq he hc hk h)) ((slDiagonalCorootEquiv r F).symm t) = _
  rw [hcomp, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
  rfl

private theorem rootCorootPowerLift_mem_diagonal_of_lt {i j : Fin (r + 1)} (hij : i < j) (a : Fˣ) :
    rootCorootPowerLift e hq hij.ne a ∈ (splitCorootDiagonal e hq he hc hk h).range := by
  have aux (n : ℕ) : ∀ (i j : Fin (r + 1)) (hij : i < j), j.val - i.val = n →
      rootCorootPowerLift e hq hij.ne a ∈ (splitCorootDiagonal e hq he hc hk h).range := by
    induction n with
    | zero => intro i j hij hn; omega
    | succ n ih =>
      intro i j hij hn
      let k : Fin r := ⟨i.val, by omega⟩
      have hks : k.succ.val = i.val + 1 := rfl
      have hklt : i < k.succ := by
        change i.val < k.succ.val
        omega
      have hk_mem : rootCorootPowerLift e hq hklt.ne a ∈ (splitCorootDiagonal e hq he hc hk h).range := by
        refine ⟨slDiagonalCorootEquiv r F (Pi.mulSingle k a), ?_⟩
        rw [splitCorootDiagonal_mulSingle]
      by_cases hj : k.succ = j
      · simpa only [← hj] using hk_mem
      · have hne : k.succ.val ≠ j.val := fun hval => hj (Fin.ext hval)
        have hkj : k.succ < j := by
          change k.succ.val < j.val
          omega
        rw [rootCorootPowerLift_concat e hq he hc hk hklt.ne hkj.ne hij.ne]
        exact Subgroup.mul_mem _ (ih _ _ hkj (by omega)) hk_mem
  exact aux _ i j hij rfl

/-- In rank at least two, the canonical coroot words of all roots lie in the
split diagonal. Concatenation identifies reversed pairs as inverses by
comparison with a third coordinate. -/
theorem rootCorootPowerLift_mem_splitCorootDiagonal (hr : 2 ≤ r)
    {i j : Fin (r + 1)} (hij : i ≠ j) (a : Fˣ) :
    rootCorootPowerLift e hq hij a ∈ (splitCorootDiagonal e hq he hc hk h).range := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact rootCorootPowerLift_mem_diagonal_of_lt e hq he hc hk h hlt a
  · have hcard : 3 ≤ ENat.card (Fin (r + 1)) := by
      rw [ENat.card_eq_coe_natCard, Nat.card_fin]
      exact_mod_cast Nat.succ_le_succ hr
    obtain ⟨k, hki, hkj⟩ := ENat.exists_ne_ne_of_three_le hcard i j
    have h₁ := rootCorootPowerLift_concat e hq he hc hk hij hkj.symm hki.symm a
    have h₂ := rootCorootPowerLift_concat e hq he hc hk hij.symm hki.symm hkj.symm a
    have hmul : rootCorootPowerLift e hq hij.symm a * rootCorootPowerLift e hq hij a = 1 := by
      apply mul_left_cancel (a := rootCorootPowerLift e hq hki.symm a)
      rw [← mul_assoc, ← h₂, ← h₁, mul_one]
    rw [eq_inv_of_mul_eq_one_right hmul]
    exact Subgroup.inv_mem _ (rootCorootPowerLift_mem_diagonal_of_lt e hq he hc hk h hgt a)

/-- In rank at least two the lifted diagonal is the subgroup generated by all
canonical coroot words. -/
theorem splitCorootDiagonal_range_eq_closure (hr : 2 ≤ r) :
    (splitCorootDiagonal e hq he hc hk h).range =
      Subgroup.closure {z : W | ∃ (i j : Fin (r + 1)) (hij : i ≠ j) (a : Fˣ),
        z = rootCorootPowerLift e hq hij a} := by
  let T := splitCorootDiagonal e hq he hc hk h
  let H := Subgroup.closure {z : W | ∃ (i j : Fin (r + 1)) (hij : i ≠ j) (a : Fˣ),
    z = rootCorootPowerLift e hq hij a}
  refine le_antisymm ?_ ((Subgroup.closure_le _).mpr ?_)
  · rintro _ ⟨t, rfl⟩
    let c := slDiagonalCorootEquiv r F
    let x := c.symm t
    have hprod : ∏ i : Fin r, Pi.mulSingle i (x i) ∈ H.comap (T.comp c.toMonoidHom) := by
      apply Subgroup.prod_mem
      intro i hi
      change T (c (Pi.mulSingle i (x i))) ∈ H
      rw [splitCorootDiagonal_mulSingle]
      exact Subgroup.subset_closure ⟨i.castSucc, i.succ, _, x i, rfl⟩
    rw [Finset.univ_prod_mulSingle] at hprod
    change T (c (c.symm t)) ∈ H at hprod
    simpa only [MulEquiv.apply_symm_apply] using hprod
  · rintro _ ⟨i, j, hij, a, rfl⟩
    exact rootCorootPowerLift_mem_splitCorootDiagonal e hq he hc hk h hr hij a

end Langlands.KazhdanPatterson
