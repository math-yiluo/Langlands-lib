import Langlands.Covering.KazhdanPatterson.CorootDefectConjugation
import Langlands.Covering.KazhdanPatterson.SteinbergPushout
import Mathlib.GroupTheory.NoncommPiCoprod

/-! # The diagonal subgroup of a cover with trivial coroot defects -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Matrix (SpecialLinearGroup)
open Matrix.SpecialLinearGroup (toGL)
open GeneralLinear (monomialRepresentative)
open NormalizedTwoCocycle.Extension (inl projection projection_surjective)
open scoped commutatorElement BigOperators

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] {A : Type u} [CommGroup A] {r n : ℕ}
  (σ : CentralTwoCocycle (SpecialLinearGroup (Fin (r + 1)) F) A)
  (hn : (n : F) ≠ 0) (hA : ∀ a : A, a ^ n = 1)

local notation "p" => projection σ
local notation "hp" => projection_surjective σ
local notation "hc" => CentralTwoCocycle.ker_projection_le_center σ
local notation "hk" => CentralTwoCocycle.ker_projection_pow σ n hA
local notation "M" => powerMonomialLiftData n hp hn
local notation "coroot" => rootCorootPowerLift n hp

include hA hn in
private theorem reverseCoroot_eq_inv (hr : 2 ≤ r) {i j : Fin (r + 1)} (hij : i ≠ j) (x : Fˣ) :
    coroot (Ne.symm hij) x = (coroot hij x)⁻¹ := by
  obtain ⟨k, hki, hkj⟩ : ∃ k : Fin (r + 1), k ≠ i ∧ k ≠ j := by
    by_contra! h
    have hb (a : Fin (r + 1)) : a = i ∨ a = j := by
      by_cases ha : a = i
      · exact Or.inl ha
      · exact Or.inr (h a ha)
    have h0 : 0 = i.val ∨ 0 = j.val := (hb ⟨0, by omega⟩).imp (congrArg Fin.val) (congrArg Fin.val)
    have h1 : 1 = i.val ∨ 1 = j.val := (hb ⟨1, by omega⟩).imp (congrArg Fin.val) (congrArg Fin.val)
    have h2 : 2 = i.val ∨ 2 = j.val := (hb ⟨2, by omega⟩).imp (congrArg Fin.val) (congrArg Fin.val)
    omega
  have h₁ := rootCorootPowerLift_concat n hp hn hc hk hki hij hkj x
  have h₂ := rootCorootPowerLift_concat n hp hn hc hk hkj hij.symm hki x
  apply eq_inv_of_mul_eq_one_left
  apply mul_right_cancel (b := coroot hki x)
  rw [mul_assoc, ← h₁, ← h₂, one_mul]

variable (hdefect : ∀ {i j : Fin (r + 1)} (hij : i ≠ j) (x y : Fˣ),
  (rootCorootPowerDefect n (projection_surjective σ) hn
    (CentralTwoCocycle.ker_projection_le_center σ) (CentralTwoCocycle.ker_projection_pow σ n hA)
    hij x y).val = 1)

include hdefect in
/-- The canonical lift of a coroot is multiplicative when its defect is trivial. -/
def corootHomOfTrivialDefects {i j : Fin (r + 1)} (hij : i ≠ j) : Fˣ →* σ.Extension where
  toFun := coroot hij
  map_one' := mul_inv_cancel _
  map_mul' x y := (mul_inv_eq_one.mp (hdefect hij x y)).symm

include hdefect in
set_option maxHeartbeats 1000000 in
private theorem simpleCoroot_commute_of_trivialDefects :
    Pairwise fun i j : Fin r => ∀ x y : Fˣ,
      Commute ((M).simpleCoroot i x) ((M).simpleCoroot j y) := by
  intro i j hij x y
  have hd (i : Fin r) (s t : Fˣ) :
      σ.kernelCoefficient ((M).simpleCorootDefect i s t) = (1 : Fˣ →* Fˣ →* A) s t := by
    have h : (M).simpleCorootDefect i s t = 1 := by
      apply Subtype.ext
      exact hdefect (Fin.castSucc_lt_succ (i := i)).ne s t
    rw [h, map_one]
    rfl
  have laws := powerCorootSymbolRelations n hp hn hc hk σ.kernelCoefficient 1 hd
    (fun _ _ => by simp)
  have forward (i j : Fin r) (hij : i < j) (s t : Fˣ) :
      Commute ((M).simpleCoroot i s) ((M).simpleCoroot j t) := by
    let k := (M).simpleCorootCommutator i j s t
    have h : σ.kernelCoefficient k = 1 := by
      change σ.kernelCoefficient ((M).simpleCorootCommutator i j s t) = 1
      rw [laws.crossing i j hij]
      split_ifs <;> simp
    apply commutatorElement_eq_one_iff_commute.mp
    change k.val = 1
    rw [← σ.inl_kernelCoefficient k, h, map_one]
  rcases lt_or_gt_of_ne hij with h | h
  · exact forward i j h x y
  · exact (forward j i h y x).symm

include hdefect in
private def splitCorootProduct : (Fin r → Fˣ) →* σ.Extension :=
  MonoidHom.noncommPiCoprod
    (fun i => corootHomOfTrivialDefects σ hn hA hdefect (Fin.castSucc_lt_succ (i := i)).ne)
    (simpleCoroot_commute_of_trivialDefects σ hn hA hdefect)

private theorem splitCorootProduct_mulSingle (i : Fin r) (x : Fˣ) :
    splitCorootProduct σ hn hA hdefect (Pi.mulSingle i x) = (M).simpleCoroot i x :=
  MonoidHom.noncommPiCoprod_mulSingle (N := fun _ : Fin r => Fˣ) _ i x

include hdefect in
/-- The product of simple coroot lifts gives a homomorphic section of the diagonal subgroup. -/
def splitTorusOfTrivialDefects : slDiagonalTorus r F →* σ.Extension :=
  (splitCorootProduct σ hn hA hdefect).comp (slDiagonalCorootEquiv r F).symm.toMonoidHom

@[simp]
theorem splitTorusOfTrivialDefects_simpleCoroot (i : Fin r) (x : Fˣ) :
    splitTorusOfTrivialDefects σ hn hA hdefect (slDiagonalCorootEquiv r F (Pi.mulSingle i x)) =
      (M).simpleCoroot i x := by
  change splitCorootProduct σ hn hA hdefect ((slDiagonalCorootEquiv r F).symm
    (slDiagonalCorootEquiv r F (Pi.mulSingle i x))) = _
  rw [MulEquiv.symm_apply_apply]
  exact splitCorootProduct_mulSingle σ hn hA hdefect i x

@[simp]
theorem projection_splitTorusOfTrivialDefects (t : slDiagonalTorus r F) :
    p (splitTorusOfTrivialDefects σ hn hA hdefect t) = t.val := by
  let f := (p).comp (splitCorootProduct σ hn hA hdefect)
  let g := (slDiagonalTorus r F).subtype.comp (slDiagonalCorootEquiv r F).toMonoidHom
  have h : f = g := by
    apply MonoidHom.pi_ext
    intro i x
    change p (splitCorootProduct σ hn hA hdefect (Pi.mulSingle i x)) =
      (slDiagonalCorootEquiv r F (Pi.mulSingle i x)).val
    exact (congrArg (projection σ) (splitCorootProduct_mulSingle σ hn hA hdefect i x)).trans
      ((M).simpleCoroot_projects i x)
  exact (DFunLike.congr_fun h ((slDiagonalCorootEquiv r F).symm t)).trans
    (congrArg Subtype.val (MulEquiv.apply_symm_apply (slDiagonalCorootEquiv r F) t))

local notation "T" => splitTorusOfTrivialDefects σ hn hA hdefect

include hdefect in
private theorem ascendingCoroot_mem_splitTorus (i j : Fin (r + 1)) (hij : i < j) (x : Fˣ) :
    coroot hij.ne x ∈ (T).range := by
  have hstep (i : Fin r) : (M).simpleCoroot i x ∈ (T).range :=
    ⟨slDiagonalCorootEquiv r F (Pi.mulSingle i x),
      splitTorusOfTrivialDefects_simpleCoroot σ hn hA hdefect i x⟩
  have main (d : ℕ) : ∀ (i j : Fin (r + 1)), j.val - i.val ≤ d → ∀ (hij : i < j),
      coroot hij.ne x ∈ (T).range := by
    induction d with
    | zero =>
      intro i j h hij
      have h' : i.val < j.val := hij
      omega
    | succ d ih =>
      intro i j h hij
      have hv : i.val < j.val := hij
      obtain ⟨a, rfl⟩ : ∃ a : Fin r, a.castSucc = i := ⟨⟨i.val, by omega⟩, rfl⟩
      have hb : a.castSucc < a.succ := Fin.castSucc_lt_succ
      have hbase : coroot hb.ne x ∈ (T).range := hstep a
      by_cases haj : a.succ = j
      · subst haj
        exact hbase
      · have hv' : (a.succ : ℕ) ≠ j.val := fun e => haj (Fin.ext e)
        rw [Fin.val_succ] at hv'
        rw [Fin.val_castSucc] at hv h
        have hle : a.succ < j := by
          rw [Fin.lt_def, Fin.val_succ]
          omega
        have hs : j.val - (a.succ : ℕ) ≤ d := by
          rw [Fin.val_succ]
          omega
        rw [rootCorootPowerLift_concat n hp hn hc hk hb.ne hle.ne hij.ne x]
        exact (T).range.mul_mem (ih a.succ j hs hle) hbase
  exact main (j.val - i.val) i j le_rfl hij

include hdefect in
/-- Every coroot lift belongs to the split torus in rank at least two. -/
theorem rootCorootPowerLift_mem_splitTorus (hr : 2 ≤ r) {i j : Fin (r + 1)} (hij : i ≠ j)
    (x : Fˣ) : coroot hij x ∈ (T).range := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact ascendingCoroot_mem_splitTorus σ hn hA hdefect i j h x
  · rw [reverseCoroot_eq_inv σ hn hA hr hij.symm x]
    exact (T).range.inv_mem (ascendingCoroot_mem_splitTorus σ hn hA hdefect j i h x)

include hdefect in
/-- Conjugation by a lift of a monomial preserves the split diagonal subgroup. -/
theorem monomial_conj_mem_splitTorus (hr : 2 ≤ r) (g : σ.Extension)
    (w : Equiv.Perm (Fin (r + 1))) (d : Fin (r + 1) → Fˣ)
    (hg : toGL (p g) = monomialRepresentative w d) (t : slDiagonalTorus r F) :
    g * T t * g⁻¹ ∈ (T).range := by
  let f := (MulAut.conj g).toMonoidHom.comp (splitCorootProduct σ hn hA hdefect)
  let S := (T).range.comap f
  suffices hh : (slDiagonalCorootEquiv r F).symm t ∈ S from hh
  let z := (slDiagonalCorootEquiv r F).symm t
  change z ∈ S
  rw [← Finset.univ_prod_mulSingle z]
  apply S.prod_mem
  intro i _
  change g * splitCorootProduct σ hn hA hdefect (Pi.mulSingle i (z i)) * g⁻¹ ∈ (T).range
  have hslot : splitCorootProduct σ hn hA hdefect (Pi.mulSingle i (z i)) =
      coroot (Fin.castSucc_lt_succ (i := i)).ne (z i) :=
    splitCorootProduct_mulSingle σ hn hA hdefect i (z i)
  rw [hslot, monomial_conj_rootCorootPowerLift n hp hc hk g w d hg]
  exact (T).range.mul_mem (rootCorootPowerLift_mem_splitTorus σ hn hA hdefect hr _ _)
    ((T).range.inv_mem (rootCorootPowerLift_mem_splitTorus σ hn hA hdefect hr _ _))

end Langlands.KazhdanPatterson
