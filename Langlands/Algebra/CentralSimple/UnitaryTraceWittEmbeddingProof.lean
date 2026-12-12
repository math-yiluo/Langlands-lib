import Langlands.Algebra.CentralSimple.UnitaryTraceWittEmbedding
import Langlands.Algebra.CentralSimple.LandherrArtinianNorm
import Langlands.Shimura.Unitary.HermitianCongruence
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-! # Embedding the trace form in the maximal-Witt model -/

noncomputable section

open Module Polynomial
open Langlands.GroupScheme.Quaternionic Langlands.Shimura Langlands.Shimura.FiniteUnitary

namespace Langlands.CentralSimple

private theorem exists_of_nilpotent_selfAdjoint {F A : Type*} [Field F] [CharZero F]
    [Ring A] [Algebra F A] (σ : AlgebraInvolution F A) (x : A)
    (hx : σ x = x) (hn : IsNilpotent x) :
    ∃ w : Aˣ, σ (w : A) = w ∧ (w : A) ^ 2 = 1 + x := by
  let S := Algebra.adjoin F {x}
  let y : S := ⟨x, Algebra.subset_adjoin (Set.mem_singleton x)⟩
  let : CommRing S := { (inferInstance : Ring S) with
    mul_comm := fun a b => Subtype.ext (setLike_mul_comm a.property b.property) }
  have hy : IsNilpotent y := by
    obtain ⟨m, hm⟩ := hn
    exact ⟨m, Subtype.ext hm⟩
  have h2 : IsUnit (2 : S) := by
    have h := (isUnit_iff_ne_zero.mpr (two_ne_zero : (2 : F) ≠ 0)).map (algebraMap F S)
    rwa [map_ofNat] at h
  obtain ⟨w, hw⟩ := Landherr.exists_sq_eq_one_add_of_isNilpotent h2 hy
  have hwA : w.val ^ 2 = 1 + x := congrArg Subtype.val hw
  have hwU : IsUnit w.val := (isUnit_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp
    (hwA ▸ hn.isUnit_one_add)
  have hfix (a : A) (ha : a ∈ S) : σ a = a := by
    refine Algebra.adjoin_induction (p := fun a _ => σ a = a) ?_ ?_ ?_ ?_ ha
    · intro a ha'
      rwa [Set.mem_singleton_iff.mp ha']
    · exact σ.apply_algebraMap
    · intro a b _ _ ha' hb'
      rw [σ.apply_add, ha', hb']
    · intro a b ha' hb' ha'' hb''
      rw [σ.apply_mul, ha'', hb'', setLike_mul_comm hb' ha']
  obtain ⟨u, hu⟩ := hwU
  exact ⟨u, hu.symm ▸ hfix w.val w.property, hu.symm ▸ hwA⟩

open UnitaryTraceForm in
/-- The regular representation with adjoint given by the standard maximal-Witt form. -/
theorem unitaryTraceWittEmbedding : UnitaryTraceWittEmbedding := by
  classical
  intro F E P _ _ _ _ _ _ _ _ _ _ c hc σ hc1 hσ
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  let n := finrank E P
  let A := Matrix (Fin n) (Fin n) E
  let c₀ := involutionOfAlgEquiv c hc
  let θ := matrixTranspose c₀ n
  let J := maxWittUnit (C := E) n
  let α := maxWittAdjoint c₀ n
  obtain ⟨a, ha, hgen⟩ := exists_fixed_generator c σ hσ hc1
  let G := Matrix.nonsingInvUnit (gram hgen) (det_gram_isUnit hgen)
  have hG : θ (G : A) = G := by
    ext i j
    change c (gram hgen j i) = gram hgen i j
    rw [gram_symm hgen j i]
    exact congrFun (congrFun (gram_map c σ hσ ha hgen) i) j
  have hJ : θ (J : A) = J := maxWittGram_selfAdjoint c₀ n
  have hJJ : (J : A) * (J : A) = 1 := maxWittGram_sq n
  let N := (J : A) * (G : A) - 1
  have hN : α N = N := by
    change α.linear ((J : A) * (G : A) - 1) = _
    rw [map_sub, α.apply_one]
    change (J : A) * θ ((J : A) * (G : A)) * (J : A) - 1 = N
    rw [θ.apply_mul, hG, hJ]
    rw [mul_assoc, mul_assoc (G : A), hJJ, mul_one]
  have hval (i j : Fin n) : ((J : A) * (G : A)) i j = gram hgen i.rev j := by
    change (maxWittGram E n * gram hgen) i j = _
    rw [Matrix.mul_apply]
    simp only [maxWittGram, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
  have hzero (i j : Fin n) (h : j ≤ i) : N i j = 0 := by
    change (((J : A) * (G : A)) - 1) i j = 0
    rw [Matrix.sub_apply, hval, Matrix.one_apply]
    have hij := Fin.le_def.mp h
    have hi := i.isLt
    have hrev : (i.rev : ℕ) = n - ((i : ℕ) + 1) := Fin.val_rev i
    rw [gram_apply_of_lt hgen _ _ (by change (i.rev : ℕ) + j < n; omega)]
    by_cases he : i = j
    · subst j
      rw [ite_eq_left (by change (i.rev : ℕ) + i = n - 1; omega), ite_eq_left rfl, sub_self]
    · have hne : (i : ℕ) ≠ j := fun h' => he (Fin.ext h')
      rw [ite_eq_right (by change (i.rev : ℕ) + j ≠ n - 1; omega), ite_eq_right he, sub_self]
  have hnil : IsNilpotent N := by
    have hchar : N.charpoly = X ^ n := by
      rw [Matrix.charpoly_of_isUpperTriangular N (fun _ _ h => hzero _ _ h.le)]
      simp [hzero]
    refine ⟨n, ?_⟩
    simpa only [hchar, _root_.map_pow, aeval_X] using N.aeval_self_charpoly
  obtain ⟨W, hW, hWsq⟩ := exists_of_nilpotent_selfAdjoint α N hN hnil
  have hJGW : θ (W : A) * (J : A) * (W : A) = G := by
    have hw := congrArg (fun U : A => (J : A) * U) hW
    have hw' : θ (W : A) * (J : A) = (J : A) * (W : A) := by
      change (J : A) * ((J : A) * θ (W : A) * (J : A)) = (J : A) * (W : A) at hw
      simpa only [← mul_assoc, hJJ, one_mul] using hw
    rw [hw', mul_assoc, ← pow_two, hWsq]
    have hJN : 1 + N = (J : A) * (G : A) := by dsimp [N]; abel
    rw [hJN, ← mul_assoc, hJJ, one_mul]
  let e := matrixBasisChange (R := E) W
  let ρ := e.symm.toAlgHom.comp (regular hgen)
  refine ⟨ρ, e.symm.injective.comp (regular_injective hgen), fun x => ?_⟩
  have hσx : regular hgen (σ x) = θ.adjoint G hG (regular hgen x) := by
    rw [AlgebraInvolution.adjoint_apply]
    have htr : θ (regular hgen x) =
        (regular hgen (σ x)).transpose := by
      rw [regular_sigma c σ hσ ha hgen x]
      rfl
    rw [htr]
    have hmul := transpose_regular_mul_gram hgen (σ x)
    change (regular hgen (σ x)).transpose * (G : A) = (G : A) * regular hgen (σ x) at hmul
    rw [mul_assoc, hmul, ← mul_assoc, Units.inv_mul, one_mul]
  have h := matrixBasisChange_adjoint θ J G W hJ hG hJGW (ρ x)
  change e (α (ρ x)) = θ.adjoint G hG (e (ρ x)) at h
  apply e.injective
  change e (e.symm (regular hgen (σ x))) = e (α (ρ x))
  rw [e.apply_symm_apply, h]
  exact hσx.trans (congrArg (θ.adjoint G hG) (e.apply_symm_apply (regular hgen x))).symm

end Langlands.CentralSimple
