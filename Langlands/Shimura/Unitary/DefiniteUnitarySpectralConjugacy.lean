import Langlands.Shimura.Unitary.DefinitePositivity
import Langlands.Combinatorics.FiniteOccurrenceMatching
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.InnerProductSpace.JointEigenspace

/-! # Spectral conjugacy in a definite unitary group -/

noncomputable section

open Matrix Module
open scoped BigOperators ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Langlands.Shimura

variable {n : ℕ}

local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "V" => EuclideanSpace ℂ (Fin n)
local notation "K" => signatureUnitary n n

private theorem exists_definiteUnitary_eigenbasis (g : K) :
    ∃ (b : OrthonormalBasis (Fin n) ℂ V) (d : Fin n → ℂ),
      ∀ i, g.val.val *ᵥ (b i : Fin n → ℂ) = d i • (b i : Fin n → ℂ) := by
  classical
  let x := g.val.val
  have hx : x ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    exact (signatureAdjoint_self_apply n x) ▸
      ((signatureAdjoint n n).mem_unitary_iff g.val).mp g.property
  have hnormal : Commute x (star x) :=
    (Matrix.mem_unitaryGroup_iff.mp hx).trans (Matrix.mem_unitaryGroup_iff'.mp hx).symm
  let A := x + star x
  let B := Complex.I • (x - star x)
  have hA : A.IsHermitian := by
    change star (x + star x) = x + star x
    rw [star_add, star_star, add_comm]
  have hB : B.IsHermitian := by
    change star (Complex.I • (x - star x)) = Complex.I • (x - star x)
    rw [star_smul, Complex.star_def, Complex.conj_I, star_sub, star_star, neg_smul,
      ← smul_neg, neg_sub]
  have hab : Commute A B :=
    (((Commute.refl x).sub_right hnormal).add_left
      (hnormal.symm.sub_right (Commute.refl (star x)))).smul_right Complex.I
  let ρ := Matrix.toLpLinAlgEquiv (n := Fin n) (R := ℂ) 2
  have ha : (ρ A).IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hb : (ρ B).IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
  let S (i : ℂ × ℂ) := (ρ A).eigenspace i.2 ⊓ (ρ B).eigenspace i.1
  have h : DirectSum.IsInternal S := ha.directSum_isInternal_of_commute hb (hab.map ρ)
  let κ := {i : ℂ × ℂ // S i ≠ ⊥}
  letI : Fintype κ := h.submodule_iSupIndep.fintypeNeBotOfFiniteDimensional
  have h' : DirectSum.IsInternal fun i : κ => S i.1 := DirectSum.isInternal_ne_bot_iff.mpr h
  have o := (ha.orthogonalFamily_eigenspace_inf_eigenspace hb).comp
    (Subtype.val_injective : Function.Injective (Subtype.val : κ → ℂ × ℂ))
  let ι := Σ i : κ, Fin (finrank ℂ (S i.1))
  let v (i : κ) := stdOrthonormalBasis ℂ (S i.1)
  let b₀ : OrthonormalBasis ι ℂ V := h'.collectedOrthonormalBasis o v
  have hcard : Fintype.card ι = n :=
    (Module.finrank_eq_card_basis b₀.toBasis).symm.trans finrank_euclideanSpace_fin
  let e := Fintype.equivFinOfCardEq hcard
  let b := b₀.reindex e
  let j (i : Fin n) : ℂ × ℂ := (e.symm i).1.1
  have hxAB : x = (2 : ℂ)⁻¹ • (A - Complex.I • B) := by
    simp only [A, B, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add]
    rw [show x + star x + (x - star x) = x + x by abel, ← two_smul ℂ x, smul_smul]
    norm_num
  let d (i : Fin n) : ℂ := (2 : ℂ)⁻¹ * ((j i).2 - Complex.I * (j i).1)
  refine ⟨b, d, fun i => ?_⟩
  have hi : b i ∈ S (j i) := by
    simpa only [b, j, OrthonormalBasis.reindex_apply] using
      h'.collectedOrthonormalBasis_mem o v (e.symm i)
  have h₁ : ρ A (b i) = (j i).2 • b i := Module.End.mem_eigenspace_iff.mp hi.1
  have h₂ : ρ B (b i) = (j i).1 • b i := Module.End.mem_eigenspace_iff.mp hi.2
  have he : ρ x (b i) = d i • b i := by
    rw [hxAB]
    simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, h₁, h₂,
      smul_smul, ← sub_smul, d]
  exact congrArg WithLp.ofLp he

private def unitaryBasisFrame (b : OrthonormalBasis (Fin n) ℂ V) : K := by
  let o := EuclideanSpace.basisFun (Fin n) ℂ
  let U := o.toBasis.toMatrix b.toBasis
  have hu : U ∈ Matrix.unitaryGroup (Fin n) ℂ := o.toMatrix_orthonormalBasis_mem_unitary b
  let k := Unitary.toUnits ⟨U, hu⟩
  refine ⟨k, ((signatureAdjoint n n).mem_unitary_iff k).mpr ?_⟩
  change U * signatureAdjoint n n U = 1
  rw [signatureAdjoint_self_apply]
  exact Matrix.mem_unitaryGroup_iff.mp hu

private theorem eigenbasis_intertwines (g : K) (b : OrthonormalBasis (Fin n) ℂ V)
    (d : Fin n → ℂ) (h : ∀ i, g.val.val *ᵥ (b i : Fin n → ℂ) = d i • (b i : Fin n → ℂ)) :
    g.val.val * (unitaryBasisFrame b).val.val = (unitaryBasisFrame b).val.val * diagonal d := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.mul_apply]
  change (∑ k, g.val.val i k * (b j : Fin n → ℂ) k) = (b j : Fin n → ℂ) i * d j
  rw [mul_comm]
  exact congrFun (h j) i

private theorem charpoly_roots_eq_eigenbasis (g : K) (b : OrthonormalBasis (Fin n) ℂ V)
    (d : Fin n → ℂ) (h : ∀ i, g.val.val *ᵥ (b i : Fin n → ℂ) = d i • (b i : Fin n → ℂ)) :
    g.val.val.charpoly.roots = (List.ofFn d : Multiset ℂ) := by
  let k := (unitaryBasisFrame b).val
  have he := Matrix.charpoly_eq_of_mul_eq_mul (Matrix.isUnits_det_units k).ne_zero
    (eigenbasis_intertwines g b d h)
  rw [he, Matrix.charpoly_diagonal,
    ← Polynomial.roots_multiset_prod_X_sub_C (List.ofFn d : Multiset ℂ),
    Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn] <;> rfl

/-- Two definite unitary points with the same characteristic polynomial
are conjugate within the same unitary group. -/
theorem isConj_definiteUnitary_of_charpoly_eq (x y : K) (h : x.val.val.charpoly = y.val.val.charpoly) :
    IsConj x y := by
  obtain ⟨b, d, hb⟩ := exists_definiteUnitary_eigenbasis x
  obtain ⟨b', d', hb'⟩ := exists_definiteUnitary_eigenbasis y
  have hr := congrArg Polynomial.roots h
  rw [charpoly_roots_eq_eigenbasis x b d hb, charpoly_roots_eq_eigenbasis y b' d' hb'] at hr
  obtain ⟨e, he⟩ := Langlands.Combinatorics.exists_equiv_of_ofFn_multiset_eq d d' hr
  let c := b'.reindex e.symm
  have hc (i : Fin n) : y.val.val *ᵥ (c i : Fin n → ℂ) = d i • (c i : Fin n → ℂ) := by
    simpa only [c, OrthonormalBasis.reindex_apply, Equiv.symm_symm, he i] using hb' (e i)
  let k := unitaryBasisFrame b
  let l := unitaryBasisFrame c
  let z := l * k⁻¹
  have hz : z * k = l := inv_mul_cancel_right l k
  have hz' : z.val.val * k.val.val = l.val.val := congrArg (fun q : K => q.val.val) hz
  have hx : x.val.val * k.val.val = k.val.val * diagonal d := eigenbasis_intertwines x b d hb
  have hy : y.val.val * l.val.val = l.val.val * diagonal d := eigenbasis_intertwines y c d hc
  apply isConj_iff.mpr
  refine ⟨z, (mul_inv_eq_iff_eq_mul).mpr ?_⟩
  apply Subtype.ext
  apply Units.ext
  change z.val.val * x.val.val = y.val.val * z.val.val
  apply k.val.mul_left_inj.mp
  rw [mul_assoc, hx, ← mul_assoc, hz', ← hy, mul_assoc, hz']

end Langlands.Shimura
