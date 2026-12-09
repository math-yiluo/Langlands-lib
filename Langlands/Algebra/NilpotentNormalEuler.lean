import Langlands.Algebra.LieDerivationJordanParts
import Langlands.Algebra.Sl2NormalWeights
import Langlands.LinearAlgebra.RaisingRangeTrace
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Transverse Euler weights at a nilpotent element

A semisimple Euler element preserves a complement to the adjoint orbit
tangent space. On that complement the Euler dilation has positive weights
and its trace is half the sum of the ambient and normal dimensions.
-/

noncomputable section

open LieAlgebra Module Polynomial
open Langlands.LinearAlgebra

set_option autoImplicit false

namespace Langlands.Algebra

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem squarefree_sl2NormalWeightPolynomial (n : ℕ) :
    Squarefree (sl2NormalWeightPolynomial ℝ n) := by
  have hfactor (i : ℕ) : (X + C (i : ℝ)) = X - C (-(i : ℝ)) := by
    rw [map_neg, sub_neg_eq_add]
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [hfactor, hfactor]
    apply IsCoprime.isRelPrime
    apply Polynomial.isCoprime_X_sub_C_of_isUnit_sub
    exact (sub_ne_zero.mpr (fun h => hij (Nat.cast_injective (neg_injective h)))).isUnit
  · intro i _
    rw [hfactor]
    exact (irreducible_X_sub_C _).squarefree

private theorem exists_basis_of_aeval_sl2NormalWeightPolynomial_eq_zero
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {T : End ℝ V} {n : ℕ} (hT : aeval T (sl2NormalWeightPolynomial ℝ n) = 0) :
    ∃ (b : Basis (Fin (finrank ℝ V)) ℝ V) (w : Fin (finrank ℝ V) → ℕ),
      ∀ i, w i < n ∧ T (b i) = (-(w i : ℝ)) • b i := by
  classical
  let factors (j : ℕ) : ℝ[X] := X + C (j : ℝ)
  let s := Finset.range n
  have hker (j : ℕ) :
      LinearMap.ker (aeval T (factors j)) = T.eigenspace (-(j : ℝ)) := by
    rw [Module.End.eigenspace_def]
    simp only [factors, map_add, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, neg_smul,
      sub_neg_eq_add]
  have hindep : s.SupIndep (fun j => LinearMap.ker (aeval T (factors j))) := by
    simp only [hker]
    exact (T.eigenspaces_iSupIndep.comp
      (show Function.Injective (fun j : ℕ => -(j : ℝ)) from
        neg_injective.comp Nat.cast_injective)).supIndep' s
  have htop : (⨆ j ∈ s, T.eigenspace (-(j : ℝ))) = ⊤ := by
    have h := LinearMap.ker_noncommProd_eq_of_supIndep_ker s
      (fun i _ j _ _ => (Commute.all (factors i) (factors j)).map (aeval T)) hindep
    simp only [hker] at h
    rw [← h, ← Finset.map_noncommProd s factors (fun _ _ _ _ _ => Commute.all _ _),
      Finset.noncommProd_eq_prod]
    change LinearMap.ker (aeval T (sl2NormalWeightPolynomial ℝ n)) = ⊤
    rw [hT, LinearMap.ker_zero]
  let S := {v : V | ∃ j : ℕ, j < n ∧ T v = (-(j : ℝ)) • v}
  have hspan : ⊤ ≤ Submodule.span ℝ S := by
    rw [← htop]
    apply iSup₂_le
    intro j hj v hv
    exact Submodule.subset_span
      ⟨j, Finset.mem_range.mp hj, Module.End.mem_eigenspace_iff.mp hv⟩
  let b := Basis.ofSpan hspan
  let := Fintype.ofFinite ((linearIndepOn_empty ℝ id).extend (Set.empty_subset S))
  let e := Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b).symm
  have hb (i : Fin (finrank ℝ V)) : ∃ j : ℕ, j < n ∧
      T ((b.reindex e) i) = (-(j : ℝ)) • (b.reindex e) i :=
    Basis.ofSpan_subset hspan ⟨e.symm i, by simp [b]⟩
  choose w hw using hb
  exact ⟨b.reindex e, w, hw⟩

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- A transverse complement and Cartan weight data for the Euler dilation
at an adjoint-nilpotent element. -/
structure NilpotentNormalEulerData (x : L) where
  cartan : L
  lie_cartan_eq : ⁅cartan, x⁆ = (2 : ℝ) • x
  cartan_isSemisimple : (LieAlgebra.ad ℝ L cartan).IsSemisimple
  normal : Submodule ℝ L
  isCompl_normal : IsCompl (LieAlgebra.ad ℝ L x).range normal
  cartan_mem : ∀ y ∈ normal, ⁅cartan, y⁆ ∈ normal
  basis : Basis (Fin (finrank ℝ normal)) ℝ normal
  indexWeight : Fin (finrank ℝ normal) → ℕ
  cartan_basis_eq : ∀ i,
    (LieAlgebra.ad ℝ L cartan).restrict cartan_mem (basis i) = (-(indexWeight i : ℝ)) • basis i
  cartan_trace : LinearMap.trace ℝ normal ((LieAlgebra.ad ℝ L cartan).restrict cartan_mem) =
    -(finrank ℝ (LieAlgebra.ad ℝ L x).range : ℝ)

private theorem killingForm_ad_skew (z u v : L) :
    killingForm ℝ L (LieAlgebra.ad ℝ L z u) v + killingForm ℝ L u (LieAlgebra.ad ℝ L z v) = 0 := by
  change LieModule.traceForm ℝ L L ⁅z, u⁆ v + LieModule.traceForm ℝ L L u ⁅z, v⁆ = 0
  rw [LieModule.traceForm_apply_lie_apply' ℝ L L, neg_add_cancel]

private theorem trace_restrict_normal [FiniteDimensional ℝ L] [IsKilling ℝ L] {x h : L}
    (hhx : ⁅h, x⁆ = (2 : ℝ) • x) {W : Submodule ℝ L}
    (hW : IsCompl (LieAlgebra.ad ℝ L x).range W) (hw : ∀ z ∈ W, ⁅h, z⁆ ∈ W) :
    LinearMap.trace ℝ W ((LieAlgebra.ad ℝ L h).restrict hw) =
      -(finrank ℝ (LieAlgebra.ad ℝ L x).range : ℝ) := by
  let A := LieAlgebra.ad ℝ L x
  let H := LieAlgebra.ad ℝ L h
  have hHA : H * A = A * H + (2 : ℝ) • A := by
    apply eq_add_of_sub_eq'
    rw [← Ring.lie_def, ← LieHom.map_lie, hhx, map_smul]
  have hr : ∀ y ∈ A.range, H y ∈ A.range :=
    fun _ hy => sl2Cartan_raise_range_le_comap hHA hy
  let β := killingForm ℝ L
  have hβ : β.Nondegenerate := IsKilling.killingForm_nondegenerate ℝ L
  have htr := two_mul_trace_eq_of_bilinFormWeight hβ (T := H) (c := 0)
    (fun u v => by simpa only [zero_mul] using killingForm_ad_skew h u v)
  have htro := two_mul_trace_restrict_raise_range hβ (killingForm_ad_skew x)
    (killingForm_ad_skew h) hHA hr
  let p := A.range.prodEquivOfIsCompl W hW
  have hsplit : p.symm.conj H = LinearMap.prodMap (H.restrict hr) (H.restrict hw) := by
    apply LinearMap.ext
    intro z
    apply p.injective
    change p (p.symm (H (p z))) = p _
    rw [LinearEquiv.apply_symm_apply]
    change H ((z.1 : L) + (z.2 : L)) = H (z.1 : L) + H (z.2 : L)
    exact map_add H _ _
  have hadd := LinearMap.trace_conj' H p.symm
  rw [hsplit, LinearMap.trace_prodMap'] at hadd
  linear_combination hadd - htro / 2 + htr / 2

/-- The Cartan element can be chosen semisimple with a transverse eigenbasis
of nonpositive integral Cartan weights. -/
theorem nilpotentNormalEulerData_nonempty [FiniteDimensional ℝ L] [IsKilling ℝ L] (x : L)
    (hnil : IsNilpotent (LieAlgebra.ad ℝ L x)) : Nonempty (NilpotentNormalEulerData x) := by
  classical
  by_cases hx : x = 0
  · subst x
    have hW : IsCompl (LieAlgebra.ad ℝ L (0 : L)).range (⊤ : Submodule ℝ L) := by
      simpa only [map_zero, LinearMap.range_zero] using
        (isCompl_bot_top : IsCompl (⊥ : Submodule ℝ L) ⊤)
    have hw : ∀ z ∈ (⊤ : Submodule ℝ L), ⁅(0 : L), z⁆ ∈ (⊤ : Submodule ℝ L) :=
      fun _ _ => Submodule.mem_top
    have hhx : ⁅(0 : L), (0 : L)⁆ = (2 : ℝ) • (0 : L) := by simp
    exact ⟨⟨0, hhx, by simp [Module.End.isSemisimple_zero],
      ⊤, hW, hw, Module.finBasis ℝ _, fun _ => 0,
      fun i => by apply Subtype.ext; simp, trace_restrict_normal hhx hW hw⟩⟩
  obtain ⟨h, f, hsl⟩ := jacobsonMorozov x hx hnil
  let A := LieAlgebra.ad ℝ L x
  let B := LieAlgebra.ad ℝ L f
  let H := LieAlgebra.ad ℝ L h
  have hhx : ⁅h, x⁆ = (2 : ℝ) • x := by exact_mod_cast hsl.lie_h_e_nsmul
  have hAB : A * B = B * A + H := by
    apply eq_add_of_sub_eq'
    rw [← Ring.lie_def, ← LieHom.map_lie, hsl.lie_e_f]
  have hHA : H * A = A * H + (2 : ℝ) • A := by
    apply eq_add_of_sub_eq'
    rw [← Ring.lie_def, ← LieHom.map_lie, hhx, map_smul]
  let Q := sl2NormalCartan hHA
  obtain ⟨n, hn⟩ := hnil
  have hQ : aeval Q (sl2NormalWeightPolynomial ℝ n) = 0 :=
    aeval_sl2NormalCartan_eq_zero hAB hHA hn
  have hQss : Q.IsSemisimple :=
    Module.End.isSemisimple_of_squarefree_aeval_eq_zero (squarefree_sl2NormalWeightPolynomial n) hQ
  let D := LieDerivation.ad ℝ L h
  obtain ⟨hs, hhs⟩ := LieDerivation.IsKilling.exists_eq_ad (semisimpleLieDerivation D)
  let Hs := LieAlgebra.ad ℝ L hs
  have hHs : Hs = jordanSemisimplePart H := by
    change LieAlgebra.ad ℝ L hs = _
    rw [← LieDerivation.coe_ad_apply_eq_ad_apply hs, hhs]
    change jordanSemisimplePart D.toLinearMap = jordanSemisimplePart H
    rw [show D.toLinearMap = H from LieDerivation.coe_ad_apply_eq_ad_apply h]
  have hHs_ss : Hs.IsSemisimple := hHs ▸ (jordanSemisimplePart_properties H).2.2.1
  have hhsx : ⁅hs, x⁆ = (2 : ℝ) • x := by
    change Hs x = (2 : ℝ) • x
    let c : End ℝ ℝ := (2 : ℝ) • LinearMap.id
    let t : ℝ →ₗ[ℝ] L := (LinearMap.id : End ℝ ℝ).smulRight x
    have ht : H.comp t = t.comp c := by
      apply LinearMap.ext
      intro r
      change H (r • x) = ((2 : ℝ) * r) • x
      rw [map_smul, show H x = (2 : ℝ) • x from hhx, smul_smul, mul_comm]
    have hc : jordanSemisimplePart c = c :=
      jordanSemisimplePart_eq_of_decomposition c 0 c (by simp)
        (Module.End.IsSemisimple_smul _ Module.End.isSemisimple_id) (Commute.zero_left _) (by simp)
    have he := LinearMap.congr_fun (jordanSemisimplePart_intertwines t ht) (1 : ℝ)
    rw [hc, ← hHs] at he
    change Hs ((1 : ℝ) • x) = ((2 : ℝ) * 1) • x at he
    simpa only [one_smul, mul_one] using he
  have hQs : jordanSemisimplePart Q = Q :=
    jordanSemisimplePart_eq_of_decomposition Q 0 Q (by simp) hQss (Commute.zero_left _) (by simp)
  have hquot : Q.comp A.range.mkQ = A.range.mkQ.comp Hs := by
    have h := jordanSemisimplePart_intertwines A.range.mkQ
      (show Q.comp A.range.mkQ = A.range.mkQ.comp H from rfl)
    rwa [hQs, ← hHs] at h
  have hr : A.range ∈ Hs.invtSubmodule := by
    intro y hy
    have he := LinearMap.congr_fun hquot y
    change Q (Submodule.Quotient.mk y) = Submodule.Quotient.mk (Hs y) at he
    have hz : Submodule.Quotient.mk (p := A.range) y = 0 := by
      rwa [Submodule.Quotient.mk_eq_zero]
    rw [hz, map_zero] at he
    rwa [eq_comm, Submodule.Quotient.mk_eq_zero] at he
  obtain ⟨W, hw, hW⟩ := Module.End.isSemisimple_iff.mp hHs_ss A.range hr
  have hWstable : ∀ z ∈ W, Hs z ∈ W := hw
  let p := A.range.quotientEquivOfIsCompl W hW
  let T := Hs.restrict hWstable
  have hp : Q.comp (p.symm : W →ₗ[ℝ] L ⧸ A.range) = (p.symm : W →ₗ[ℝ] L ⧸ A.range).comp T := by
    rw [Submodule.toLinearMap_symm_quotientEquivOfIsCompl, ← LinearMap.comp_assoc, hquot,
      LinearMap.comp_assoc]
    rfl
  have hT : aeval T (sl2NormalWeightPolynomial ℝ n) = 0 := by
    have h := aeval_intertwines (p.symm : W →ₗ[ℝ] L ⧸ A.range) hp
      (sl2NormalWeightPolynomial ℝ n)
    rw [hQ, LinearMap.zero_comp] at h
    apply LinearMap.ext
    intro z
    apply p.symm.injective
    have he := LinearMap.congr_fun h z
    change (0 : L ⧸ A.range) = p.symm ((aeval T (sl2NormalWeightPolynomial ℝ n)) z) at he
    exact he.symm.trans (map_zero p.symm).symm
  obtain ⟨b, w, hb⟩ := exists_basis_of_aeval_sl2NormalWeightPolynomial_eq_zero hT
  exact ⟨⟨hs, hhsx, hHs_ss, W, hW, hWstable,
    b, w, fun i => (hb i).2, trace_restrict_normal hhsx hW _⟩⟩

namespace NilpotentNormalEulerData

variable {x : L} (d : NilpotentNormalEulerData x)

/-- The linear vector field on the normal directions after subtracting half
the Cartan action from the ambient Euler field. -/
def dilation : End ℝ d.normal :=
  1 - (1 / 2 : ℝ) • (LieAlgebra.ad ℝ L d.cartan).restrict d.cartan_mem

/-- The associated weights are one plus half the nonnegative weight indices. -/
def weight (i : Fin (finrank ℝ d.normal)) : ℝ :=
  1 + (d.indexWeight i : ℝ) / 2

theorem weight_pos (i : Fin (finrank ℝ d.normal)) : 0 < d.weight i := by
  unfold weight
  positivity

theorem dilation_basis_eq (i : Fin (finrank ℝ d.normal)) :
    d.dilation (d.basis i) = d.weight i • d.basis i := by
  simp only [dilation, weight, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
    cartan_basis_eq, smul_smul]
  module

theorem trace_dilation [FiniteDimensional ℝ L] :
    LinearMap.trace ℝ d.normal d.dilation =
      ((finrank ℝ L : ℝ) + (finrank ℝ d.normal : ℝ)) / 2 := by
  have hdim := Submodule.finrank_add_eq_of_isCompl d.isCompl_normal
  have hc : (finrank ℝ (LieAlgebra.ad ℝ L x).range : ℝ) + (finrank ℝ d.normal : ℝ) =
      (finrank ℝ L : ℝ) := by exact_mod_cast hdim
  simp only [dilation, map_sub, map_smul, LinearMap.trace_one, cartan_trace, smul_eq_mul]
  linear_combination hc / 2

theorem half_finrank_lt_trace_dilation [FiniteDimensional ℝ L] [Nontrivial L]
    (hx : IsNilpotent (LieAlgebra.ad ℝ L x)) :
    (finrank ℝ L : ℝ) / 2 < LinearMap.trace ℝ d.normal d.dilation := by
  have hnormal : d.normal ≠ ⊥ := by
    intro hbot
    have hrange := d.isCompl_normal.sup_eq_top
    rw [hbot, sup_bot_eq] at hrange
    have hs := LinearMap.range_eq_top.mp hrange
    obtain ⟨n, hn⟩ := hx
    have hsn : Function.Surjective ((LieAlgebra.ad ℝ L x) ^ n) := by
      rw [Module.End.coe_pow]
      exact hs.iterate n
    obtain ⟨z, hz⟩ := exists_ne (0 : L)
    obtain ⟨y, hy⟩ := hsn z
    rw [hn, LinearMap.zero_apply] at hy
    exact hz hy.symm
  have hp : (0 : ℝ) < finrank ℝ d.normal := by
    exact_mod_cast Nat.pos_of_ne_zero (fun hn => hnormal (Submodule.finrank_eq_zero.mp hn))
  rw [trace_dilation]
  linarith

end NilpotentNormalEulerData

end Langlands.Algebra
