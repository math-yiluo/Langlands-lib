import Langlands.LinearAlgebra.JordanChevalleyFunctoriality
import Langlands.Representation.RealReductive.CartanTraceForm
import Langlands.Representation.RealReductive.IwasawaLieAlgebra
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-! # Additive Jordan decomposition in the ambient algebra -/

noncomputable section

set_option autoImplicit false

open Langlands.LinearAlgebra LieAlgebra Module Polynomial

universe u v

namespace Langlands.RealReductive.RealReductiveGroup

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The additive semisimple part of an ambient element, obtained from its left multiplication. -/
def ambientJordanSemisimplePart (X : A) : A :=
  jordanSemisimplePart (Algebra.lmul ℝ A X) 1

private theorem ambientJordanSemisimplePart_eq_aeval (X : A) :
    ∃ p : ℝ[X], aeval (Algebra.lmul ℝ A X) p =
      jordanSemisimplePart (Algebra.lmul ℝ A X) := by
  have hp := (jordanSemisimplePart_properties (Algebra.lmul ℝ A X)).1
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hp
  exact hp

theorem ambientJordanSemisimplePart_mem_adjoin (X : A) :
    ambientJordanSemisimplePart X ∈ Algebra.adjoin ℝ ({X} : Set A) := by
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  obtain ⟨p, hp⟩ := ambientJordanSemisimplePart_eq_aeval X
  refine ⟨p, ?_⟩
  rw [aeval_algHom_apply] at hp
  change aeval X p = ambientJordanSemisimplePart X
  have he := congrArg (fun f : End ℝ A => f 1) hp
  change aeval X p * 1 = ambientJordanSemisimplePart X at he
  simpa only [mul_one] using he

private theorem lmul_ambientJordanSemisimplePart (X : A) :
    Algebra.lmul ℝ A (ambientJordanSemisimplePart X) =
      jordanSemisimplePart (Algebra.lmul ℝ A X) := by
  obtain ⟨p, hp⟩ := ambientJordanSemisimplePart_eq_aeval X
  rw [aeval_algHom_apply] at hp
  have hv : aeval X p = ambientJordanSemisimplePart X := by
    have he := congrArg (fun f : End ℝ A => f 1) hp
    change aeval X p * 1 = ambientJordanSemisimplePart X at he
    simpa only [mul_one] using he
  rwa [hv] at hp

private theorem isNilpotent_sub_ambientJordanSemisimplePart (X : A) :
    IsNilpotent (X - ambientJordanSemisimplePart X) := by
  apply (LinearMap.isNilpotent_mulLeft_iff ℝ _).mp
  change IsNilpotent (Algebra.lmul ℝ A (X - ambientJordanSemisimplePart X))
  rw [map_sub, lmul_ambientJordanSemisimplePart]
  exact (jordanSemisimplePart_properties (Algebra.lmul ℝ A X)).2.1

private def rightMultiplication : Aᵐᵒᵖ →ₐ[ℝ] End ℝ A where
  toFun x := LinearMap.mulRight ℝ x.unop
  map_one' := LinearMap.ext mul_one
  map_mul' x y := by
    ext z
    exact (mul_assoc z y.unop x.unop).symm
  map_zero' := LinearMap.ext mul_zero
  map_add' x y := LinearMap.ext fun z => mul_add z x.unop y.unop
  commutes' r := LinearMap.ext fun z => by
    change z * algebraMap ℝ A r = r • z
    rw [← Algebra.commutes r z, Algebra.smul_def]

private theorem isSemisimple_ad_of_isSemisimple_lmul {X : A}
    (hX : (Algebra.lmul ℝ A X).IsSemisimple) : (ad ℝ A X).IsSemisimple := by
  let p := minpoly ℝ (Algebra.lmul ℝ A X)
  have hp : aeval X p = 0 := by
    apply (Algebra.lmul_injective (R := ℝ) (A := A))
    rw [← aeval_algHom_apply, map_zero]
    exact minpoly.aeval _ _
  have hr : Module.End.IsSemisimple (LinearMap.mulRight ℝ X) := by
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hX.minpoly_squarefree
    change aeval (rightMultiplication (MulOpposite.op X)) p = 0
    rw [aeval_algHom_apply, aeval_op_apply, hp, MulOpposite.op_zero, map_zero]
  exact Module.End.IsSemisimple.sub_of_commute (LinearMap.commute_mulLeft_right X X) hX hr

private theorem ad_sub_ambientJordanSemisimplePart (X : A) :
    ad ℝ A (X - ambientJordanSemisimplePart X) = jordanNilpotentPart (ad ℝ A X) := by
  let S := ambientJordanSemisimplePart X
  let N := X - S
  have hS : (Algebra.lmul ℝ A S).IsSemisimple :=
    lmul_ambientJordanSemisimplePart X ▸
      (jordanSemisimplePart_properties (Algebra.lmul ℝ A X)).2.2.1
  have hN : IsNilpotent N := isNilpotent_sub_ambientJordanSemisimplePart X
  have hNad : IsNilpotent (ad ℝ A N) :=
    (LinearMap.commute_mulLeft_right N N).isNilpotent_sub
      ((LinearMap.isNilpotent_mulLeft_iff ℝ N).mpr hN)
      ((LinearMap.isNilpotent_mulRight_iff ℝ N).mpr hN)
  have hNS : Commute N S :=
    (Algebra.commute_of_mem_adjoin_self (ambientJordanSemisimplePart_mem_adjoin X)).sub_left
      (Commute.refl S)
  have hc : Commute (ad ℝ A N) (ad ℝ A S) := by
    have he : ⁅N, S⁆ = 0 := sub_eq_zero.mpr hNS.eq
    have hf : ⁅ad ℝ A N, ad ℝ A S⁆ = 0 := by rw [← LieHom.map_lie, he, map_zero]
    exact sub_eq_zero.mp hf
  have hsum : ad ℝ A X = ad ℝ A N + ad ℝ A S := by
    rw [show N = X - S from rfl, map_sub, sub_add_cancel]
  rw [jordanNilpotentPart, jordanSemisimplePart_eq_of_decomposition _ _ _ hNad
    (isSemisimple_ad_of_isSemisimple_lmul hS) hc hsum, ← map_sub]

omit [FiniteDimensional ℝ A] in
private theorem regularTrace_eq_zero_of_isNilpotent {X : A} (hX : IsNilpotent X) :
    regularTrace A X = 0 := by
  rw [regularTrace_apply]
  exact isNilpotent_iff_eq_zero.mp (LinearMap.isNilpotent_trace_of_isNilpotent
    ((LinearMap.isNilpotent_mulLeft_iff ℝ X).mpr hX))

variable [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (R : RealReductiveGroup A G)

private theorem involutionTraceForm_lie_left (x y z : A) :
    involutionTraceForm R.dagger ⁅x, y⁆ z =
      involutionTraceForm R.dagger y ⁅R.dagger x, z⁆ := by
  change involutionTraceForm R.dagger (x * y - y * x) z =
    involutionTraceForm R.dagger y (R.dagger x * z - z * R.dagger x)
  simp only [map_sub, LinearMap.sub_apply]
  rw [involutionTraceForm_mul_left R.dagger x y z, involutionTraceForm_mul_right R.dagger x y z]

/-- The Lie algebra is closed under the ambient additive Jordan decomposition. -/
theorem ambientJordanSemisimplePart_mem_lieAlgebra (X : R.lieAlgebra) :
    ambientJordanSemisimplePart (X : A) ∈ R.lieAlgebra := by
  let N := (X : A) - ambientJordanSemisimplePart (X : A)
  have hN : IsNilpotent N := isNilpotent_sub_ambientJordanSemisimplePart (X : A)
  have hNpoly : N ∈ Algebra.adjoin ℝ ({(X : A)} : Set A) :=
    sub_mem (Algebra.subset_adjoin (Set.mem_singleton _))
      (ambientJordanSemisimplePart_mem_adjoin (X : A))
  have hnorm (Y : R.lieAlgebra) : ⁅N, (Y : A)⁆ ∈ R.lieAlgebra := by
    let i := R.lieAlgebra.toSubmodule.subtype
    have he := jordanNilpotentPart_intertwines i (f := ad ℝ R.lieAlgebra X)
      (g := ad ℝ A (X : A)) (LinearMap.ext fun _ => rfl)
    change (ad ℝ A N) (Y : A) ∈ R.lieAlgebra
    rw [ad_sub_ambientJordanSemisimplePart]
    have hy := LinearMap.congr_fun he Y
    change (jordanNilpotentPart (ad ℝ A (X : A))) (Y : A) =
      ((jordanNilpotentPart (ad ℝ R.lieAlgebra X) Y : R.lieAlgebra) : A) at hy
    rw [hy]
    exact (jordanNilpotentPart (ad ℝ R.lieAlgebra X) Y).property
  let B := involutionTraceForm R.dagger
  let W := R.lieAlgebra.toSubmodule
  let P := B.orthogonal W
  have hsym : B.IsSymm := ⟨involutionTraceForm_comm R.dagger⟩
  have hnd : (B.restrict W).Nondegenerate := by
    constructor <;> intro U hU <;> by_contra hn
    all_goals
      have hUv : (U : A) ≠ 0 := fun h => hn (Subtype.ext h)
      exact (involutionTraceForm_self_pos R.dagger_isPositive hUv).ne' (hU U)
  have hcompl : IsCompl W P := B.isCompl_orthogonal_of_restrict_nondegenerate hsym.isRefl hnd
  have hsum : N ∈ W ⊔ P := hcompl.sup_eq_top.symm ▸ Submodule.mem_top
  obtain ⟨Y, hY, Z, hZ, hNsum⟩ := Submodule.mem_sup.mp hsum
  have hZsub : Z = N - Y := by rw [← hNsum, add_sub_cancel_left]
  have hZcomm (U : R.lieAlgebra) : Commute Z (U : A) := by
    have hZW : ⁅Z, (U : A)⁆ ∈ W := by
      rw [hZsub, sub_lie]
      exact W.sub_mem (hnorm U) (R.lieAlgebra.lie_mem hY U.property)
    have hZP : ⁅(U : A), Z⁆ ∈ P := by
      intro V hV
      change B V ⁅(U : A), Z⁆ = 0
      rw [involutionTraceForm_comm, R.involutionTraceForm_lie_left, involutionTraceForm_comm]
      exact hZ _ (R.lieAlgebra.lie_mem (R.daggerLie U).property hV)
    have he : ⁅Z, (U : A)⁆ = 0 :=
      Submodule.disjoint_def.mp hcompl.disjoint _ hZW (by simpa only [lie_skew Z] using P.neg_mem hZP)
    exact sub_eq_zero.mp he
  have hZd : Commute (R.dagger Z) (X : A) := by
    have he := congrArg (fun x : A => R.dagger x) (hZcomm (R.daggerLie X)).eq
    change R.dagger Z * (X : A) = (X : A) * R.dagger Z
    simpa only [R.dagger.apply_mul, R.coe_daggerLie, R.dagger.apply_apply] using he.symm
  have hNZ := Algebra.commute_of_mem_adjoin_singleton_of_commute hNpoly hZd
  have hNdZ : Commute (R.dagger N) Z := by
    have he := congrArg (fun x : A => R.dagger x) hNZ.eq
    change R.dagger N * Z = Z * R.dagger N
    simpa only [R.dagger.apply_mul, R.dagger.apply_apply] using he
  have hNd : IsNilpotent (R.dagger N) := by
    have hp (k : ℕ) : R.dagger (N ^ k) = R.dagger N ^ k := by
      induction k with
      | zero => rw [pow_zero, pow_zero, R.dagger.apply_one]
      | succ k ih => rw [pow_succ, R.dagger.apply_mul, ih, pow_succ']
    obtain ⟨k, hk⟩ := hN
    exact ⟨k, by rw [← hp, hk, R.dagger.apply_zero]⟩
  have hBN : B Z N = 0 := by
    change involutionTraceForm R.dagger Z N = 0
    rw [involutionTraceForm_apply, regularTrace_eq_zero_of_isNilpotent (hNZ.isNilpotent_mul_left hN),
      regularTrace_eq_zero_of_isNilpotent (hNdZ.isNilpotent_mul_right hNd), add_zero]
  have hBZ : B Z Z = 0 := by
    rw [← hNsum, map_add, involutionTraceForm_comm R.dagger Z Y, hZ Y hY, zero_add] at hBN
    exact hBN
  have hZzero : Z = 0 := by
    by_contra hn
    exact (involutionTraceForm_self_pos R.dagger_isPositive hn).ne' hBZ
  have hNW : N ∈ W := by rw [← hNsum, hZzero, add_zero]; exact hY
  have hf : (X : A) - N = ambientJordanSemisimplePart (X : A) := sub_sub_cancel _ _
  exact hf ▸ W.sub_mem X.property hNW

/-- The left multiplication operator of every element of a Cartan subalgebra is semisimple. -/
theorem isSemisimple_lmul_of_mem_cartan {h : LieSubalgebra ℝ R.lieAlgebra}
    (hh : R.IsCartanSubalgebra h) {X : R.lieAlgebra} (hX : X ∈ h) :
    (Algebra.lmul ℝ A (X : A)).IsSemisimple := by
  let S : R.lieAlgebra := ⟨ambientJordanSemisimplePart (X : A),
    R.ambientJordanSemisimplePart_mem_lieAlgebra X⟩
  let N := X - S
  have hh' : h.IsCartanSubalgebra := hh
  have hN : N ∈ h := by
    rw [← hh'.self_normalizing]
    apply (h.mem_normalizer_iff' N).mpr
    intro Y hY
    have hp : (N : A) ∈ Algebra.adjoin ℝ ({(X : A)} : Set A) :=
      sub_mem (Algebra.subset_adjoin (Set.mem_singleton _))
        (ambientJordanSemisimplePart_mem_adjoin (X : A))
    have hc := Algebra.commute_of_mem_adjoin_singleton_of_commute hp
      (R.commute_of_mem_cartan hh hY hX)
    have he : ⁅Y, N⁆ = 0 := Subtype.ext (sub_eq_zero.mpr hc.eq)
    rw [he]
    exact h.zero_mem
  have hn : IsNilpotent (N : A) := isNilpotent_sub_ambientJordanSemisimplePart (X : A)
  have he : X = S := sub_eq_zero.mp (R.eq_zero_of_isNilpotent_mem_cartan hh hN hn)
  rw [he]
  change (Algebra.lmul ℝ A (ambientJordanSemisimplePart (X : A))).IsSemisimple
  rw [lmul_ambientJordanSemisimplePart]
  exact (jordanSemisimplePart_properties (Algebra.lmul ℝ A (X : A))).2.2.1

end Langlands.RealReductive.RealReductiveGroup
