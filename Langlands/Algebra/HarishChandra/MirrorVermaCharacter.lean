import Langlands.Algebra.HarishChandra.CartanVermaModule
import Langlands.Algebra.HarishChandra.HighestWeightParameterCharacter
import Langlands.Representation.RealReductive.CartanOppositeProduct

/-! # Central characters on mirror Verma quotients -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Algebra.HarishChandra

open Langlands.Algebra.UniversalEnveloping LieAlgebra LieModule

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L} {X : H}

local notation "U" => UniversalEnvelopingAlgebra ℂ L
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "Z" => Subalgebra.center ℂ U

theorem WeightBasis.rho_neg (B : WeightBasis H) (hC : IsSplitCartan H) (X : H) :
    B.rho (-X) = -B.rho X := by
  classical
  let flip := fun a => if ha : ⇑(B.w a) ≠ 0 then (B.exists_neg hC a ha).choose else a
  have hflip (a : Fin B.n) : B.w (flip a) = -B.w a := by
    dsimp [flip]
    split
    · rename_i ha
      exact (B.exists_neg hC a ha).choose_spec
    · rename_i ha
      rw [LinearMap.coe_injective (show ⇑(B.w a) = ⇑(0 : H →ₗ[ℂ] ℂ) from not_not.mp ha), neg_zero]
  rw [rho, rho, ← smul_neg, ← Finset.sum_neg_distrib]
  apply congrArg (_ • ·)
  refine Finset.sum_bij' (fun a _ => flip a) (fun a _ => flip a) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    simpa only [Finset.mem_filter, Finset.mem_univ, hflip, LinearMap.neg_apply, map_neg] using ha
  · intro a ha
    simpa only [Finset.mem_filter, Finset.mem_univ, hflip, LinearMap.neg_apply, map_neg, neg_neg] using ha
  · intro a ha
    exact (B.line a _ (B.ne_zero_of_re_ne_zero (Finset.mem_filter.mp ha).2.ne')
      (by rw [hflip, hflip, neg_neg])).symm
  · intro a ha
    exact (B.line a _ (B.ne_zero_of_re_ne_zero (Finset.mem_filter.mp ha).2.ne')
      (by rw [hflip, hflip, neg_neg])).symm
  · intro a _
    rw [hflip, neg_neg]

/-- A functional killed by the positive roots and transforming by `ν` under
transpose Cartan action vanishes on all images of the corresponding right ideal. -/
theorem mirrorVerma_vanish {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ν : H →ₗ[ℂ] ℂ) (T : U →ₐ[ℂ] Module.End ℂ V) (q : V →ₗ[ℂ] ℂ)
    (hpos : ∀ x ∈ positiveRootSubmodule H X, ∀ v, q (T (ι x) v) = 0)
    (hν : ∀ h : H, ∀ v, q (T (ι (h : L)) v) = ν h * q v)
    {a : U} (ha : a ∈ vermaIdeal H X ν) (v : V) : q (T a v) = 0 := by
  let E := q.comp ((LinearMap.applyₗ (R := ℂ) v).comp T.toLinearMap)
  suffices vermaIdeal H X ν ≤ LinearMap.ker E from LinearMap.mem_ker.mp (this ha)
  rw [vermaIdeal, sup_le_iff, generatorRightIdeal, cartanShiftSpan]
  constructor
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, b, rfl⟩
    change q (T (ι x * b) v) = 0
    rw [map_mul, Module.End.mul_apply, hpos x hx]
  · apply Submodule.span_le.mpr
    rintro _ ⟨h, b, rfl⟩
    change q (T ((ι (h : L) - algebraMap ℂ U (ν h)) * b) v) = 0
    rw [map_mul, Module.End.mul_apply, map_sub, LinearMap.sub_apply, map_sub,
      AlgHom.commutes, Module.algebraMap_end_apply, map_smul, hν, smul_eq_mul, sub_self]

/-- A transpose eigenfunctional vanishes on images of negative root vectors if
its weight is maximal in the given eigenbasis. -/
theorem transpose_kill_negative {V I : Type*} [AddCommGroup V] [Module ℂ V]
    (T : U →ₐ[ℂ] Module.End ℂ V) (q : V →ₗ[ℂ] ℂ) (c : ℂ)
    (hq : ∀ v, q (T (ι (X : L)) v) = c * q v)
    (b : Module.Basis I ℂ V) (w : I → ℂ) (hb : ∀ i, T (ι (X : L)) (b i) = w i • b i)
    (hw : ∀ i, (w i).re ≤ c.re) :
    ∀ x ∈ positiveRootSubmodule H (-X), ∀ v, q (T (ι x) v) = 0 := by
  intro x hx v
  suffices q.comp (T (ι x)) = 0 from DFunLike.congr_fun this v
  apply b.ext
  intro i
  let E := q.comp ((LinearMap.applyₗ (R := ℂ) (b i)).comp
    (T.toLinearMap.comp (UniversalEnvelopingAlgebra.ι ℂ).toLinearMap))
  suffices positiveRootSubmodule H (-X) ≤ LinearMap.ker E from LinearMap.mem_ker.mp (this hx)
  refine iSup₂_le fun χ hχ y hy => ?_
  by_cases h0 : y = 0
  · rw [h0]; exact Submodule.zero_mem _
  have hn := weightSpace_ne_bot_of_mem hy h0
  change 0 < (weightForm hn (-X)).re at hχ
  rw [map_neg, Complex.neg_re, neg_pos] at hχ
  have hne : c - w i - χ X ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    have := congrArg Complex.re he
    rw [Complex.sub_re] at this
    change (χ X).re < 0 at hχ
    linarith [hw i]
  change q (T (ι y) (b i)) = 0
  apply (mul_eq_zero.mp (show (c - w i - χ X) * q (T (ι y) (b i)) = 0 from ?_)).resolve_left hne
  have hc := commutatorMap_ι (X : L) y
  rw [commutatorMap_apply, show ⁅(X : L), y⁆ = χ X • y from (mem_weightSpace _ _).mp hy X,
    map_smul] at hc
  have he := congrArg (fun a => q (T a (b i))) hc
  simp only [map_sub, map_mul, LinearMap.sub_apply, Module.End.mul_apply, hq, hb, map_smul,
    LinearMap.smul_apply, smul_eq_mul] at he
  linear_combination he

variable [FiniteDimensional ℂ L] (hC : IsSplitCartan H) (hX : IsRealRegular H X)

/-- The central scalar on a mirror Verma quotient is the highest-weight scalar
in the opposite chamber at the same unshifted weight. -/
theorem sub_mem_vermaIdeal_opposite (ν : H →ₗ[ℂ] ℂ) (z : Z) :
    (z : U) - algebraMap ℂ U (highestWeightVermaCentralCharacter hC hX ν z) ∈
      vermaIdeal H (-X) ν := by
  classical
  obtain ⟨B⟩ := hC.nonempty_sortedWeightBasis hX
  let T := highestWeightVermaAction H X ν
  let b := B.highestWeightVermaBasis hC.isLieAbelian ν
  let o : B.NegativeExponents := ⟨0, by simp⟩
  let q := b.coord o
  have ho : q (b o) = 1 := by simp [q, Module.Basis.coord_apply]
  have hw : ∀ h : H, ∀ i, T (ι (h : L)) (b i) =
      (ν h + monomialRootWeight B.w i.1 h) • b i := B.highestWeightVermaBasis_weight _ ν
  have hν : ∀ h : H, ∀ v, q (T (ι (h : L)) v) = ν h * q v := by
    intro h v
    suffices q.comp (T (ι (h : L))) = ν h • q from DFunLike.congr_fun this v
    apply b.ext
    intro i
    rw [LinearMap.comp_apply, hw, map_smul, LinearMap.smul_apply]
    by_cases hi : i = o
    · subst i
      simp [o, monomialRootWeight]
    · simp [q, Module.Basis.coord_apply, Ne.symm hi]
  have hp := transpose_kill_negative T q (ν X) (hν X) b _ (hw X) (by
    intro i
    rw [Complex.add_re, add_le_iff_nonpos_right, realWeight_sum]
    refine Finset.sum_nonpos fun j _ => ?_
    by_cases hj : i.val j = 0
    · simp [hj]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (i.property j hj).le)
  obtain ⟨s, hs⟩ := exists_sub_mem_vermaIdeal hC hX.neg (z : U)
    (fun h => sub_eq_zero.mpr ((Subalgebra.mem_center_iff.mp z.2) (ι (h : L)))) ν
  have he := mirrorVerma_vanish ν T q hp hν hs (b o)
  rw [map_sub, LinearMap.sub_apply, map_sub, AlgHom.commutes, Module.algebraMap_end_apply,
    show T (z : U) (b o) = _ from highestWeightVermaAction_center hC hX ν z (b o),
    map_smul, map_smul, ho, smul_eq_mul, smul_eq_mul, mul_one, mul_one, sub_eq_zero] at he
  rwa [he]

include hX in
/-- Mirror weights use the shift by subtraction of the positive half sum. -/
theorem sub_mem_vermaIdeal_parameter (B : WeightBasis H) (Λ : H →ₗ[ℂ] ℂ) (z : Z) :
    (z : U) - algebraMap ℂ U (highestWeightParameterCharacter hC Λ z) ∈
      vermaIdeal H X (Λ + B.rho X) := by
  have hv := sub_mem_vermaIdeal_opposite hC hX.neg (Λ - B.rho (-X)) z
  rw [← highestWeightParameterCharacter_eq_verma, neg_neg, B.rho_neg hC, sub_neg_eq_add] at hv
  exact hv

include hX in
/-- The central character on a transpose eigenfunctional. -/
theorem transpose_eigen_center {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : WeightBasis H) (ν : H →ₗ[ℂ] ℂ) (T : U →ₐ[ℂ] Module.End ℂ V) (q : V →ₗ[ℂ] ℂ)
    (hpos : ∀ x ∈ positiveRootSubmodule H X, ∀ v, q (T (ι x) v) = 0)
    (hν : ∀ h : H, ∀ v, q (T (ι (h : L)) v) = ν h * q v) (z : Z) (v : V) :
    q (T (z : U) v) = highestWeightParameterCharacter hC (ν - B.rho X) z * q v := by
  have hv := sub_mem_vermaIdeal_parameter hC hX B (ν - B.rho X) z
  rw [sub_add_cancel] at hv
  have he := mirrorVerma_vanish ν T q hpos hν hv v
  rwa [map_sub, LinearMap.sub_apply, map_sub, AlgHom.commutes, Module.algebraMap_end_apply,
    map_smul, smul_eq_mul, sub_eq_zero] at he

end Langlands.Algebra.HarishChandra
