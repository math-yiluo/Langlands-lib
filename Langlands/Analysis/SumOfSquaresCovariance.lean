import Langlands.Analysis.SumOfSquaresResolvent
import Mathlib.Analysis.Normed.Operator.Extend

/-! # Unitary covariance of the sum-of-squares resolvent -/

noncomputable section

open Function Set
open scoped ComplexConjugate InnerProductSpace

set_option autoImplicit false

namespace Langlands.Analysis.SumOfSquares

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} [Fintype ι] {D : Submodule ℂ H} (X : ι → D →ₗ[ℂ] D)

private theorem ext_energySpace (u v : energySpace X)
    (h : inclusion X u = inclusion X v)
    (hd : ∀ i, weakDerivative X i u = weakDerivative X i v) : u = v := by
  apply Subtype.ext
  apply (WithLp.ext_iff 2).mpr
  exact Prod.ext h ((WithLp.ext_iff 2).mpr (funext hd))

/-- The linear inclusion of the common domain into the closed joint graph. -/
def fromDomainLinear : D →ₗ[ℂ] energySpace X where
  toFun := fromDomain X
  map_add' x y := by
    apply ext_energySpace X <;> simp
  map_smul' c x := by
    apply ext_energySpace X <;> simp

theorem denseRange_fromDomainLinear : DenseRange (fromDomainLinear X) := by
  intro u
  rw [closure_subtype, ← range_comp]
  exact u.property

private theorem inner_energySpace (u v : energySpace X) :
    ⟪u, v⟫_ℂ = ⟪inclusion X u, inclusion X v⟫_ℂ +
      ∑ i, ⟪weakDerivative X i u, weakDerivative X i v⟫_ℂ := by
  change ⟪u.val, v.val⟫_ℂ = _
  rw [WithLp.prod_inner_apply, PiLp.inner_apply]
  rfl

variable [CompleteSpace H]

set_option backward.isDefEq.respectTransparency false in
/-- A unitary symmetry that preserves a common invariant domain and its sum of squares
commutes with the bounded resolvent obtained from the closed joint graph. -/
theorem resolvent_commute_of_sumOfSquares (U : H ≃ₗᵢ[ℂ] H) (T : D ≃ₗ[ℂ] D)
    (hT : ∀ x : D, (T x : H) = U (x : H))
    (hX : ∀ i (x y : D), ⟪(X i x : H), (y : H)⟫_ℂ = -⟪(x : H), (X i y : H)⟫_ℂ)
    (hQ : ∀ x : D, ∑ i, X i (X i (T x)) = T (∑ i, X i (X i x))) :
    Commute (resolvent X) U.toLinearIsometry.toContinuousLinearMap := by
  let j := fromDomainLinear X
  have hj : DenseRange j := denseRange_fromDomainLinear X
  have hform (x y : D) : ⟪j x, j y⟫_ℂ = ⟪(x : H), (y : H)⟫_ℂ -
      ⟪(x : H), ((∑ i, X i (X i y)) : D)⟫_ℂ := by
    rw [inner_energySpace]
    change ⟪inclusion X (fromDomain X x), inclusion X (fromDomain X y)⟫_ℂ +
      (∑ i, ⟪weakDerivative X i (fromDomain X x), weakDerivative X i (fromDomain X y)⟫_ℂ) = _
    simp only [inclusion_fromDomain, weakDerivative_fromDomain, hX, sub_eq_add_neg,
      ← Finset.sum_neg_distrib, Submodule.coe_sum, inner_sum]
  have hnorm (x : D) : ‖j (T x)‖ = ‖j x‖ := by
    have hinner : ⟪j (T x), j (T x)⟫_ℂ = ⟪j x, j x⟫_ℂ := by
      rw [hform, hform, hQ, hT, hT, U.inner_map_map, U.inner_map_map]
    have hs := congrArg (RCLike.re (K := ℂ)) hinner
    rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at hs
    nlinarith [norm_nonneg (j (T x)), norm_nonneg (j x)]
  let V := T.extendOfIsometry j j hj hj hnorm
  let J := inclusion X
  let Jadj := ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := energySpace X) (F := H) J
  have hJ (u : energySpace X) : J (V u) = U (J u) := by
    refine hj.induction_on (p := fun v => J (V v) = U (J v)) u
      (isClosed_eq (J.continuous.comp V.continuous) (U.continuous.comp J.continuous)) ?_
    intro x
    rw [LinearEquiv.extendOfIsometry_eq]
    exact hT x
  have hV (z w : energySpace X) : ⟪V z, V w⟫_ℂ = ⟪z, w⟫_ℂ := by
    simp only [inner_eq_sum_norm_sq_div_four, ← V.map_smul, ← V.map_add, ← V.map_sub, V.norm_map]
  have hAdj (x : H) : Jadj (U x) = V (Jadj x) := by
    apply ext_inner_right ℂ
    intro u
    obtain ⟨y, rfl⟩ := V.surjective u
    rw [ContinuousLinearMap.adjoint_inner_left, hJ, U.inner_map_map, hV,
      ContinuousLinearMap.adjoint_inner_left]
  rw [commute_iff_eq]
  ext x : 1
  change J (Jadj (U x)) = U (J (Jadj x))
  rw [hAdj, hJ]

end Langlands.Analysis.SumOfSquares
