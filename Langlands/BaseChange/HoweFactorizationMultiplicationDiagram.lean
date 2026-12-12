import Langlands.BaseChange.HoweFactorizationRecurrenceCoordinates

/-! # Multiplication matrices in the upper Howe coordinates -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open BushnellKutzko JacquetLanglands

universe u v w

section BasisChange

variable {F : Type u} {K : Type v} [Field F] [Field K] [Algebra F K] {n : ℕ}

/-- Changing from basis coordinates to a linear coordinate isomorphism
conjugates the matrix of multiplication by the corresponding change of basis. -/
theorem multiplicationMatrix_conj_equivFun
    (B : Module.Basis (Fin n) F K) (b : K ≃ₗ[F] (Fin n → F)) (a : Kˣ) :
    let k := Matrix.GeneralLinearGroup.toLin.symm
      (LinearMap.GeneralLinearGroup.ofLinearEquiv (B.equivFun.symm.trans b))
    k * multiplicationMatrix B a * k⁻¹ =
      Matrix.GeneralLinearGroup.toLin.symm (unitsConj b (subfieldUnits F K K a)) := by
  intro k
  let c := B.equivFun.symm.trans b
  change Matrix.GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv c) *
    multiplicationMatrix B a *
    (Matrix.GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv c))⁻¹ = _
  apply Matrix.GeneralLinearGroup.toLin.injective
  simp only [map_mul, map_inv, MulEquiv.apply_symm_apply]
  apply Units.ext
  apply LinearMap.ext
  intro v
  obtain ⟨x, rfl⟩ := b.surjective v
  have hc (z : K) : c (B.equivFun z) = b z := by
    simp only [c, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  have hx : c.symm (b x) = B.equivFun x := by
    apply c.injective
    rw [c.apply_symm_apply, hc]
  change c ((Algebra.leftMulMatrix B (a : K)).mulVec (c.symm (b x))) =
    b ((a : K) * b.symm (b x))
  rw [hx, b.symm_apply_apply]
  have hm : (Algebra.leftMulMatrix B (a : K)).mulVec (B.equivFun x) =
      B.equivFun ((a : K) * x) :=
    Algebra.leftMulMatrix_mulVec_repr B (a : K) x
  rw [hm, hc]

end BasisChange

/-- In arbitrary upper coordinates, restriction of scalars sends
multiplication over the larger field to multiplication over the smaller one. -/
def HoweFactorizationMultiplicationDiagramStatement
    {F : Type u} {E : Type v} {K : Type w} [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra E K] [Algebra F K] [IsScalarTower F E K]
    {n m r : ℕ} (h : n = m * r)
    (B : Module.Basis (Fin r) F E) (B' : Module.Basis (Fin m) E K)
    (bF : K ≃ₗ[F] (Fin n → F)) (bE : K ≃ₗ[E] (Fin m → E)) : Prop :=
  let BF := (restrictionTowerBasis B B').reindex (finCongr h).symm
  let kF := Matrix.GeneralLinearGroup.toLin.symm
    (LinearMap.GeneralLinearGroup.ofLinearEquiv (BF.equivFun.symm.trans bF))
  let kE := Matrix.GeneralLinearGroup.toLin.symm
    (LinearMap.GeneralLinearGroup.ofLinearEquiv (B'.equivFun.symm.trans bE))
  ∀ a : Kˣ,
    MulAut.conj kF (restrictionEmbeddingAtRank B h ((MulAut.conj kE).symm
        (Matrix.GeneralLinearGroup.toLin.symm (unitsConj bE (subfieldUnits E K K a))))) =
      Matrix.GeneralLinearGroup.toLin.symm (unitsConj bF (subfieldUnits F K K a))

theorem howeFactorizationMultiplicationDiagram
    {F : Type u} {E : Type v} {K : Type w} [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra E K] [Algebra F K] [IsScalarTower F E K]
    {n m r : ℕ} (h : n = m * r)
    (B : Module.Basis (Fin r) F E) (B' : Module.Basis (Fin m) E K)
    (bF : K ≃ₗ[F] (Fin n → F)) (bE : K ≃ₗ[E] (Fin m → E)) :
    HoweFactorizationMultiplicationDiagramStatement.{u,v,w} h B B' bF bE := by
  unfold HoweFactorizationMultiplicationDiagramStatement
  intro BF kF kE a
  have hE : MulAut.conj kE (multiplicationMatrix B' a) =
      Matrix.GeneralLinearGroup.toLin.symm (unitsConj bE (subfieldUnits E K K a)) :=
    multiplicationMatrix_conj_equivFun B' bE a
  rw [← hE, MulEquiv.symm_apply_apply, restrictionEmbeddingAtRank_eq_multiplicationMatrix]
  exact multiplicationMatrix_conj_equivFun BF bF a

#check @HoweFactorizationMultiplicationDiagramStatement.{u,v,w}

end Langlands.BaseChange
