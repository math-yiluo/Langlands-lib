import Langlands.BaseChange.HoweFactorizationLowerRegularity
import Langlands.BaseChange.RegularMatrixCentralizerAlgebraProof
import Langlands.BaseChange.SubfieldCommutantGroup
import Langlands.BushnellKutzko.StratumSemilinearTransport

/-! # Multiplication in the commutant coordinates of the Howe recurrence -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open BushnellKutzko JacquetLanglands SubfieldCommutantGroup TraceFormula
open scoped Matrix

universe u v w z

section Multiplication

variable {F : Type u} {K : Type v} [Field F] [Field K] [Algebra F K] {n : ℕ}

/-- Every element of the regular centralizer in multiplication coordinates
is itself multiplication by a field unit. -/
theorem exists_multiplicationMatrix_of_mem_glCentralizer
    (B : Module.Basis (Fin n) F K) (a : Kˣ)
    (ha : IsRegularSemisimple (multiplicationMatrix B a)) (x : GeneralLinear n F)
    (hx : x ∈ glCentralizer (multiplicationMatrix B a)) :
    ∃ b : Kˣ, multiplicationMatrix B b = x := by
  let f := Algebra.leftMulMatrix B
  rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff] at hx
  have hcomm : Commute x (multiplicationMatrix B a) := hx
  have hmat : Commute x.val (f (a : K)) := hcomm.map (Units.coeHom _)
  obtain ⟨b, hb⟩ :=
    (regularMatrixCentralizerAlgebra F n (f (a : K)) ha).2.2.2 x.val |>.mpr hmat
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective b
  rw [charpolyRootEvaluation_mk, Polynomial.aeval_algHom_apply] at hb
  let : FiniteDimensional F K := Module.Finite.of_basis B
  have hrank : Module.finrank F K = n := by simpa using Module.finrank_eq_card_basis B
  let : NeZero n := ⟨hrank ▸ Module.finrank_pos.ne'⟩
  let y := Polynomial.aeval (a : K) q
  have hy : y ≠ 0 := by
    intro h
    have hzero : f y = 0 := by rw [h, map_zero]
    exact x.ne_zero (hb.symm.trans hzero)
  exact ⟨Units.mk0 y hy, Units.ext hb⟩

/-- With the basis obtained from a coordinate isomorphism, the matrix of a
field unit acts by multiplication in those coordinates. -/
theorem multiplicationMatrix_eq_coordinates
    (b : K ≃ₗ[F] (Fin n → F)) (a : Kˣ) :
    multiplicationMatrix ((Pi.basisFun F (Fin n)).map b.symm) a =
      Matrix.GeneralLinearGroup.toLin.symm (unitsConj b (subfieldUnits F K K a)) := by
  let B := (Pi.basisFun F (Fin n)).map b.symm
  have hrepr (x : K) : (fun i => B.repr x i) = b x := by
    funext i
    simp [B]
  apply Matrix.GeneralLinearGroup.toLin.injective
  rw [MulEquiv.apply_symm_apply]
  apply Units.ext
  apply LinearMap.ext
  intro v
  obtain ⟨x, rfl⟩ := b.surjective v
  change (Algebra.leftMulMatrix B (a : K)).mulVec (b x) = b ((a : K) * b.symm (b x))
  rw [b.symm_apply_apply, ← hrepr ((a : K) * x), ← hrepr x]
  exact Algebra.leftMulMatrix_mulVec_repr B (a : K) x

end Multiplication

section Tower

variable {D : Type v} {M : Type w} {K : Type z} [Field D] [Field M] [Field K]
  [Algebra D M] [Algebra M K] [Algebra D K] [IsScalarTower D M K]
  {t r m : ℕ} (ht : t = m * r) (B : Module.Basis (Fin r) D M)
  (B' : Module.Basis (Fin m) M K)

/-- Restriction in a chosen target rank uses the reindexed tower basis. -/
theorem restrictionEmbeddingAtRank_eq_multiplicationMatrix (a : Kˣ) :
    restrictionEmbeddingAtRank B ht (multiplicationMatrix B' a) =
      multiplicationMatrix ((restrictionTowerBasis B B').reindex (finCongr ht).symm) a := by
  rw [restrictionEmbeddingAtRank, MonoidHom.comp_apply, restrictionEmbedding_eq_multiplicationMatrix]
  apply Units.ext
  apply Matrix.ext
  intro i j
  change Algebra.leftMulMatrix (restrictionTowerBasis B B') (a : K) (finCongr ht i) (finCongr ht j) =
    Algebra.leftMulMatrix ((restrictionTowerBasis B B').reindex (finCongr ht).symm) (a : K) i j
  simp only [Algebra.leftMulMatrix_eq_repr_mul, Module.Basis.repr_reindex_apply,
    Module.Basis.reindex_apply, Equiv.symm_symm]

variable {F : Type u} [Field F] [Algebra F D] [Algebra F K] [IsScalarTower F D K]
  {n : ℕ} (b : K ≃ₗ[F] (Fin n → F))

private theorem commutant_lift_multiplicationMatrix (A : Module.Basis (Fin t) D K) (a : Kˣ) :
    let V := Fin n → F
    let : Module D V := b.symm.toAddEquiv.module D
    let : IsScalarTower F D V := b.symm.isScalarTower D
    let bD : V ≃ₗ[D] K := b.symm.toAddEquiv.linearEquiv D
    let C := subfieldCommutant F D n
    let θ := subfieldCommutantEquiv.trans (Matrix.GeneralLinearGroup.toLin' (A.map bD.symm)).symm
    ((θ.symm (multiplicationMatrix A a) : C) : GeneralLinear n F) =
      Matrix.GeneralLinearGroup.toLin.symm (unitsConj b (subfieldUnits F K K a)) := by
  intro V _ _ bD C θ
  let A₀ := A.map bD.symm
  let x := multiplicationMatrix A a
  have hθ : subfieldCommutantEquiv (θ.symm x) = Matrix.GeneralLinearGroup.toLin' A₀ x :=
    subfieldCommutantEquiv.apply_symm_apply _
  apply Matrix.GeneralLinearGroup.toLin.injective
  rw [MulEquiv.apply_symm_apply]
  apply Units.ext
  apply LinearMap.ext
  intro v
  change subfieldLinearMap (θ.symm x) v = b ((a : K) * b.symm v)
  have hv := congrArg (fun u : (Module.End D V)ˣ => u.val v) hθ
  change subfieldLinearMap (θ.symm x) v = (Matrix.GeneralLinearGroup.toLin' A₀ x).toLinearEquiv v at hv
  rw [hv, Matrix.GeneralLinearGroup.toLin'_apply]
  change Fintype.linearCombination D A₀
    ((Algebra.leftMulMatrix A (a : K)).mulVec (A₀.repr v)) = bD.symm ((a : K) * bD v)
  have hrepr : (⇑(A₀.repr v) : Fin t → D) = ⇑(A.repr (bD v)) := rfl
  rw [hrepr, Algebra.leftMulMatrix_mulVec_repr, Fintype.linearCombination_apply,
    ← Module.Basis.equivFun_symm_apply]
  apply A₀.equivFun.injective
  rw [LinearEquiv.apply_symm_apply]
  change (⇑(A.repr ((a : K) * bD v)) : Fin t → D) =
    ⇑(A.repr ((bD.symm).symm (bD.symm ((a : K) * bD v))))
  rw [LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply]

/-- Lifting a lower restriction multiplication matrix through the commutant
chart gives multiplication by the same element in the upper coordinates. -/
def HoweFactorizationRecurrenceCoordinatesStatement : Prop :=
  let V := Fin n → F
  let : Module D V := b.symm.toAddEquiv.module D
  let : IsScalarTower F D V := b.symm.isScalarTower D
  let bD : V ≃ₗ[D] K := b.symm.toAddEquiv.linearEquiv D
  let C := subfieldCommutant F D n
  let B₀ := ((restrictionTowerBasis B B').map bD.symm).reindex (finCongr ht).symm
  let θ := subfieldCommutantEquiv.trans (Matrix.GeneralLinearGroup.toLin' B₀).symm
  ∀ a : Kˣ,
    ((θ.symm (restrictionEmbeddingAtRank B ht (multiplicationMatrix B' a)) : C) : GeneralLinear n F) =
      Matrix.GeneralLinearGroup.toLin.symm (unitsConj b (subfieldUnits F K K a))

set_option maxRecDepth 1536 in
theorem howeFactorizationRecurrenceCoordinates :
    HoweFactorizationRecurrenceCoordinatesStatement.{u,v,w,z} ht B B' b := by
  unfold HoweFactorizationRecurrenceCoordinatesStatement
  intro V _ _ bD C B₀ θ a
  let A := (restrictionTowerBasis B B').reindex (finCongr ht).symm
  have hB : B₀ = A.map bD.symm := by
    have hrepr : B₀.repr = (A.map bD.symm).repr := by
      ext v i
      simp only [B₀, A, Module.Basis.repr_reindex_apply, Module.Basis.map_repr,
        LinearEquiv.trans_apply]
    exact congrArg Module.Basis.ofRepr hrepr
  rw [restrictionEmbeddingAtRank_eq_multiplicationMatrix]
  change (((subfieldCommutantEquiv.trans (Matrix.GeneralLinearGroup.toLin' B₀).symm).symm
    (multiplicationMatrix A a) : C) : GeneralLinear n F) = _
  rw [hB]
  exact commutant_lift_multiplicationMatrix b A a

#check @HoweFactorizationRecurrenceCoordinatesStatement.{u,v,w,z}

end Tower

end Langlands.BaseChange
