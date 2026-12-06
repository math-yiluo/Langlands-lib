import Langlands.BaseChange.CyclicInductionMultiplicationDiscriminant

/-! # Restriction coordinates for multiplication in a tower -/

noncomputable section

namespace Langlands.BaseChange

open ValuativeRel
open scoped Matrix

universe u v w

variable {F : Type u} [Field F] {M : Type v} [Field M] {K : Type w} [Field K]
  [Algebra F M] [Algebra M K] [Algebra F K] [IsScalarTower F M K]
  {r m : ℕ}

/-- The tower basis in the order used by the restriction embedding. -/
def restrictionTowerBasis (b : Module.Basis (Fin r) F M) (c : Module.Basis (Fin m) M K) :
    Module.Basis (Fin (m * r)) F K :=
  (b.smulTower' c).reindex finProdFinEquiv

private theorem towerBasis_repr (b : Module.Basis (Fin r) F M) (c : Module.Basis (Fin m) M K)
    (x : K) (i : Fin m) (j : Fin r) :
    (restrictionTowerBasis b c).repr x (finProdFinEquiv (i, j)) = b.repr (c.repr x i) j := by
  rw [restrictionTowerBasis, Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply,
    Module.Basis.smulTower'_repr_mk]

/-- The restriction of multiplication is multiplication in the tower basis. -/
theorem restrictionEmbedding_eq_multiplicationMatrix
    (b : Module.Basis (Fin r) F M) (c : Module.Basis (Fin m) M K) (a : Kˣ) :
    restrictionEmbedding b m (multiplicationMatrix c a) =
      multiplicationMatrix (restrictionTowerBasis b c) a := by
  apply Units.ext
  ext i j
  obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨j, l⟩, rfl⟩ := finProdFinEquiv.surjective j
  rw [restrictionEmbedding_finProd]
  change Algebra.leftMulMatrix b (Algebra.leftMulMatrix c (a : K) i j) k l =
    Algebra.leftMulMatrix (restrictionTowerBasis b c) (a : K)
      (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l))
  rw [Algebra.leftMulMatrix_eq_repr_mul (restrictionTowerBasis b c), towerBasis_repr]
  rw [restrictionTowerBasis, Module.Basis.reindex_apply, Equiv.symm_apply_apply]
  rw [← Module.Basis.smulTower'_repr_mk, Module.Basis.smulTower', Module.Basis.repr_reindex_apply]
  simpa only [Module.Basis.reindex_apply, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap]
    using (Algebra.smulTower_leftMulMatrix b c (a : K) (k, i) (l, j)).symm.trans
      (Algebra.leftMulMatrix_eq_repr_mul (b.smulTower c) (a : K) (k, i) (l, j))

private def integralChangeMatrix [ValuativeRel F] [ValuativeRel K]
    {n : ℕ} (b c : Module.Basis (Fin n) F K)
    (hb : ∀ x : K, x ∈ 𝒪[K] ↔ ∀ i, b.repr x i ∈ 𝒪[F])
    (hc : ∀ x : K, x ∈ 𝒪[K] ↔ ∀ i, c.repr x i ∈ 𝒪[F]) :
    Matrix (Fin n) (Fin n) 𝒪[F] :=
  fun i j => ⟨b.toMatrix c i j, (hb _).mp ((hc _).mpr fun k => by
    by_cases h : j = k <;> simp [Module.Basis.repr_self, h]) i⟩

/-- The tower of two integral bases is integral in restriction coordinates. -/
theorem restrictionTowerBasis_isIntegral [ValuativeRel F] [ValuativeRel M] [ValuativeRel K]
    (b : Module.Basis (Fin r) F M) (c : Module.Basis (Fin m) M K)
    (hb : ∀ x : M, x ∈ 𝒪[M] ↔ ∀ i, b.repr x i ∈ 𝒪[F])
    (hc : ∀ x : K, x ∈ 𝒪[K] ↔ ∀ i, c.repr x i ∈ 𝒪[M]) (x : K) :
    x ∈ 𝒪[K] ↔ ∀ i, (restrictionTowerBasis b c).repr x i ∈ 𝒪[F] := by
  rw [hc]
  constructor
  · intro hx i
    obtain ⟨⟨j, k⟩, rfl⟩ := finProdFinEquiv.surjective i
    rw [towerBasis_repr]
    exact (hb _).mp (hx j) k
  · intro hx i
    apply (hb _).mpr
    intro j
    simpa only [towerBasis_repr] using hx (finProdFinEquiv (i, j))

/-- The coordinate change between two integral bases and its inverse are integral. -/
theorem exists_integralChangeOfBasis [ValuativeRel F] [ValuativeRel K] {n : ℕ}
    (B B₀ : Module.Basis (Fin n) F K)
    (hB : ∀ x : K, x ∈ 𝒪[K] ↔ ∀ i, B.repr x i ∈ 𝒪[F])
    (hB₀ : ∀ x : K, x ∈ 𝒪[K] ↔ ∀ i, B₀.repr x i ∈ 𝒪[F]) :
    ∃ k : GL (Fin n) 𝒪[F],
      (Matrix.GeneralLinearGroup.map (𝒪[F]).subtype k).val = B.toMatrix B₀ := by
  let P := integralChangeMatrix B B₀ hB hB₀
  let Q := integralChangeMatrix B₀ B hB₀ hB
  let ι := (𝒪[F]).subtype.mapMatrix (m := Fin n)
  have hι : Function.Injective ι := fun A C h => by
    ext i j
    exact congrArg (fun x : Matrix _ _ F => x i j) h
  exact ⟨⟨P, Q, hι (by rw [map_mul, map_one]; exact B.toMatrix_mul_toMatrix_flip B₀),
    hι (by rw [map_mul, map_one]; exact B₀.toMatrix_mul_toMatrix_flip B)⟩, rfl⟩

/-- Conjugation by the coordinate change preserves the underlying linear map. -/
theorem toLin_conj_of_basisChange {V : Type*} [AddCommGroup V] [Module F V] {n : ℕ}
    (B B₀ : Module.Basis (Fin n) F V) {g z : GL (Fin n) F}
    (hg : g.val = B.toMatrix B₀) :
    Matrix.toLin B B (g * z * g⁻¹).val = Matrix.toLin B₀ B₀ z.val := by
  have hg' : Matrix.toLin B₀ B g.val = LinearMap.id := by
    rw [hg, Module.Basis.toLin_toMatrix]
  have hi := congrArg (fun x : GL (Fin n) F => Matrix.toLin B B x.val) (mul_inv_cancel g)
  simp only [Units.val_mul, Units.val_one, Matrix.toLin_mul B B₀ B,
    hg', Matrix.toLin_one, LinearMap.id_comp] at hi
  rw [Units.val_mul, Units.val_mul, Matrix.toLin_mul B B₀ B,
    Matrix.toLin_mul B₀ B₀ B, hg', hi, LinearMap.id_comp, LinearMap.comp_id]

/-- In a tower of valued fields with integral bases, a single integral change of
basis relates the matrices of multiplication over `F` to the restriction of the
matrices of multiplication over `M`. -/
def IntegralRestrictionMultiplicationStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] {M : Type v} [Field M] [ValuativeRel M]
    {K : Type w} [Field K] [ValuativeRel K]
    [Algebra F M] [Algebra M K] [Algebra F K] [IsScalarTower F M K]
    {r m : ℕ} (b : Module.Basis (Fin r) F M) (c : Module.Basis (Fin m) M K)
    (b₀ : Module.Basis (Fin (m * r)) F K),
    (∀ x : M, x ∈ 𝒪[M] ↔ ∀ i, b.repr x i ∈ 𝒪[F]) →
    (∀ x : K, x ∈ 𝒪[K] ↔ ∀ i, c.repr x i ∈ 𝒪[M]) →
    (∀ x : K, x ∈ 𝒪[K] ↔ ∀ i, b₀.repr x i ∈ 𝒪[F]) →
    ∃ k : GL (Fin (m * r)) 𝒪[F], ∀ a : Kˣ,
      let g := Matrix.GeneralLinearGroup.map (𝒪[F]).subtype k
      restrictionEmbedding b m (multiplicationMatrix c a) = g * multiplicationMatrix b₀ a * g⁻¹

/-- Proof of `IntegralRestrictionMultiplicationStatement`. -/
theorem integralRestrictionMultiplication : IntegralRestrictionMultiplicationStatement.{u, v, w} := by
  classical
  intro F _ _ M _ _ K _ _ _ _ _ _ r m b c b₀ hb hc hb₀
  let B := restrictionTowerBasis b c
  obtain ⟨k, hk⟩ := exists_integralChangeOfBasis B b₀ (restrictionTowerBasis_isIntegral b c hb hc) hb₀
  refine ⟨k, fun a => ?_⟩
  rw [restrictionEmbedding_eq_multiplicationMatrix]
  apply Units.ext
  apply (Matrix.toLin B B).injective
  rw [toLin_conj_of_basisChange B b₀ hk]
  change Matrix.toLin B B (Algebra.leftMulMatrix B (a : K)) =
    Matrix.toLin b₀ b₀ (Algebra.leftMulMatrix b₀ (a : K))
  simp only [Algebra.leftMulMatrix_apply, Matrix.toLin_toMatrix]

end Langlands.BaseChange
