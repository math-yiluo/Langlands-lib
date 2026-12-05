import Langlands.BaseChange.CyclicInductionTransfer
import Langlands.BaseChange.RegularSemisimpleOrbit
import Langlands.Representation.Jacquet.SlopeDiscriminant
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.RingTheory.Norm.Transitivity

/-! # The Weyl discriminant of multiplication by a field generator -/

noncomputable section

open Matrix Polynomial Langlands.GeneralLinear Langlands.Jacquet
open scoped IntermediateField

namespace Langlands.BaseChange

universe u v w z

variable {F : Type u} [Field F] {K : Type v} [Field K] [Algebra F K]

/-- The derivative of the minimal polynomial at `a`, divided by the product of the
denominators `a` in its relative root factors. -/
def normalizedMinpolyDerivative [FiniteDimensional F K] (a : K) : K :=
  aeval a (minpoly F a).derivative / a ^ (Module.finrank F K - 1)

/-- Multiplication by a field unit in the given coordinates. -/
def multiplicationMatrix {n : ℕ} (b : Module.Basis (Fin n) F K) (a : Kˣ) :
    GeneralLinear n F :=
  Units.map (Algebra.leftMulMatrix b).toMonoidHom a

/-- In a splitting field, the minimal polynomial of a power-basis generator is the
product of linear factors indexed by field embeddings. -/
theorem map_minpoly_eq_prod_embeddings {L : Type w} [Field L] [Algebra F L]
    [Fintype (K →ₐ[F] L)] (pb : PowerBasis F K) (hsep : IsSeparable F pb.gen)
    (hsplit : ((minpoly F pb.gen).map (algebraMap F L)).Splits) :
    (minpoly F pb.gen).map (algebraMap F L) = ∏ σ : K →ₐ[F] L, (X - C (σ pb.gen)) := by
  classical
  rw [hsplit.eq_prod_roots_of_monic ((minpoly.monic pb.isIntegral_gen).map _)]
  rw [Fintype.prod_equiv pb.liftEquiv' (fun σ => X - C (σ pb.gen))
    (fun x => X - C (x : L)) (fun σ => rfl)]
  rw [Finset.prod_mem_multiset, Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
    Multiset.dedup_eq_self.mpr]
  · exact nodup_roots ((separable_map _).mpr hsep)
  · intro x
    rfl

open scoped Classical in
/-- Under each embedding the normalized derivative is the product of the relative
differences from its image of the generator to all other images. -/
theorem map_normalizedMinpolyDerivative_eq_prod {L : Type w} [Field L] [Algebra F L]
    [FiniteDimensional F K] [Fintype (K →ₐ[F] L)] {a : K} (ha : a ≠ 0)
    (pb : PowerBasis F K) (hgen : pb.gen = a) (hsep : IsSeparable F a)
    (hsplit : ((minpoly F a).map (algebraMap F L)).Splits) (σ : K →ₐ[F] L) :
    σ (normalizedMinpolyDerivative (F := F) a) =
      ∏ τ ∈ Finset.univ.erase σ, (1 - τ a / σ a) := by
  classical
  have hpoly : (minpoly F a).map (algebraMap F L) =
      (∏ τ ∈ Finset.univ.erase σ, (X - C (τ a))) * (X - C (σ a)) := by
    rw [Finset.prod_erase_mul _ _ (Finset.mem_univ σ), ← hgen]
    exact map_minpoly_eq_prod_embeddings pb (hgen ▸ hsep) (hgen ▸ hsplit)
  have hcard : (Finset.univ.erase σ).card = Module.finrank F K - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ σ), Finset.card_univ,
      Fintype.card_eq_nat_card, AlgHom.natCard_of_powerBasis pb (hgen ▸ hsep) (hgen ▸ hsplit),
      pb.finrank]
  have hderiv : σ (aeval a (minpoly F a).derivative) =
      ∏ τ ∈ Finset.univ.erase σ, (σ a - τ a) := by
    rw [← aeval_algHom_apply, aeval_def, ← eval_map, ← derivative_map, hpoly, derivative_mul]
    simp [eval_prod]
  rw [normalizedMinpolyDerivative, map_div₀, map_pow, hderiv, ← hcard,
    ← Finset.prod_const, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun τ _ => ?_
  rw [sub_div, div_self (map_ne_zero σ |>.mpr ha)]

private theorem charpoly_multiplicationMatrix [FiniteDimensional F K]
    {n : ℕ} (b : Module.Basis (Fin n) F K)
    (a : Kˣ) (pb : PowerBasis F K) (hgen : pb.gen = (a : K)) :
    (multiplicationMatrix b a).val.charpoly = minpoly F (a : K) := by
  change (Algebra.leftMulMatrix b (a : K)).charpoly = _
  rw [← hgen, Algebra.leftMulMatrix_apply, LinearMap.charpoly_toMatrix,
    ← LinearMap.charpoly_toMatrix _ pb.basis]
  exact charpoly_leftMulMatrix pb

/-- The Weyl discriminant of multiplication by a separable primitive element is the
field norm of the normalized derivative. -/
theorem weylDiscriminant_multiplicationMatrix [FiniteDimensional F K] [Algebra.IsSeparable F K]
    {n : ℕ} (b : Module.Basis (Fin n) F K) (a : Kˣ) (ha : F⟮(a : K)⟯ = ⊤) :
    weylDiscriminant (multiplicationMatrix b a) =
      Algebra.norm F (normalizedMinpolyDerivative (F := F) (a : K)) := by
  classical
  let L := AlgebraicClosure F
  let pb := PowerBasis.ofAdjoinSimpleEqTop (Algebra.IsSeparable.isIntegral F (a : K)) ha
  have hgen : pb.gen = (a : K) := PowerBasis.ofAdjoinSimpleEqTop_gen _ _
  have hsep := Algebra.IsSeparable.isSeparable F (a : K)
  have hsplit : ((minpoly F (a : K)).map (algebraMap F L)).Splits := IsAlgClosed.splits _
  have hcard : Fintype.card (K →ₐ[F] L) = n := by
    rw [Fintype.card_eq_nat_card, AlgHom.natCard_of_powerBasis pb (hgen ▸ hsep) (hgen ▸ hsplit),
      ← pb.finrank, Module.finrank_eq_card_basis b, Fintype.card_fin]
  let e : Fin n ≃ (K →ₐ[F] L) := (Fintype.equivFinOfCardEq hcard).symm
  let d : Fin n → Lˣ := fun i => Units.map (e i).toMonoidHom a
  let g := multiplicationMatrix b a
  have hg : (g.val.map (algebraMap F L)).charpoly =
      (minpoly F (a : K)).map (algebraMap F L) := by
    rw [Matrix.charpoly_map, charpoly_multiplicationMatrix b a pb hgen]
  have hd : (Matrix.diagonal (fun i => (d i : L))).charpoly =
      (g.val.map (algebraMap F L)).charpoly := by
    rw [hg, Matrix.charpoly_diagonal]
    change (∏ i, (X - C (e i (a : K)))) = _
    rw [e.prod_comp (fun σ => X - C (σ (a : K))), ← hgen]
    exact (map_minpoly_eq_prod_embeddings pb (hgen ▸ hsep) (hgen ▸ hsplit)).symm
  have hgsep : (g.val.map (algebraMap F L)).charpoly.Separable := by
    rw [hg]
    exact (separable_map (algebraMap F L)).mpr hsep
  obtain ⟨q, hq⟩ := exists_matrix_conj_of_charpoly_eq_of_separable _ _ hgsep hd
  have hconj : q⁻¹⁻¹ * Matrix.GeneralLinearGroup.map (algebraMap F L) g * q⁻¹ =
      Iwasawa.diagonalUnits d := by
    rw [inv_inv]
    exact Units.ext hq
  apply (algebraMap F L).injective
  rw [map_weylDiscriminant_eq_prod_of_conj _ _ _ _ hconj,
    Algebra.norm_eq_prod_embeddings F L, prod_offDiag_eq_prod_prod, Finset.prod_comm,
    ← e.prod_comp (fun σ => σ (normalizedMinpolyDerivative (F := F) (a : K)))]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_normalizedMinpolyDerivative_eq_prod a.ne_zero pb hgen hsep hsplit]
  have herase : Finset.univ.erase (e j) = Finset.univ.filter (fun τ => τ ≠ e j) := by
    ext τ
    simp
  rw [herase, Finset.prod_filter,
    ← e.prod_comp (fun τ => if τ ≠ e j then 1 - τ (a : K) / e j (a : K) else 1)]
  refine Finset.prod_congr rfl fun i _ => ?_
  change (if i = j then 1 else 1 - e i (a : K) / e j (a : K)) =
    (if e i ≠ e j then 1 - e i (a : K) / e j (a : K) else 1)
  simp only [ne_eq, e.injective.eq_iff]
  by_cases h : i = j <;> simp [h]

variable {E : Type z} [Field E] [Algebra F E] [Algebra E K] [IsScalarTower F E K]

private def multiplicationTowerBasis {d m : ℕ} (b : Module.Basis (Fin d) F E)
    (c : Module.Basis (Fin m) E K) : Module.Basis (Fin (m * d)) F K :=
  (b.smulTower c).reindex (Equiv.prodComm _ _ |>.trans finProdFinEquiv)

private theorem restrictionEmbedding_multiplicationMatrix {d m : ℕ} (b : Module.Basis (Fin d) F E)
    (c : Module.Basis (Fin m) E K) (a : Kˣ) :
    restrictionEmbedding b m (multiplicationMatrix c a) =
      multiplicationMatrix (multiplicationTowerBasis b c) a := by
  apply Units.ext
  ext i j
  obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨j, l⟩, rfl⟩ := finProdFinEquiv.surjective j
  rw [restrictionEmbedding_finProd]
  change Algebra.leftMulMatrix b (Algebra.leftMulMatrix c (a : K) i j) k l =
    Algebra.leftMulMatrix (multiplicationTowerBasis b c) (a : K)
      (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l))
  simp only [multiplicationTowerBasis, Algebra.leftMulMatrix_eq_repr_mul, Module.Basis.repr_reindex,
    Module.Basis.reindex_apply, Finsupp.equivMapDomain_apply, Equiv.symm_trans_apply,
    Equiv.symm_apply_apply, Equiv.prodComm_symm, Equiv.prodComm_apply]
  change _ = (b.smulTower c).repr ((a : K) * (b.smulTower c) (l, j)) (k, i)
  simpa only [Algebra.leftMulMatrix_eq_repr_mul] using
    (Algebra.smulTower_leftMulMatrix b c (a : K) (k, i) (l, j)).symm

/-- For multiplication by a primitive element, the positive transfer factor is the
square root of the base absolute value of the norm of the quotient of the two
normalized minimal-polynomial derivatives. -/
theorem inductionTransferFactorOne_multiplicationMatrix
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [FiniteDimensional F K] [FiniteDimensional E K]
    [Algebra.IsSeparable F K] [Algebra.IsSeparable E K]
    {d m : ℕ} (b : Module.Basis (Fin d) F E) (c : Module.Basis (Fin m) E K)
    (a : Kˣ) (ha : F⟮(a : K)⟯ = ⊤) (haE : E⟮(a : K)⟯ = ⊤) :
    inductionTransferFactorOne b (multiplicationMatrix c a) =
      Real.sqrt (LocalField.residueNormalizedAbsoluteValue F
        (Algebra.norm F (normalizedMinpolyDerivative (F := F) (a : K) /
          normalizedMinpolyDerivative (F := E) (a : K)))) := by
  let : FiniteDimensional F E := Module.Finite.of_basis b
  rw [inductionTransferFactorOne, restrictionEmbedding_multiplicationMatrix,
    weylDiscriminant_multiplicationMatrix _ _ ha, weylDiscriminant_multiplicationMatrix _ _ haE,
    Algebra.norm_norm]
  simp only [div_eq_mul_inv, map_mul, Algebra.norm_inv, map_inv₀]
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, Real.sqrt_div (AbsoluteValue.nonneg _ _)]

/-- The positive transfer factor on an elliptic torus presented by multiplication in a
separable field extension. -/
def CyclicInductionMultiplicationDiscriminantStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (E : Type z) [Field E] [Algebra F E]
    (K : Type v) [Field K] [Algebra F K] [Algebra E K] [IsScalarTower F E K]
    [FiniteDimensional F K] [FiniteDimensional E K]
    [Algebra.IsSeparable F K] [Algebra.IsSeparable E K]
    (d m : ℕ) (b : Module.Basis (Fin d) F E) (c : Module.Basis (Fin m) E K)
    (a : Kˣ), F⟮(a : K)⟯ = ⊤ → E⟮(a : K)⟯ = ⊤ →
    inductionTransferFactorOne b (multiplicationMatrix c a) =
      Real.sqrt (LocalField.residueNormalizedAbsoluteValue F
        (Algebra.norm F (normalizedMinpolyDerivative (F := F) (a : K) /
          normalizedMinpolyDerivative (F := E) (a : K))))

theorem cyclicInductionMultiplicationDiscriminant :
    CyclicInductionMultiplicationDiscriminantStatement.{u, v, z} := by
  intro F _ _ _ _ E _ _ K _ _ _ _ _ _ _ _ d m b c a ha haE
  exact inductionTransferFactorOne_multiplicationMatrix b c a ha haE

end Langlands.BaseChange
