import Langlands.BaseChange.CyclicInductionMultiplicationDiscriminant

/-! # Resultants for multiplication by field generators -/

noncomputable section

open Polynomial IntermediateField
open scoped IntermediateField

namespace Langlands.BaseChange

universe u v w z

section Norm

variable {E : Type v} [Field E] {K : Type w} [Field K] [Algebra E K]
  [FiniteDimensional E K] [Algebra.IsSeparable E K]

private theorem resultant_minpoly_eq_norm_aeval (pb : PowerBasis E K) (q : E[X]) :
    (minpoly E pb.gen).resultant q = Algebra.norm E (aeval pb.gen q) := by
  classical
  let L := AlgebraicClosure E
  let p := minpoly E pb.gen
  have hp : p.map (algebraMap E L) = ∏ τ : K →ₐ[E] L, (X - C (τ pb.gen)) :=
    map_minpoly_eq_prod_embeddings pb (Algebra.IsSeparable.isSeparable E pb.gen) (IsAlgClosed.splits _)
  have hdeg : p.natDegree = (p.map (algebraMap E L)).natDegree := (natDegree_map _).symm
  apply (algebraMap E L).injective
  change algebraMap E L (p.resultant q) = _
  rw [← resultant_map_map, Algebra.norm_eq_prod_embeddings E L, hdeg, hp,
    resultant_prod_left _ _ _ _ (by simp) natDegree_map_le]
  refine Finset.prod_congr rfl fun τ _ => ?_
  rw [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ natDegree_map_le,
    ← aeval_algHom_apply, aeval_def, ← eval_map]

variable {F : Type u} [Field F] [Algebra F E]

/-- The resultant for a field generator and its coefficient conjugate is the norm
of the conjugated minimal polynomial evaluated at the generator. -/
theorem charpolyResultant_multiplicationMatrix {m : ℕ} (b : Module.Basis (Fin m) E K)
    (σ : E ≃ₐ[F] E) (a : Kˣ) (ha : E⟮(a : K)⟯ = ⊤) :
    charpolyResultant (multiplicationMatrix b a) (entrywiseAut σ m (multiplicationMatrix b a)) =
      Algebra.norm E (aeval (a : K) ((minpoly E (a : K)).map σ.toRingHom)) := by
  let pb := PowerBasis.ofAdjoinSimpleEqTop (Algebra.IsSeparable.isIntegral E (a : K)) ha
  have hgen : pb.gen = (a : K) := PowerBasis.ofAdjoinSimpleEqTop_gen _ _
  have hchar : (multiplicationMatrix b a).val.charpoly = minpoly E (a : K) := by
    change (Algebra.leftMulMatrix b (a : K)).charpoly = _
    rw [← hgen, Algebra.leftMulMatrix_apply, LinearMap.charpoly_toMatrix,
      ← LinearMap.charpoly_toMatrix _ pb.basis]
    exact charpoly_leftMulMatrix pb
  change (multiplicationMatrix b a).val.charpoly.resultant
    ((multiplicationMatrix b a).val.map σ.toRingHom).charpoly = _
  rw [Matrix.charpoly_map, hchar, ← hgen, resultant_minpoly_eq_norm_aeval]

end Norm

section Roots

variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E]
  {K : Type w} [Field K] [Algebra F K] [Algebra E K] [IsScalarTower F E K]
  [FiniteDimensional F K] {L : Type z} [Field L] [Algebra F L]

open scoped Classical in
/-- The `F`-embeddings of `K` whose restriction to `E` is the specified embedding. -/
def embeddingsExtending (θ : E →ₐ[F] L) : Finset (K →ₐ[F] L) :=
  Finset.univ.filter fun τ => ∀ x : E, τ (algebraMap E K x) = θ x

omit [IsScalarTower F E K] in
@[simp] theorem mem_embeddingsExtending {θ : E →ₐ[F] L} {τ : K →ₐ[F] L} :
    τ ∈ embeddingsExtending θ ↔ ∀ x : E, τ (algebraMap E K x) = θ x := by
  classical
  simp [embeddingsExtending]

/-- Under a coefficient embedding, the roots of the minimal polynomial of a
separable generator are indexed by the extensions of that embedding. -/
theorem map_minpoly_eq_prod_embeddingsExtending (θ : E →ₐ[F] L)
    (a : K) (ha : E⟮a⟯ = ⊤) (hsep : IsSeparable E a)
    (hsplit : ((minpoly E a).map θ.toRingHom).Splits) :
    (minpoly E a).map θ.toRingHom =
      ∏ τ ∈ embeddingsExtending θ, (X - C (τ a)) := by
  classical
  let : Algebra E L := θ.toRingHom.toAlgebra
  let : IsScalarTower F E L := IsScalarTower.of_algebraMap_eq fun x => (θ.commutes x).symm
  let pb := PowerBasis.ofAdjoinSimpleEqTop hsep.isIntegral ha
  let : Fintype (K →ₐ[E] L) := PowerBasis.AlgHom.fintype pb
  have hgen : pb.gen = a := PowerBasis.ofAdjoinSimpleEqTop_gen _ _
  have hpoly : (minpoly E a).map θ.toRingHom = ∏ τ : K →ₐ[E] L, (X - C (τ a)) := by
    change (minpoly E a).map (algebraMap E L) = _
    rw [← hgen]
    exact map_minpoly_eq_prod_embeddings pb (hgen ▸ hsep) (hgen ▸ hsplit)
  rw [hpoly]
  refine Finset.prod_bij (fun τ _ => τ.restrictScalars F) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro τ _
    exact mem_embeddingsExtending.mpr τ.commutes
  · intro τ _ η _ h
    exact AlgHom.ext fun x => DFunLike.congr_fun h x
  · intro τ hτ
    let η : K →ₐ[E] L := { τ.toRingHom with commutes' := mem_embeddingsExtending.mp hτ }
    exact ⟨η, Finset.mem_univ _, rfl⟩

/-- The extension set has one embedding for each root of the separable minimal polynomial. -/
theorem card_embeddingsExtending (θ : E →ₐ[F] L) (a : K) (ha : E⟮a⟯ = ⊤)
    (hsep : IsSeparable E a) (hsplit : ((minpoly E a).map θ.toRingHom).Splits) :
    (embeddingsExtending (K := K) θ).card = Module.finrank E K := by
  have h := congrArg natDegree (map_minpoly_eq_prod_embeddingsExtending θ a ha hsep hsplit)
  rw [natDegree_map, natDegree_finsetProd_X_sub_C_eq_card] at h
  let pb := PowerBasis.ofAdjoinSimpleEqTop hsep.isIntegral ha
  have hgen : pb.gen = a := PowerBasis.ofAdjoinSimpleEqTop_gen _ _
  rw [← h, ← hgen, pb.natDegree_minpoly, pb.finrank]

/-- Evaluating the conjugated minimal polynomial gives the product of differences
with the images under all extensions of the coefficient automorphism. -/
theorem map_aeval_conjugated_minpoly [Algebra K L] [Algebra E L] [IsScalarTower F E L]
    [IsScalarTower E K L] (σ : E ≃ₐ[F] E) (x a : K) (ha : E⟮a⟯ = ⊤)
    (hsep : IsSeparable E a)
    (hsplit : ((minpoly E a).map ((algebraMap E L).comp σ.toRingHom)).Splits) :
    algebraMap K L (aeval x ((minpoly E a).map σ.toRingHom)) =
      ∏ τ ∈ embeddingsExtending ((IsScalarTower.toAlgHom F E L).comp σ.toAlgHom),
        (algebraMap K L x - τ a) := by
  let θ := (IsScalarTower.toAlgHom F E L).comp σ.toAlgHom
  let ι := IsScalarTower.toAlgHom E K L
  change ι (aeval x ((minpoly E a).map σ.toRingHom)) =
    ∏ τ ∈ embeddingsExtending θ, (ι x - τ a)
  rw [← aeval_algHom_apply, ← eval_map_algebraMap, Polynomial.map_map]
  change ((minpoly E a).map θ.toRingHom).eval (ι x) = _
  rw [map_minpoly_eq_prod_embeddingsExtending θ a ha hsep hsplit, eval_prod]
  simp

end Roots

/-- Over a separable field tower, the order-two resultant calculation uses the norm
formula for multiplication by a field generator and an automorphism of the coefficient field. -/
def CyclicInductionMultiplicationResultantStatement : Prop :=
  ∀ (F : Type u) [Field F] (E : Type v) [Field E] [Algebra F E]
    (K : Type w) [Field K] [Algebra E K] [FiniteDimensional E K] [Algebra.IsSeparable E K]
    (m : ℕ) (b : Module.Basis (Fin m) E K) (σ : E ≃ₐ[F] E) (a : Kˣ),
    E⟮(a : K)⟯ = ⊤ →
    charpolyResultant (multiplicationMatrix b a) (entrywiseAut σ m (multiplicationMatrix b a)) =
      Algebra.norm E (aeval (a : K) ((minpoly E (a : K)).map σ.toRingHom))

/-- Proof of `CyclicInductionMultiplicationResultantStatement`. -/
theorem cyclicInductionMultiplicationResultant : CyclicInductionMultiplicationResultantStatement.{u, v, w} :=
  fun _ _ _ _ _ _ _ _ _ _ _ b σ a ha => charpolyResultant_multiplicationMatrix b σ a ha

end Langlands.BaseChange
