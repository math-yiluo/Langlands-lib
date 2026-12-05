import Langlands.BaseChange.CyclicInductionMultiplicationDiscriminant
import Langlands.BaseChange.HoweFactorizationRootDifferences
import Langlands.BaseChange.TwistedLocalDescent.DiscriminantWeight

/-! # The positive transfer factor under tame Howe factorization -/

noncomputable section

open IsLocalRing ValuativeRel Langlands.BushnellKutzko IntermediateField
open scoped IntermediateField NNReal

namespace Langlands.BaseChange

universe u v w

variable {F : Type u} [Field F] {K : Type v} [Field K] [Algebra F K]
  [FiniteDimensional F K] [Algebra.IsSeparable F K]
  {L : Type w} [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L]

local notation "ι" => IsScalarTower.toAlgHom F K L

private def agreementField (τ : K →ₐ[F] L) : IntermediateField F K :=
  (τ.toRingHom.eqLocusField (algebraMap K L)).toIntermediateField fun x => by
    change τ (algebraMap F K x) = algebraMap K L (algebraMap F K x)
    rw [τ.commutes, ← IsScalarTower.algebraMap_apply]

omit [FiniteDimensional F K] [Algebra.IsSeparable F K] in
private theorem agreementField_inclusion : agreementField (ι : K →ₐ[F] L) = ⊤ := by
  ext x
  change algebraMap K L x = algebraMap K L x ↔ x ∈ (⊤ : IntermediateField F K)
  simp

omit [Algebra F K] [FiniteDimensional F K] [Algebra.IsSeparable F K] [IsScalarTower F K L] in
private theorem splits_minpoly [Normal F L] (A : Type*) [Field A]
    [Algebra F A] [Algebra A K] [Algebra A L] [IsScalarTower F A L] [IsScalarTower A K L] (a : K) :
    ((minpoly A a).map (algebraMap A L)).Splits := by
  have : Normal A L := Normal.tower_top_of_normal F A L
  rw [← minpoly.algebraMap_eq (algebraMap K L).injective a]
  exact Normal.splits inferInstance _

omit [FiniteDimensional F K] [Algebra.IsSeparable F K] in
private theorem adjoin_eq_top_of_mem_generator (A : IntermediateField F K) {a b : K}
    (ha : F⟮a⟯ = ⊤) (hab : a ∈ A⟮b⟯) : A⟮b⟯ = ⊤ := by
  apply IntermediateField.restrictScalars_injective F
  have h : F⟮a⟯ ≤ A⟮b⟯.restrictScalars F := IntermediateField.adjoin_simple_le_iff.mpr hab
  rw [ha] at h
  exact top_unique h

omit [FiniteDimensional F K] [Algebra.IsSeparable F K] in
private theorem primitive_over_intermediateField (A : IntermediateField F K) {a : K}
    (ha : F⟮a⟯ = ⊤) : A⟮a⟯ = ⊤ :=
  adjoin_eq_top_of_mem_generator A ha (IntermediateField.mem_adjoin_simple_self A a)

omit [FiniteDimensional F K] [Algebra.IsSeparable F K] in
private theorem residual_adjoin_eq_top (A : IntermediateField F K) {γ δ y : K}
    (ha : F⟮γ⟯ = ⊤) (hγ : γ = δ * y) (hδ : δ ∈ A) : A⟮y⟯ = ⊤ := by
  apply adjoin_eq_top_of_mem_generator A ha
  rw [hγ]
  exact mul_mem (A⟮y⟯.algebraMap_mem ⟨δ, hδ⟩) (IntermediateField.mem_adjoin_simple_self A y)

private theorem normalizedDerivative_ne_zero (A : Type*) [Field A] [Algebra A K]
    [FiniteDimensional A K] (a : Kˣ) (hsep : IsSeparable A (a : K)) :
    normalizedMinpolyDerivative (F := A) (a : K) ≠ 0 :=
  div_ne_zero (hsep.aeval_derivative_ne_zero (minpoly.aeval _ _)) (pow_ne_zero _ a.ne_zero)

open scoped Classical in
private theorem normalizedDerivative_base_product [Normal F L] (a : Kˣ)
    (ha : F⟮(a : K)⟯ = ⊤) :
    algebraMap K L (normalizedMinpolyDerivative (F := F) (a : K)) =
      ∏ τ ∈ Finset.univ.erase (ι : K →ₐ[F] L), (1 - τ (a : K) / algebraMap K L (a : K)) := by
  let pb := PowerBasis.ofAdjoinSimpleEqTop (Algebra.IsSeparable.isIntegral F (a : K)) ha
  exact map_normalizedMinpolyDerivative_eq_prod a.ne_zero pb
    (PowerBasis.ofAdjoinSimpleEqTop_gen _ _) (Algebra.IsSeparable.isSeparable F (a : K))
    (splits_minpoly (F := F) F (a : K)) ι

open scoped Classical in
private theorem normalizedDerivative_subfield_product [Normal F L] (A : IntermediateField F K)
    (a : Kˣ) (ha : A⟮(a : K)⟯ = ⊤) :
    algebraMap K L (normalizedMinpolyDerivative (F := A) (a : K)) =
      ∏ τ ∈ (Finset.univ.erase (ι : K →ₐ[F] L)).filter (fun τ => A ≤ agreementField τ),
        (1 - τ (a : K) / algebraMap K L (a : K)) := by
  classical
  let e := IsScalarTower.toAlgHom A K L
  let pb := PowerBasis.ofAdjoinSimpleEqTop (Algebra.IsIntegral.isIntegral (R := A) (a : K)) ha
  have hsep : IsSeparable A (a : K) := (Algebra.IsSeparable.isSeparable F (a : K)).tower_top A
  rw [show algebraMap K L (normalizedMinpolyDerivative (F := A) (a : K)) =
      e (normalizedMinpolyDerivative (F := A) (a : K)) from rfl,
    map_normalizedMinpolyDerivative_eq_prod a.ne_zero pb (PowerBasis.ofAdjoinSimpleEqTop_gen _ _)
      hsep (splits_minpoly (F := F) A (a : K)) e]
  refine Finset.prod_bij (fun τ _ => τ.restrictScalars F) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hτ ⊢
    refine ⟨fun h => hτ (AlgHom.ext (fun x => DFunLike.congr_fun h x)), ?_⟩
    intro x hx
    exact τ.commutes ⟨x, hx⟩
  · intro τ _ σ _ h
    exact AlgHom.ext (fun x => DFunLike.congr_fun h x)
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hτ
    let τ' : K →ₐ[A] L :=
      { τ.toRingHom with commutes' := fun x => hτ.2 x.2 }
    exact ⟨τ', Finset.mem_erase.mpr ⟨fun h => hτ.1 (AlgHom.ext
      (fun x => DFunLike.congr_fun h x)), Finset.mem_univ _⟩, rfl⟩

omit [FiniteDimensional F K] [Algebra.IsSeparable F K] [IsScalarTower F K L] in
private theorem quotient_of_products {S T : Finset (K →ₐ[F] L)} (hST : T ⊆ S)
    {x y : K} (hy : y ≠ 0) {f : (K →ₐ[F] L) → L}
    (hx : algebraMap K L x = ∏ τ ∈ S, f τ) (hyprod : algebraMap K L y = ∏ τ ∈ T, f τ) :
    letI := Classical.decEq (K →ₐ[F] L)
    algebraMap K L (x / y) = ∏ τ ∈ S \ T, f τ := by
  classical
  rw [map_div₀, hx, ← Finset.prod_sdiff (f := f) hST, ← hyprod,
    mul_div_cancel_right₀ _ (map_ne_zero (algebraMap K L) |>.mpr hy)]

open scoped Classical in
private theorem quotient_base_product [Normal F L] (E : IntermediateField F K)
    (a : Kˣ) (ha : F⟮(a : K)⟯ = ⊤) :
    algebraMap K L (normalizedMinpolyDerivative (F := F) (a : K) /
      normalizedMinpolyDerivative (F := E) (a : K)) =
      ∏ τ ∈ Finset.univ.filter (fun τ : K →ₐ[F] L => ¬ E ≤ agreementField τ),
        (1 - τ (a : K) / algebraMap K L (a : K)) := by
  classical
  rw [quotient_of_products (Finset.filter_subset _ _)
    (normalizedDerivative_ne_zero E a ((Algebra.IsSeparable.isSeparable F _).tower_top E))
    (normalizedDerivative_base_product a ha)
    (normalizedDerivative_subfield_product E a (primitive_over_intermediateField E ha))]
  congr 1
  ext τ
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
    true_and]
  by_cases h : τ = (ι : K →ₐ[F] L)
  · subst τ
    simp [agreementField_inclusion]
  · simp [h]

open scoped Classical in
private theorem quotient_subfield_product [Normal F L] (D E : IntermediateField F K)
    (a : Kˣ) (ha : D⟮(a : K)⟯ = ⊤) (haED : (↥(E ⊔ D))⟮(a : K)⟯ = ⊤) :
    algebraMap K L (normalizedMinpolyDerivative (F := D) (a : K) /
      normalizedMinpolyDerivative (F := ↥(E ⊔ D)) (a : K)) =
      ∏ τ ∈ (Finset.univ.filter (fun τ : K →ₐ[F] L => ¬ E ≤ agreementField τ)).filter
        (fun τ => D ≤ agreementField τ), (1 - τ (a : K) / algebraMap K L (a : K)) := by
  classical
  have hsubset :
      (Finset.univ.erase (ι : K →ₐ[F] L)).filter (fun τ => E ⊔ D ≤ agreementField τ) ⊆
        (Finset.univ.erase (ι : K →ₐ[F] L)).filter (fun τ => D ≤ agreementField τ) := by
    intro τ hτ
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hτ).1,
      le_sup_right.trans (Finset.mem_filter.mp hτ).2⟩
  rw [quotient_of_products hsubset
    (normalizedDerivative_ne_zero ↥(E ⊔ D) a
      ((Algebra.IsSeparable.isSeparable F _).tower_top ↥(E ⊔ D)))
    (normalizedDerivative_subfield_product D a ha)
    (normalizedDerivative_subfield_product (E ⊔ D) a haED)]
  congr 1
  ext τ
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
    true_and, sup_le_iff]
  by_cases h : τ = (ι : K →ₐ[F] L)
  · subst τ
    simp [agreementField_inclusion]
  · simp [h]
    tauto

section LocalFields

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

local instance howeMagnitudeBaseNorm : NontriviallyNormedField F := LocalGalois.localNormedField F
local instance howeMagnitudeBaseComplete : CompleteSpace F := LocalGalois.localNormedField_complete F
local instance howeMagnitudeBaseUltrametric : IsUltrametricDist F :=
  LocalGalois.localNormedField_ultrametric F

private theorem absoluteValue_norm_eq_of_spectralNorm_eq {x y : K}
    (h : spectralNorm F K x = spectralNorm F K y) :
    LocalField.residueNormalizedAbsoluteValue F (Algebra.norm F x) =
      LocalField.residueNormalizedAbsoluteValue F (Algebra.norm F y) := by
  let := LocalField.FiniteExtension.normedField F K
  let := LocalField.FiniteExtension.normedAlgebra F K
  let := LocalField.FiniteExtension.valuativeRel F K
  let := LocalField.FiniteExtension.isLocalField F K
  have : IsModuleTopology F K := isModuleTopologyOfFiniteDimensional
  rw [TwistedLocalDescent.residueNormalizedAbsoluteValue_norm (F := F) (E := K),
    TwistedLocalDescent.residueNormalizedAbsoluteValue_norm (F := F) (E := K)]
  let v := LocalGalois.spectralValuation F K
  let : v.Compatible := Valuation.Compatible.ofValuation v
  have hv : v x = v y := NNReal.eq h
  have hv' := (Valuation.veq_iff_eq (valuation K)).mp ((Valuation.veq_iff_eq v).mpr hv)
  have heq : FML.normalizedMultiplicativeValuation K x = FML.normalizedMultiplicativeValuation K y :=
    congrArg (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K) hv'
  change (↑(WithZeroMulInt.toNNReal _ (FML.normalizedMultiplicativeValuation K x)) : ℝ) =
    ↑(WithZeroMulInt.toNNReal _ (FML.normalizedMultiplicativeValuation K y))
  rw [heq]

/-- In the tame factorization `γ = δ y`, the quotient of normalized derivatives
has the same norm magnitude over `F ⊂ E` for `γ` as over `F(δ) ⊂ E F(δ)` for `y`. -/
theorem normalizedDerivative_norm_eq_of_howeFactorization
    (E : IntermediateField F K) {γ δ : Kˣ} (y : subfieldIntegers F K)
    (hy : y - 1 ∈ subfieldMaximalIdeal F K) (hγ : (γ : K) = (δ : K) * y)
    (ha : F⟮(γ : K)⟯ = ⊤) {N : ℕ} (hN : IsUnit (N : 𝒪[F])) {c : F}
    (hδ : (δ : K) ^ N = algebraMap F K c) :
    let D := F⟮(δ : K)⟯
    LocalField.residueNormalizedAbsoluteValue F (Algebra.norm F
      (normalizedMinpolyDerivative (F := F) (γ : K) /
        normalizedMinpolyDerivative (F := E) (γ : K))) =
    LocalField.residueNormalizedAbsoluteValue F (Algebra.norm F
      (normalizedMinpolyDerivative (F := D) (y : K) /
        normalizedMinpolyDerivative (F := ↥(E ⊔ D)) (y : K))) := by
  classical
  let D := F⟮(δ : K)⟯
  change _ = LocalField.residueNormalizedAbsoluteValue F (Algebra.norm F
    (normalizedMinpolyDerivative (F := D) (y : K) /
      normalizedMinpolyDerivative (F := ↥(E ⊔ D)) (y : K)))
  let M := normalClosure F K (AlgebraicClosure K)
  let i := IsScalarTower.toAlgHom F K M
  let S := Finset.univ.filter (fun τ : K →ₐ[F] M => ¬ E ≤ agreementField τ)
  let := LocalField.FiniteExtension.normedField F M
  have hy0 : (y : K) ≠ 0 := fun h => γ.ne_zero (by rw [hγ, h, mul_zero])
  let yUnit := Units.mk0 (y : K) hy0
  have hδD : (δ : K) ∈ D := IntermediateField.mem_adjoin_simple_self F (δ : K)
  apply absoluteValue_norm_eq_of_spectralNorm_eq
  simp only [spectralNorm.eq_of_tower (K := F) (L := M) (E := K), quotient_base_product E γ ha]
  change spectralNorm F M _ = spectralNorm F M (algebraMap K M
    (normalizedMinpolyDerivative (F := D) (yUnit : K) /
      normalizedMinpolyDerivative (F := ↥(E ⊔ D)) (yUnit : K)))
  rw [quotient_subfield_product D E yUnit (residual_adjoin_eq_top D ha hγ hδD)
    (residual_adjoin_eq_top (E ⊔ D) ha hγ ((le_sup_right : D ≤ E ⊔ D) hδD))]
  change ‖∏ τ ∈ S, (1 - τ (γ : K) / i (γ : K))‖ =
    ‖∏ τ ∈ S.filter (fun τ => D ≤ agreementField τ), (1 - τ (y : K) / i (y : K))‖
  rw [norm_prod, norm_prod]
  conv_rhs => rw [Finset.prod_filter (s := S)]
  refine Finset.prod_congr rfl fun τ _ => ?_
  have hagree : D ≤ agreementField τ ↔ i (δ : K) = τ (δ : K) :=
    IntermediateField.adjoin_simple_le_iff.trans eq_comm
  simp only [hagree, ← neg_sub _ (1 : M), norm_neg]
  rw [hγ]
  have hnorm := norm_relativeRootDifference_of_howeFactorization i τ hy hN hδ
  by_cases h : i (δ : K) = τ (δ : K)
  · simpa only [ite_eq_left h] using hnorm
  · simpa only [ite_eq_right h] using hnorm

/-- The positive transfer factor is preserved by tame Howe factorization in the
towers `F ⊂ E ⊂ K` and `F(δ) ⊂ EF(δ) ⊂ K`, with multiplication in `K` in each tower. -/
def HoweFactorizationTransferMagnitudeStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (K : Type v) [Field K] [Algebra F K] [FiniteDimensional F K] [Algebra.IsSeparable F K]
    (E : IntermediateField F K) (γ δ : Kˣ) (y : (subfieldIntegers F K)ˣ)
    (N : ℕ) (c : F),
    (y : subfieldIntegers F K) - 1 ∈ subfieldMaximalIdeal F K →
    (γ : K) = (δ : K) * ((y : subfieldIntegers F K) : K) →
    F⟮(γ : K)⟯ = ⊤ → IsUnit (N : 𝒪[F]) → (δ : K) ^ N = algebraMap F K c →
    let D := F⟮(δ : K)⟯
    letI := LocalField.FiniteExtension.valuativeRel F D
    letI := LocalField.FiniteExtension.normedField F D
    letI := LocalField.FiniteExtension.isLocalField F D
    letI := (IntermediateField.inclusion (le_sup_right : D ≤ E ⊔ D)).toAlgebra
    ∀ (d m d' m' : ℕ) (b : Module.Basis (Fin d) F E) (k : Module.Basis (Fin m) E K)
      (b' : Module.Basis (Fin d') D ↥(E ⊔ D)) (k' : Module.Basis (Fin m') ↥(E ⊔ D) K),
      inductionTransferFactorOne b (multiplicationMatrix k γ) =
        inductionTransferFactorOne b'
          (multiplicationMatrix k' (Units.map (subfieldIntegers F K).val.toMonoidHom y))

/-- Proof of `HoweFactorizationTransferMagnitudeStatement`. -/
theorem howeFactorizationTransferMagnitude : HoweFactorizationTransferMagnitudeStatement.{u, v} := by
  intro F _ _ _ _ K _ _ _ _ E γ δ y N c hy hγ ha hN hδ D
  let := LocalField.FiniteExtension.valuativeRel F D
  let := LocalField.FiniteExtension.normedField F D
  let := LocalField.FiniteExtension.isLocalField F D
  let := LocalField.FiniteExtension.normedAlgebra F D
  let := (IntermediateField.inclusion (le_sup_right : D ≤ E ⊔ D)).toAlgebra
  have : IsScalarTower D ↥(E ⊔ D) K := IsScalarTower.of_algebraMap_eq' rfl
  have : IsModuleTopology F D := isModuleTopologyOfFiniteDimensional
  intro d m d' m' b k b' k'
  let yK := Units.map (subfieldIntegers F K).val.toMonoidHom y
  change inductionTransferFactorOne b (multiplicationMatrix k γ) =
    inductionTransferFactorOne b' (multiplicationMatrix k' yK)
  have hδD : (δ : K) ∈ D := IntermediateField.mem_adjoin_simple_self F (δ : K)
  have hyD : D⟮(yK : K)⟯ = ⊤ := residual_adjoin_eq_top D ha hγ hδD
  have hyED : (↥(E ⊔ D))⟮(yK : K)⟯ = ⊤ :=
    residual_adjoin_eq_top (E ⊔ D) ha hγ ((le_sup_right : D ≤ E ⊔ D) hδD)
  rw [inductionTransferFactorOne_multiplicationMatrix b k γ ha (primitive_over_intermediateField E ha),
    inductionTransferFactorOne_multiplicationMatrix b' k' yK hyD hyED]
  apply congrArg Real.sqrt
  rw [← TwistedLocalDescent.residueNormalizedAbsoluteValue_norm (F := F) (E := D),
    Algebra.norm_norm (S := D)]
  exact normalizedDerivative_norm_eq_of_howeFactorization E (y : subfieldIntegers F K) hy hγ ha hN hδ

end LocalFields

end Langlands.BaseChange
