import Langlands.BaseChange.HoweFactorizationResultantMagnitude
import Langlands.BaseChange.TwistedLocalDescent.DiscriminantWeight
import Langlands.ClassFieldTheory.Local.NormOrderProof
import Langlands.LocalField.PadicResidueNormalization

/-! # The order of the resultant in a Howe factorization -/

noncomputable section

namespace Langlands.BaseChange

open BushnellKutzko IntermediateField _root_.Polynomial ValuativeRel
open scoped IntermediateField NNReal

universe u v w

section Fields

variable {F : Type u} [Field F] {K : Type v} [Field K] [Algebra F K] [FiniteDimensional F K]

omit [FiniteDimensional F K] in
private theorem relative_primitive (E : IntermediateField F K) {a : K}
    (ha : F⟮a⟯ = ⊤) : E⟮a⟯ = ⊤ := by
  apply IntermediateField.restrictScalars_injective F
  have h : F⟮a⟯ ≤ E⟮a⟯.restrictScalars F :=
    IntermediateField.adjoin_simple_le_iff.mpr (mem_adjoin_simple_self E a)
  rw [ha] at h
  exact top_unique h

set_option backward.isDefEq.respectTransparency false in
private theorem aeval_conjugated_minpoly_ne_zero_of_embedding
    {L : Type w} [Field L] [Algebra F L] (ι : K →ₐ[F] L) (E : IntermediateField F K)
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) {a : K} (ha : F⟮a⟯ = ⊤) :
    aeval a ((minpoly E a).map σ.toRingHom) ≠ 0 := by
  intro h
  let θ := ι.comp (E.val.comp σ.toAlgHom)
  let : Algebra E L := θ.toRingHom.toAlgebra
  let : IsScalarTower F E L := IsScalarTower.of_algebraMap_eq fun x => (θ.commutes x).symm
  let b := PowerBasis.ofAdjoinSimpleEqTop (Algebra.IsIntegral.isIntegral (R := E) a)
    (relative_primitive E ha)
  have hb : b.gen = a := PowerBasis.ofAdjoinSimpleEqTop_gen _ _
  have hroot : aeval (ι a) (minpoly E b.gen) = 0 := by
    rw [hb, aeval_def]
    change (minpoly E a).eval₂ (ι.toRingHom.comp
      ((algebraMap E K).comp σ.toRingHom)) (ι.toRingHom a) = 0
    have h' : (minpoly E a).eval₂ ((algebraMap E K).comp σ.toRingHom) a = 0 := by
      rwa [← eval_map, ← Polynomial.map_map, eval_map, ← aeval_def]
    simpa only [h', map_zero, AlgHom.coe_toRingHom] using
      (Polynomial.hom_eval₂ (minpoly E a) ((algebraMap E K).comp σ.toRingHom) ι.toRingHom a).symm
  let f : K →ₐ[E] L := b.lift (ι a) hroot
  let τ : K →ₐ[F] L := f.restrictScalars F
  have hτ : τ = ι := by
    let A : IntermediateField F K :=
      (τ.toRingHom.eqLocusField ι.toRingHom).toIntermediateField fun x =>
        (τ.commutes x).trans (ι.commutes x).symm
    have hmem : a ∈ A := show τ a = ι a from hb ▸ b.lift_gen (ι a) hroot
    have htop : A = ⊤ := top_unique (ha ▸ IntermediateField.adjoin_simple_le_iff.mpr hmem)
    exact AlgHom.ext fun x => show x ∈ A from htop ▸ mem_top
  apply hσ
  ext x
  have hx : τ (x : K) = ι (σ x : K) := f.commutes x
  rw [hτ] at hx
  exact (ι.injective hx).symm

/-- Evaluating the conjugate of the relative minimal polynomial at a generator
over the base field gives a nonzero value for every nonidentity coefficient automorphism. -/
theorem aeval_conjugated_minpoly_ne_zero (E : IntermediateField F K)
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) {a : K} (ha : F⟮a⟯ = ⊤) :
    aeval a ((minpoly E a).map σ.toRingHom) ≠ 0 :=
  aeval_conjugated_minpoly_ne_zero_of_embedding
    (IsScalarTower.toAlgHom F K (AlgebraicClosure K)) E hσ ha

section LocalField

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private local instance : NontriviallyNormedField F := LocalGalois.localNormedField F
private local instance : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
private local instance : CompleteSpace F := LocalGalois.localNormedField_complete F

private theorem absNorm_eq_of_spectralNorm_eq {x y : K}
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
  have he := (Valuation.veq_iff_eq (valuation K)).mp ((Valuation.veq_iff_eq v).mpr hv)
  have hv' : FML.normalizedMultiplicativeValuation K x =
      FML.normalizedMultiplicativeValuation K y :=
    congrArg (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K) he
  change (↑(WithZeroMulInt.toNNReal _ (FML.normalizedMultiplicativeValuation K x)) : ℝ) =
    ↑(WithZeroMulInt.toNNReal _ (FML.normalizedMultiplicativeValuation K y))
  rw [hv']

end LocalField

end Fields

section Padic

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (K : PadicField.{v} p)
  [Algebra F.Carrier K.Carrier] [IsScalarTower (Padic p) F.Carrier K.Carrier]
  [FiniteDimensional F.Carrier K.Carrier]

private local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
private local instance : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
private local instance : IsNonarchimedeanLocalField F.Carrier := F.canonicalTopologicalData.localField
private local instance : NontriviallyNormedField F.Carrier := LocalGalois.localNormedField F.Carrier
private local instance : IsUltrametricDist F.Carrier := LocalGalois.localNormedField_ultrametric F.Carrier
private local instance : CompleteSpace F.Carrier := LocalGalois.localNormedField_complete F.Carrier
private local instance : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier

private local instance (E : IntermediateField F.Carrier K.Carrier) :
    FiniteDimensional (Padic p) E := FiniteDimensional.trans (Padic p) F.Carrier E

private abbrev intermediatePadicField (E : IntermediateField F.Carrier K.Carrier) : PadicField p where
  Carrier := E

private theorem canonicalOrd_eq_of_spectralNorm_eq {x y : K.Carrier}
    (h : spectralNorm F.Carrier K.Carrier x = spectralNorm F.Carrier K.Carrier y) :
    K.canonicalTopologicalData.ord x = K.canonicalTopologicalData.ord y := by
  let T := K.canonicalTopologicalData
  have habs : T.normalizedAbs x = T.normalizedAbs y := by
    rw [← LocalClassField.normalizedAbs_relative_norm F K F.canonicalTopologicalData T x,
      ← LocalClassField.normalizedAbs_relative_norm F K F.canonicalTopologicalData T y,
      ← F.canonicalTopologicalData.residueNormalizedAbsoluteValue_eq_normalizedAbs,
      ← F.canonicalTopologicalData.residueNormalizedAbsoluteValue_eq_normalizedAbs]
    exact absNorm_eq_of_spectralNorm_eq h
  by_cases hx : x = 0
  · have hy := (T.normalizedAbs_eq_zero_iff y).mp (habs.symm.trans (hx ▸ T.normalizedAbs_zero))
    rw [hx, hy]
  · have hy : y ≠ 0 := fun hy =>
      hx ((T.normalizedAbs_eq_zero_iff x).mp (habs.trans (hy ▸ T.normalizedAbs_zero)))
    rw [T.normalizedAbs_of_ne_zero hx, T.normalizedAbs_of_ne_zero hy] at habs
    have hq : (1 : ℝ) < T.residueCardinality := by exact_mod_cast T.residueCardinality_gt_one
    exact neg_injective ((zpow_right_inj₀ (lt_trans zero_lt_one hq) (ne_of_gt hq)).mp habs)

private theorem normOrder_eq_of_spectralNorm_eq (E : IntermediateField F.Carrier K.Carrier)
    {x y : K.Carrier} (h : spectralNorm F.Carrier K.Carrier x = spectralNorm F.Carrier K.Carrier y) :
    let T := (intermediatePadicField F K E).canonicalTopologicalData
    T.ord (Algebra.norm E x) = T.ord (Algebra.norm E y) := by
  let EP := intermediatePadicField F K E
  let T := EP.canonicalTopologicalData
  let S := K.canonicalTopologicalData
  let : IsScalarTower (Padic p) E K.Carrier :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hx := LocalClassField.residueDegree_mul_ord_relative_norm EP K T S x
  have hy := LocalClassField.residueDegree_mul_ord_relative_norm EP K T S y
  rw [canonicalOrd_eq_of_spectralNorm_eq F K h] at hx
  exact mul_left_cancel₀ (show (T.residueDegree : ℤ) ≠ 0 by
    exact_mod_cast T.residueDegree_pos.ne') (hx.trans hy.symm)

/-- The resultant order is the sum of the scale order and a residual norm
order when the coefficient automorphism extends and fixes `F(δ)`.
When it moves a point of `E ∩ F(δ)`, the resultant order is the scale order. -/
def HoweFactorizationResultantOrderStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (K : PadicField.{v} p)
    [Algebra F.Carrier K.Carrier] [IsScalarTower (Padic p) F.Carrier K.Carrier]
    [FiniteDimensional F.Carrier K.Carrier]
    (E : IntermediateField F.Carrier K.Carrier) {m : ℕ} (b : Module.Basis (Fin m) E K.Carrier)
    (σ : E ≃ₐ[F.Carrier] E) (γ δ : K.Carrierˣ) (y : (subfieldIntegers F.Carrier K.Carrier)ˣ)
    (N : ℕ) (c : F.Carrier),
    (y : subfieldIntegers F.Carrier K.Carrier) - 1 ∈ subfieldMaximalIdeal F.Carrier K.Carrier →
    (γ : K.Carrier) = (δ : K.Carrier) * ((y : subfieldIntegers F.Carrier K.Carrier) : K.Carrier) →
    F.Carrier⟮(γ : K.Carrier)⟯ = ⊤ → IsUnit (N : 𝒪[F.Carrier]) →
    (δ : K.Carrier) ^ N = algebraMap F.Carrier K.Carrier c → σ ≠ 1 →
    let D := F.Carrier⟮(δ : K.Carrier)⟯
    let M := E ⊔ D
    let a := ((y : subfieldIntegers F.Carrier K.Carrier) : K.Carrier)
    let T := (intermediatePadicField F K E).canonicalTopologicalData
    let t := (m : ℤ) * T.ord (Algebra.norm E (δ : K.Carrier))
    let s := T.ord (charpolyResultant (multiplicationMatrix b γ)
      (entrywiseAut σ m (multiplicationMatrix b γ)))
    (∀ σ' : M ≃ₐ[F.Carrier] M,
      (∀ x : E, σ' (inclusion le_sup_left x) = inclusion le_sup_left (σ x)) →
      (∀ x : M, (x : K.Carrier) ∈ D → σ' x = x) →
      s = t + T.ord (Algebra.norm E (aeval a ((minpoly M a).map σ'.toRingHom)))) ∧
    ((∃ x : E, (x : K.Carrier) ∈ D ∧ σ x ≠ x) → s = t)

set_option maxHeartbeats 800000 in
/-- Proof of `HoweFactorizationResultantOrderStatement`. -/
theorem howeFactorizationResultantOrder : HoweFactorizationResultantOrderStatement.{u, v} := by
  intro p _ F K _ _ _ E m b σ γ δ y N c hy hγ ha hN hδ hσ D M a T t s
  let q := aeval (γ : K.Carrier) ((minpoly E (γ : K.Carrier)).map σ.toRingHom)
  have hq : q ≠ 0 := aeval_conjugated_minpoly_ne_zero E hσ ha
  have hs : s = T.ord (Algebra.norm E q) :=
    congrArg T.ord (charpolyResultant_multiplicationMatrix b σ γ (relative_primitive E ha))
  have hm : Module.finrank E K.Carrier = m := by
    simpa using Module.finrank_eq_card_basis b
  have h := howeFactorizationResultantMagnitude F.Carrier K.Carrier E σ γ δ y N c hy hγ ha hN hδ
  let n := spectralMulAlgNorm F.Carrier K.Carrier
  have hpow : n ((δ : K.Carrier) ^ m) = n (δ : K.Carrier) ^ m := map_pow n _ _
  have hscale : T.ord (Algebra.norm E ((δ : K.Carrier) ^ m)) = t := by
    rw [map_pow, ← zpow_natCast, T.ord_zpow]
  constructor
  · intro σ' hσ' hfix
    let r := aeval a ((minpoly M a).map σ'.toRingHom)
    have he := h.1 σ' hσ' hfix
    change n q = n (δ : K.Carrier) ^ Module.finrank E K.Carrier * n r at he
    rw [hm, ← hpow, ← map_mul n] at he
    have hr : r ≠ 0 := by
      intro hz
      rw [hz, mul_zero, map_zero] at he
      exact hq (eq_zero_of_map_spectralNorm_eq_zero he (Algebra.IsAlgebraic.isAlgebraic q))
    rw [hs, normOrder_eq_of_spectralNorm_eq F K E he, map_mul,
      T.ord_mul (Algebra.norm_ne_zero_iff.mpr (pow_ne_zero _ δ.ne_zero))
        (Algebra.norm_ne_zero_iff.mpr hr), hscale]
  · intro hmove
    have he := h.2 hmove
    change n q = n (δ : K.Carrier) ^ Module.finrank E K.Carrier at he
    rw [hm, ← hpow] at he
    rw [hs, normOrder_eq_of_spectralNorm_eq F K E he, hscale]

end Padic

end Langlands.BaseChange
