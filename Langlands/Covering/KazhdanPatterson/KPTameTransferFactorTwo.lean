import Langlands.Covering.KazhdanPatterson.KPEllipticResultant
import Langlands.Covering.KazhdanPatterson.KPCyclicOppositeResultant
import Langlands.Covering.KazhdanPatterson.KPUnipotentResultant
import Langlands.Covering.KazhdanPatterson.KPIntegralFactorAssembly
import Langlands.Covering.KazhdanPatterson.KPTorsionCoordinateWeyl
import Langlands.Covering.KazhdanPatterson.KPKummerGeneratorNorm
import Langlands.BaseChange.AuxiliaryTransferInvariance
import Langlands.BaseChange.TwistedCharacterRegularValuesReduction

/-! # The second cyclic induction factor in tame elliptic transfer -/

noncomputable section
namespace Langlands.KazhdanPatterson
open BaseChange ValuativeRel KTheory LocalClassField CharZeroLocalField
open _root_.Polynomial AffineGeneric IntegralMatrixReduction Filter JacquetLanglands
open GeneralLinear (scalar determinant)
open GeneralLinearGroup (integralSubgroup mem_integralSubgroup)
open scoped _root_.Topology Classical
open private factor_residueChar from Langlands.Covering.KazhdanPatterson.KPIntegralFactorAssembly
attribute [local instance] LocalFieldTopology.t2Space

namespace EllipticStar
variable {F E : Type} [Field F] [Field E] [Algebra F E] {n d m : ℕ} [NeZero n]

private theorem kummer_action [CharZero E] [FiniteDimensional F E]
    (hζ : (primitiveRoots n F).Nonempty) (x : Fˣ) (y : Eˣ)
    (hy : Algebra.adjoin F {(y : E)} = ⊤) (hyx : (y : E)^n = algebraMap F E x)
    (σ : E ≃ₐ[F] E) (hσ : IsCyclicAlgebra σ d) [NeZero d] :
    d ∣ n ∧ ∀ j : Fin d, (σ ^ j.val) (y : E) = -(y : E) ↔ j ≠ 0 ∧ j = -j := by
  let : IsGalois F E := hσ.isGalois
  let : IsSplittingField F E (X ^ n - C (x : F)) := by
    constructor
    · rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X]
      exact X_pow_sub_C_splits_of_isPrimitiveRoot
        ((isPrimitiveRoot_of_mem_primitiveRoots hζ.choose_spec).map_of_injective
          (algebraMap F E).injective) hyx
    · rw [eq_top_iff, ← hy]
      apply Algebra.adjoin_mono
      rw [Set.singleton_subset_iff, mem_rootSet_of_ne (X_pow_sub_C_ne_zero (NeZero.pos n) _),
        aeval_def, eval₂_sub, eval₂_X_pow, eval₂_C, hyx, sub_self]
  refine ⟨hσ.2.1 ▸ (generator_binomial (x := x) (t := y) hζ hyx).1, ?_⟩
  let c : (E ≃ₐ[F] E) →* E := ((algebraMap F E).toMonoidHom.comp (Units.coeHom F)).comp
    ((rootsOfUnity n F).subtype.comp (kummerCharacter (b := x) hζ hyx))
  have hc : Function.Injective c := fun _ _ h => kummerCharacter_injective (b := x) hζ hyx
    (Subtype.ext (Units.ext ((algebraMap F E).injective h)))
  have hval (j : Fin d) : c (σ ^ j.val) = (σ ^ j.val) (y : E) / (y : E) :=
    algebraMap_kummerCharacter (b := x) hζ hyx _
  have hm (i j : Fin d) : σ ^ (i + j).val = (σ ^ i.val) * (σ ^ j.val) := by
    change σ ^ ((i.val + j.val) % d) = _
    simpa only [hσ.2.2.2.1, pow_add] using pow_mod_orderOf σ (i.val + j.val)
  have hz (i : Fin d) : c (σ ^ i.val) = 1 ↔ i = 0 := by
    rw [← map_one c, hc.eq_iff]
    change cyclicEmbeddings hσ i = 1 ↔ _
    rw [← (cyclicEmbeddings hσ).injective.eq_iff (a := i) (b := 0)]
    simp [cyclicEmbeddings]
  intro j
  have hsq : c (σ ^ j.val) ^ 2 = 1 ↔ j = -j := by
    rw [sq, ← map_mul, ← hm, hz, eq_neg_iff_add_eq_zero]
  have hneg : (σ ^ j.val) (y : E) = -(y : E) ↔ c (σ ^ j.val) = -1 := by
    rw [hval, div_eq_iff y.ne_zero, neg_one_mul]
  rw [hneg, ← hsq, ne_eq, ← hz j]
  exact ⟨fun h => by rw [h]; exact ⟨by norm_num, neg_one_sq⟩,
    fun h => (sq_eq_one_iff.mp h.2).resolve_left h.1⟩

variable [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]

private theorem residue_distinct (hn : n.Coprime (residueChar E)) (a b : E)
    (ha : valuation E a = 1) (hb : valuation E b = 1) (hp : a ^ n = b ^ n) (h : a ≠ b) :
    resOf a ≠ resOf b := by
  have hb0 : b ≠ 0 := by intro h; simp [h] at hb
  have hq : (a/b)^n = 1 := by rw [div_pow, hp, div_self (pow_ne_zero _ hb0)]
  let q : rootsOfUnity n E := ⟨Units.mk0 (a/b) (by intro h; simp [h, NeZero.ne n] at hq),
    (mem_rootsOfUnity' n _).mpr hq⟩
  let : CharP (Residue E) (residueChar E) := ringChar.charP _
  have hn' : (n : Residue E) ≠ 0 := (CharP.cast_eq_zero_iff _ (residueChar E) n).not.mpr
    ((residueChar_prime E).coprime_iff_not_dvd.mp hn.symm)
  intro he
  have hv : valuation E (a / b) = 1 := by rw [map_div₀, ha, hb, div_one]
  have hr : resOf (a/b) = 1 := by
    have hb' : resOf b ≠ 0 := (resOf_eq_zero_iff hb.le).not.mpr hb.not_lt
    apply mul_right_cancel₀ hb'
    rw [← resOf_mul hv.le hb.le, div_mul_cancel₀ _ hb0, he, one_mul]
  have hq1 : q = 1 := by
    apply rootsOfUnityReduction_injective hn'
    rw [map_one]
    apply Units.ext
    rw [resOf_of_le_one hv.le] at hr
    exact hr
  exact h ((div_eq_one_iff_eq hb0).mp (congrArg (fun w : rootsOfUnity n E => ((w : Eˣ) : E)) hq1))

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [FiniteDimensional F E] [ValuativeExtension F E] [IsModuleTopology F E]

private theorem negative_resultant (hn : n.Coprime (residueChar E)) (hn₂ : Even n)
    (x : Fˣ) (y : Eˣ) (hy : valuation E (y : E) = 1) (hyx : (y : E)^n = algebraMap F E x)
    (z : GeneralLinear m E) (hz : z ∈ integralSubgroup (Fin m) (valuation E).integer)
    (ht : Tendsto (fun k : ℕ => z ^ (residueChar E ^ k)) atTop (𝓝 1)) (τ : E ≃ₐ[F] E) :
    let γ := scalar y * z
    valuation E (γ.val.charpoly.resultant (-(entrywiseAut τ m γ).val).charpoly) =
      if τ (y : E) = -(y : E) then valuation E (charpolyResultant z (entrywiseAut τ m z)) else 1 := by
  intro γ
  have hval : -(entrywiseAut τ m γ).val = (-τ (y : E)) • (entrywiseAut τ m z).val := by
    ext i j : 1
    change -τ ((scalar y * z : GeneralLinear m E).val i j) = -τ (y : E) * τ (z.val i j)
    rw [AuxiliaryTransfer.scalar_mul_val, Matrix.smul_apply, smul_eq_mul, map_mul, neg_mul]
  rw [hval]
  split_ifs with h
  · rw [h, neg_neg, ← AuxiliaryTransfer.scalar_mul_val]
    change valuation E (charpolyResultant (scalar y * z) (scalar y * entrywiseAut τ m z)) = _
    rw [AuxiliaryTransfer.charpolyResultant_scalar_mul, map_mul, map_pow, hy, one_pow, one_mul]
  · have hv : valuation E (-τ (y : E)) = 1 := by
      rw [Valuation.map_neg, GaloisCohomology.Local.valuation_algEquiv_apply F E, hy]
    have hpow : (y : E) ^ n = (-τ (y : E)) ^ n := by
      rw [hn₂.neg_pow, ← map_pow, hyx, τ.commutes]
    have hz' : IsIntegralMatrix z.val := ((mem_integralSubgroup _ _ _).mp hz).1
    unfold γ
    rw [AuxiliaryTransfer.scalar_mul_val]
    refine unipotentResultant z (entrywiseAut τ m z) hz' ?_ ht ?_ _ _ hy.le hv.le
      (residue_distinct hn _ _ hy hv hpow (fun e => h (neg_eq_iff_eq_neg.mp e.symm)))
    · intro i j
      change valuation E (τ (z.val i j)) ≤ 1
      rw [GaloisCohomology.Local.valuation_algEquiv_apply F E]
      exact hz' i j
    · simpa only [Function.comp_def, map_one, map_pow] using
        ((continuous_entrywiseAut_of_isModuleTopology τ m).tendsto 1).comp ht

private theorem odd_index [NeZero d] (hd : ¬ Even d) (j : Fin d) : ¬ (j ≠ 0 ∧ j = -j) := by
  rintro ⟨hj, he⟩
  have ha := congrArg Fin.val (eq_neg_iff_add_eq_zero.mp he)
  have hdiv : d ∣ 2 * j.val := by
    rw [two_mul]
    exact Nat.dvd_of_mod_eq_zero ha
  have hcop : Nat.Coprime d 2 := Nat.coprime_two_right.mpr (Nat.not_even_iff_odd.mp hd)
  exact hj (Fin.ext (Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_left hdiv) j.isLt))

set_option maxHeartbeats 600000 in
private theorem even_product [CharZero F] [NeZero d]
    (hn : n.Coprime (residueChar E)) (hn₂ : Even n)
    (x : Fˣ) (y : Eˣ) (hy : valuation E (y : E) = 1) (hyx : (y : E)^n = algebraMap F E x)
    (b : Module.Basis (Fin d) F E) (z : GeneralLinear m E)
    (hz : z ∈ integralSubgroup (Fin m) (valuation E).integer)
    (ht : Tendsto (fun k : ℕ => z ^ (residueChar E ^ k)) atTop (𝓝 1))
    (hg : IsRegularElliptic (restrictionEmbedding b m (scalar y * z)))
    (σ : E ≃ₐ[F] E) (hσ : IsCyclicAlgebra σ d)
    (ha : ∀ j : Fin d, (σ ^ j.val) (y : E) = -(y : E) ↔ j ≠ 0 ∧ j = -j) :
    (∏ j : Fin d, if j ≠ 0 ∧ j = -j then
        valuation E (charpolyResultant z (entrywiseAut (σ ^ j.val) m z)) else 1) ^ d =
      valuation E (algebraMap F E
        (kpRootSumDiscriminant (restrictionEmbedding b m (scalar y * z)).val)) ^ 2 := by
  let γ := scalar y * z
  have hv : valuation E (algebraMap F E (restrictionEmbedding b m γ).val.det) = 1 := by
    have hdet : valuation E z.val.det = 1 := (mem_unitGroup_iff_valuation _).1
      ((mem_unitGroup_iff_mem_ringOfIntegers _).2 (determinant_mem_unitSubgroup _ hz))
    change valuation E (algebraMap F E (restrictionMatrixAlgHom b m γ.val).det) = 1
    unfold γ
    rw [det_restrictionMatrixAlgHom, val_norm_pow σ hσ, AuxiliaryTransfer.scalar_mul_val,
      Matrix.det_smul, map_mul, map_pow, hy, hdet, one_pow, mul_one, one_pow]
  have h₂ : valuation E (2 : E) = 1 := by
    have hnd := (residueChar_prime E).coprime_iff_not_dvd.mp hn.symm
    simpa using valuation_natCast_eq_one E (m := 2)
      (fun h => hnd (dvd_trans h (even_iff_two_dvd.mp hn₂)))
  have he := congrArg (fun a => valuation E (algebraMap F E a)) (cyclicRootSumNorm σ hσ b γ hg)
  simp only [map_mul, map_pow, map_ofNat, h₂, one_pow, hv, one_mul, val_norm_pow σ hσ] at he
  rw [map_prod (valuation E)] at he
  unfold γ at he
  rw [he]
  apply congrArg (fun a => a ^ d)
  apply Finset.prod_congr rfl
  intro j _
  rw [negative_resultant hn hn₂ x y hy hyx z hz ht, ha]
  split_ifs <;> rfl

omit [ValuativeExtension F E] [IsModuleTopology F E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem character_of_val_sq [(valuation F).HasExtension (valuation E)]
    (χ : Fˣ →* ℂˣ) (hk : χ.ker = normSubgroup F E)
    (hχ : ∀ t : Fˣ, valuation F (t : F) = 1 → χ t = 1) (w : E) (a r : Fˣ)
    (h : valuation E (algebraMap F E (a : F)) ^ 2 =
      valuation E (algebraMap F E (Algebra.norm F w)) ^ 2 *
      valuation E (algebraMap F E (r : F)) ^ 2) : χ r = χ a := by
  rw [← mul_pow, pow_left_inj₀ zero_le zero_le (by decide : 2 ≠ 0)] at h
  have ha : valuation E (algebraMap F E (a : F)) ≠ 0 :=
    (_root_.map_ne_zero _).mpr ((_root_.map_ne_zero _).mpr a.ne_zero)
  have hw : w ≠ 0 := by
    intro he
    apply ha
    simp [he] at h
  let t := normUnits F E (Units.mk0 w hw)
  have ht : χ t = 1 := by
    change t ∈ χ.ker
    rw [hk]
    exact ⟨Units.mk0 w hw, rfl⟩
  have hu : χ (a / (t * r)) = 1 := by
    apply hχ
    apply (Valuation.HasExtension.val_map_eq_one_iff (valuation F) (valuation E) _).mp
    rw [div_eq_mul_inv, Units.val_mul, Units.val_inv_eq_inv_val, ← div_eq_mul_inv, Units.val_mul, map_div₀, map_mul, map_div₀, map_mul]
    change valuation E (algebraMap F E (a : F)) /
      (valuation E (algebraMap F E (Algebra.norm F w)) * valuation E (algebraMap F E (r : F))) = 1
    rw [← h, div_self ha]
  rw [_root_.map_div, map_mul, ht, one_mul, div_eq_one] at hu
  exact hu.symm

end EllipticStar
open EllipticStar

/-- The unramified character sign in tame elliptic transfer agrees with the second
factor for cyclic induction from the scalar field of the torsion part. -/
def KPTameTransferFactorTwo (F E : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [FiniteDimensional F E]
    [(valuation F).HasExtension (valuation E)] (n d m : ℕ) [NeZero n] : Prop :=
  n.Coprime (residueChar F) → (primitiveRoots n F).Nonempty →
  ∀ x : Fˣ, valuation F (x : F) = 1 → ∀ y : Eˣ, Algebra.adjoin F {(y : E)} = ⊤ →
  (y : E)^n = algebraMap F E x → ∀ (b : Module.Basis (Fin d) F E) (z : GeneralLinear m E),
  z ∈ integralSubgroup (Fin m) (valuation E).integer →
  let s := restrictionEmbedding b m (scalar y)
  let u := restrictionEmbedding b m z
  let g := s * u
  IsTopologicalJordanDecomposition (residueChar F) g s u → IsRegularElliptic g →
  IsRegularSemisimple u → ∀ σ : E ≃ₐ[F] E, IsCyclicAlgebra σ d →
  ∀ e₀ : E, valuation E e₀ = 1 → σ e₀ = (-1)^(m*(d-1)) * e₀ →
  ∀ (κ : Fˣ →* Circle) (χ : Fˣ →* ℂˣ), (∀ t, (χ t : ℂ) = (κ t : ℂ)) →
  χ.ker = normSubgroup F E → χ.ker.index = d → (∀ t : Fˣ, valuation F (t : F) = 1 → χ t = 1) →
  ∀ hR : Even χ.ker.index → kpRootSumDiscriminant g.val ≠ 0,
    (if h : Even χ.ker.index then (χ (Units.mk0 _ (hR h)) : ℂ) else 1) =
      inductionTransferFactorTwo κ σ d e₀ z

set_option maxHeartbeats 800000 in
theorem kpTameTransferFactorTwo {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [FiniteDimensional F E]
    [(valuation F).HasExtension (valuation E)] {n d m : ℕ} [NeZero n] :
    KPTameTransferFactorTwo F E n d m := by
  intro hn hζ x hx y hy hyx b z hz s u g hj hg hu σ hσ e₀ he heig κ χ hκ hk hi hχ hR
  let : NeZero d := ⟨hσ.pos.ne'⟩
  let : ValuativeExtension F E := ⟨fun a b => by
    rw [(valuation E).vle_iff_le, (valuation F).vle_iff_le]
    exact (Valuation.HasExtension.val_isEquiv_comap (vR := valuation F) (vA := valuation E) a b).symm⟩
  let : IsModuleTopology F E := kpFactorModuleTopology F E
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  obtain ⟨a, ha⟩ := exists_transferFactorTwo_scalar b hσ z hu e₀ (by intro e; simp [e] at he) heig
  rw [AuxiliaryTransfer.inductionTransferFactorTwo_eq_of_algebraMap κ e₀ ha, ← hκ]
  obtain ⟨w, hw⟩ := cyclicOppositeResultant σ hσ z
  have hv : valuation E (algebraMap F E (a : F)) = valuation E (cyclicResultantProduct σ d z) := by
    rw [ha, map_mul, he, one_mul]
  rw [← hv] at hw
  split_ifs with h
  · have hd : Even d := hi ▸ h
    obtain ⟨hdn, hact⟩ := kummer_action hζ x y hy hyx σ hσ
    have hn₂ := even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hd) hdn)
    have hvy : valuation E (y : E) = 1 := by
      apply (pow_left_inj₀ zero_le zero_le (NeZero.ne n)).mp
      rw [one_pow, ← map_pow, hyx]
      exact (Valuation.HasExtension.val_map_eq_one_iff (valuation F) (valuation E) _).mpr hx
    have ht : Tendsto (fun k : ℕ => z ^ (residueChar E ^ k)) atTop (𝓝 1) := by
      rw [(isClosedEmbedding_restrictionEmbedding (m := m) b).isInducing.tendsto_nhds_iff]
      simpa only [Function.comp_def, map_pow, map_one, factor_residueChar F E] using hj.2.2.2
    have hge : restrictionEmbedding b m (scalar y * z) = g := map_mul _ _ _
    have hp := even_product (by rwa [factor_residueChar F E] : n.Coprime (residueChar E))
      hn₂ x y hvy hyx b z hz ht (by rw [hge]; exact hg) σ hσ hact
    rw [hp, hge] at hw
    rw [character_of_val_sq χ hk hχ w a (Units.mk0 _ (hR h)) hw]
  · have hd : ¬ Even d := hi ▸ h
    simp only [ite_eq_right (odd_index hd _), Finset.prod_const_one, one_pow, mul_one] at hw
    have heq := character_of_val_sq χ hk hχ w a 1 (by simpa using hw)
    rw [← heq, map_one, Units.val_one]

end Langlands.KazhdanPatterson
