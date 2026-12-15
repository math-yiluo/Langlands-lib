import Langlands.Covering.KazhdanPatterson.KPTameUnitReduction
import Langlands.Covering.KazhdanPatterson.KPTameMatchedUnit
import Langlands.Covering.KazhdanPatterson.KPTameTransferFactorOne
import Langlands.BaseChange.CyclicInductionEllipticity
import Langlands.BaseChange.EllipticCharacterCentralProduct
import Langlands.BaseChange.CyclicNormDeterminant

/-! # Reduction to cyclic unit matching at elliptic principal units -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (determinant scalar)
open GeneralLinearGroup (integralSubgroup)
open GeneralLinear.Iwasawa (IsUniformizingElement)
open BaseChange KTheory ClassFieldTheory.Local.KummerNorm LocalClassField ValuativeRel
open JacquetLanglands CharZeroLocalField MeasureTheory _root_.Polynomial Filter
open scoped _root_.Topology
open private isRegularElliptic_scalar_mul from Langlands.BaseChange.EllipticCharacterCentralProduct
open private factor_residueChar from Langlands.Covering.KazhdanPatterson.KPTameUnitReduction

attribute [local instance] glMeasurableSpace glBorelSpace
local notation "Δ" => kpWeylDiscriminantFactor

/-- Unit matching at regular elliptic principal units in a cyclic extension
whose degree is prime to the residue characteristic and divides the order
of the roots of unity of the base. -/
def KPTameCyclicUnit (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] : Prop :=
  ∀ (E : Type) [Field E] [Algebra F E] [FiniteDimensional F E]
    [TopologicalSpace E] [ValuativeRel E] [IsNonarchimedeanLocalField E]
    [(valuation F).HasExtension (valuation E)],
    (∃ π : Fˣ, IsUniformizingElement (valuation E) (Units.map (algebraMap F E).toMonoidHom π)) →
    let d := Module.finrank F E
    1 < d → d.Coprime (residueChar F) → (primitiveRoots d F).Nonempty →
    ∀ (σ : E ≃ₐ[F] E), IsCyclicAlgebra σ d →
    ∀ κ : Fˣ →* Circle, κ.ker = normSubgroup F E →
    ∀ b : Module.Basis (Fin d) F E,
      (∀ w : E, valuation E w ≤ 1 ↔ ∀ i, valuation F (b.repr w i) ≤ 1) →
    ∀ m : ℕ, 0 < m → ∀ e₀ : E, valuation E e₀ = 1 → σ e₀ = (-1) ^ (m * (d - 1)) * e₀ →
    ∀ z : GeneralLinear m E, z ∈ integralSubgroup (Fin m) (valuation E).integer →
      IsRegularElliptic z → IsRegularElliptic (restrictionEmbedding b m z) →
      Tendsto (fun j : ℕ => z ^ (residueChar E ^ j)) atTop (𝓝 1) →
      ∃ (μG : Measure (GeneralLinear (m * d) F)) (_ : μG.IsHaarMeasure)
        (μH : Measure (GeneralLinear m E)) (_ : μH.IsHaarMeasure),
        μG (integralSubgroup (Fin (m * d)) (valuation F).integer : Set (GeneralLinear (m * d) F)) = 1 ∧
        μH (integralSubgroup (Fin m) (valuation E).integer : Set (GeneralLinear m E)) = 1 ∧
        KappaMatchAt b κ σ e₀ μG μH kpIntegralUnitFunction kpIntegralUnitFunction z

variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [(valuation F).HasExtension (valuation E)] {n m : ℕ} [NeZero n]

omit [CharZero F] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [(valuation F).HasExtension (valuation E)] in
private theorem degree_conditions (hn : n.Coprime (residueChar F)) (hζ : (primitiveRoots n F).Nonempty)
    (x : Fˣ) (hx : ¬ ∃ t : F, t ^ n = x) (y : E) (hy : y ^ n = algebraMap F E x)
    (he : Nonempty (radicalField F n (x : F) ≃ₐ[F] E)) [IsGalois F E] :
    1 < Module.finrank F E ∧ (Module.finrank F E).Coprime (residueChar F) ∧
      (primitiveRoots (Module.finrank F E) F).Nonempty := by
  let : IsSplittingField F E (X ^ n - C (x : F)) := IsSplittingField.of_algEquiv _ _ he.some
  have hd := Subgroup.card_dvd_of_injective _ (kummerCharacter_injective hζ hy)
  have hprim := isPrimitiveRoot_of_mem_primitiveRoots hζ.choose_spec
  rw [IsGalois.card_aut_eq_finrank, hprim.card_rootsOfUnity] at hd
  have hdpos : 0 < Module.finrank F E := Module.finrank_pos
  refine ⟨?_, hn.coprime_dvd_left hd, ?_⟩
  · by_contra! h
    obtain ⟨w, rfl⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp
      (show Module.finrank F E = 1 by omega)).surjective y
    exact hx ⟨w, (algebraMap F E).injective (by rw [map_pow, hy])⟩
  · have hp := hprim.pow_of_dvd (Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hd) hdpos).ne'
      (Nat.div_dvd_of_dvd hd)
    rw [Nat.div_div_self hd (NeZero.ne n)] at hp
    exact ⟨_, (mem_primitiveRoots hdpos).mpr hp⟩

set_option maxHeartbeats 1500000 in
/-- At an elliptic Jordan pair in restriction coordinates, cyclic unit matching
and the second transfer factor give the relative unit identity. -/
theorem kpTamePrincipalMatching (hfl : KPTameCyclicUnit F) (hn : n.Coprime (residueChar F))
    (hζ : (primitiveRoots n F).Nonempty) (x : Fˣ) (hx : ¬ ∃ t : F, t ^ n = x)
    (hrad : Nonempty (radicalField F n (x : F) ≃ₐ[F] E))
    (hπ : ∃ π : Fˣ, IsUniformizingElement (valuation E) (Units.map (algebraMap F E).toMonoidHom π))
    (y : Eˣ) (hy : Algebra.adjoin F {(y : E)} = ⊤) (hyx : (y : E) ^ n = algebraMap F E x)
    (a : ℕ) (hva : valuation F (a : F) = 1) (hya : (y : E) ^ a = 1)
    (b : Module.Basis (Fin (Module.finrank F E)) F E)
    (hb : ∀ w : E, valuation E w ≤ 1 ↔ ∀ i, valuation F (b.repr w i) ≤ 1)
    (hm : 0 < m) (z : GeneralLinear m E) (hz : z ∈ integralSubgroup (Fin m) (valuation E).integer)
    (σ : E ≃ₐ[F] E) (hσ : IsCyclicAlgebra σ (Module.finrank F E))
    (κ : Fˣ →* Circle) (hk : κ.ker = normSubgroup F E) (χ : Fˣ →* ℂˣ)
    (hχ : ∀ t, (χ t : ℂ) = (κ t : ℂ)) (e₀ : E) (hv : valuation E e₀ = 1)
    (hσe : σ e₀ = (-1) ^ (m * (Module.finrank F E - 1)) * e₀) :
    let d := Module.finrank F E
    let s := restrictionEmbedding b m (scalar y)
    let u := restrictionEmbedding b m z
    let g := s * u
    IsTopologicalJordanDecomposition (residueChar F) g s u →
    s ∈ integralSubgroup (Fin (m * d)) (valuation F).integer →
    IsRegularElliptic g → IsRegularSemisimple u →
    ∀ e : GeneralLinear m E ≃ₜ* glCentralizer s, (∀ w, (e w).val = restrictionEmbedding b m w) →
      (∀ w, (e w).val ∈ integralSubgroup (Fin (m * d)) (valuation F).integer ↔
        w ∈ integralSubgroup (Fin m) (valuation E).integer) →
    RelativeUnitComparison (integralSubgroup (Fin (m * d)) (valuation F).integer) g u
      (χ.comp determinant) ((Δ u : ℂ) * inductionTransferFactorTwo κ σ d e₀ z) (Δ g) := by
  intro d s u g hj hs hg hu e he heK
  let : IsGalois F E := hσ.isGalois
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  obtain ⟨hd, hdp, hζd⟩ := degree_conditions hn hζ x hx _ hyx hrad
  have hg' : IsRegularElliptic (restrictionEmbedding b m (scalar y * z)) := by
    rw [map_mul]; exact hg
  have hz' := (isRegularElliptic_restrictionEmbedding_iff hσ b hg'.1).mp hg'
  have hzE : IsRegularElliptic z := by
    simpa only [map_inv, inv_mul_cancel_left] using isRegularElliptic_scalar_mul hz' y⁻¹
  have huE := (isRegularElliptic_restrictionEmbedding_iff hσ b hu).mpr hzE
  have hlim : Tendsto (fun j : ℕ => (e z) ^ (residueChar E ^ j)) atTop (𝓝 1) := by
    apply tendsto_subtype_rng.mpr
    simp only [Subgroup.coe_pow, he, Subgroup.coe_one, factor_residueChar F E]
    exact hj.2.2.2
  have hc : Continuous (⇑e.symm) := e.symm.continuous
  have hlim' : Tendsto (fun j : ℕ => z ^ (residueChar E ^ j)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, map_pow, e.symm_apply_apply, map_one] using
      (hc.tendsto _).comp hlim
  obtain ⟨μG, _, μH, _, hG, hH, hmatch⟩ := hfl E hπ hd hdp hζd σ hσ κ hk b hb m hm e₀ hv hσe
    z hz hzE huE hlim'
  apply kpTameMatchedUnit (Nat.mul_pos hm Module.finrank_pos) b g s z hzE.1 hj hs hz e he heK
    μG μH hG hH κ χ hχ σ e₀ hmatch
  have hΔ := kpTameTransferFactorOne y hy a hva hya b z hj hg.1 e he
  rw [hΔ, Complex.ofReal_mul, inductionTransferFactor, mul_assoc]

end Langlands.KazhdanPatterson
