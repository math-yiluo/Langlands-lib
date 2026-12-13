import Langlands.BaseChange.CyclicPrincipalShiftGerms
import Langlands.BaseChange.CyclicPrincipalShiftFactor
import Langlands.BaseChange.CyclicInductionRankTransport
import Langlands.BaseChange.CyclicInductionRegularFactor

/-! # The principal-unit germ step under restriction of scalars -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear Geometric HarmonicAnalysis Hecke JacquetLanglands MeasureTheory ValuativeRel
open PadicField.TopologicalData QuotientIntegration Unramified
open CyclicInductionLieParahoricShift

universe u v

section Algebra

variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
  {M N r : ℕ} (b : Module.Basis (Fin r) K L) (h : N = M * r)
  (η : Kˣ) (x z : GeneralLinear M L) (hz : z.val = x.val + 1)

include hz in
private theorem principalShift_val :
    (fieldScalar M η * z).val = algebraMap K L (η : K) • (1 + x.val) := by
  change Matrix.scalar (Fin M) (algebraMap K L (η : K)) * z.val = _
  rw [Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul, hz, add_comm x.val]

include hz in
private theorem restrictionEmbeddingAtRank_principalShift_val :
    (restrictionEmbeddingAtRank b h (fieldScalar M η * z)).val =
      (η : K) • (1 + (restrictionEmbeddingAtRank b h x).val) := by
  subst N
  rw [restrictionEmbeddingAtRank_refl, map_mul, restrictionEmbedding_fieldScalar]
  have hz' : z.val = x.val + Matrix.scalar (Fin M) (algebraMap K L (1 : K)) := by
    rw [hz, map_one, map_one]
  have hshift := restrictionEmbedding_val_of_add_scalar b hz'
  change Matrix.scalar (Fin (M * r)) (η : K) * (restrictionEmbedding b M z).val = _
  rw [hshift, map_one, Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul,
    add_comm (restrictionEmbedding b M x).val]

include hz in
/-- Translating and scaling by a nonzero base-field scalar preserves the centralizers on both sides. -/
theorem principalShift_centralizers :
    glCentralizer (restrictionEmbeddingAtRank b h (fieldScalar M η * z)) =
      glCentralizer (restrictionEmbeddingAtRank b h x) ∧
    glCentralizer (fieldScalar M η * z) = glCentralizer x :=
  ⟨twistedCentralizer_eq_of_eq_smul η.ne_zero
    (restrictionEmbeddingAtRank_principalShift_val b h η x z hz),
    twistedCentralizer_eq_of_eq_smul ((map_ne_zero (algebraMap K L)).mpr η.ne_zero)
      (principalShift_val η x z hz)⟩

end Algebra

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
  [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
  [FiniteDimensional F.Carrier E.Carrier]

local notation "K" => F.Carrier
local notation "L" => E.Carrier
local notation "T" => F.canonicalTopologicalData
local notation "U" => E.canonicalTopologicalData
local notation "absE" => LocalField.residueNormalizedAbsoluteValue E.Carrier

/-- The determinant order under unramified restriction of scalars is multiplied by the degree. -/
theorem ord_determinant_restrictionEmbeddingAtRank {M N r : ℕ}
    (b : Module.Basis (Fin r) K L) (h : N = M * r)
    (hu : (T).ramificationIndex = (U).ramificationIndex)
    (y : GeneralLinear M L) :
    (T).ord (determinant (restrictionEmbeddingAtRank b h y) : K) =
      (r : ℤ) * (U).ord (determinant y : L) := by
  subst N
  have hr : Module.finrank K L = r := by simpa using Module.finrank_eq_card_basis b
  rw [restrictionEmbeddingAtRank_refl, determinant_restrictionEmbedding,
    LocalClassField.ord_normUnits_of_unramified F E T U hu, hr]

/-- Waldspurger's principal-unit implication for the compact germ coefficients at
a pair of points associated by unramified restriction of scalars. -/
def CyclicInductionPrincipalGermStepStatement : Prop :=
  have := ‹IsScalarTower (Padic p) F.Carrier E.Carrier›;
  ∀ [MeasurableSpace K] [BorelSpace K] [MeasurableSpace L] [BorelSpace L]
    (hu : (T).ramificationIndex = (U).ramificationIndex) {s m n r e : ℕ}
    (h : m + 1 = (n + 1) * r)
    (hF : e * (r * s) = m + 1) (hE : e * (1 * s) = n + 1) (he : 0 < e)
    (b : Module.Basis (Fin r) K L) (σ : L ≃ₐ[K] L) (hσ : IsCyclicAlgebra σ r)
    (κ : Kˣ →* Circle), κ.ker = LocalClassField.normSubgroup K L →
    ∀ (e₀ : L), absE e₀ = 1 → σ e₀ = (-1) ^ ((n + 1) * (r - 1)) * e₀ →
    ∀ {π : 𝒪[K]} (hπ : Irreducible π) {π' : 𝒪[L]} (hπ' : Irreducible π')
      (μF : Measure K) [μF.IsAddHaarMeasure] (μE : Measure L) [μE.IsAddHaarMeasure],
      μF.real (𝒪[K] : Set K) = 1 → μE.real (𝒪[L] : Set L) = 1 →
      ∀ (μ : Measure (GeneralLinear (m + 1) K)) [μ.IsHaarMeasure]
        (μ' : Measure (GeneralLinear (n + 1) L)) [μ'.IsHaarMeasure],
        μ (standardMaximalCompact K (m + 1)) = 1 →
        μ' (standardMaximalCompact L (n + 1)) = 1 →
        ∀ (η : Kˣ), valuation K ((η : K) - 1) < 1 →
          valuation L (algebraMap K L (η : K) - 1) < 1 →
          ∀ (x' z : GeneralLinear (n + 1) L),
            z.val = x'.val + 1 → valuation L z.val.det = 1 →
            IsRegularSemisimple (restrictionEmbedding b (n + 1) x') →
            let ρ := restrictionEmbeddingAtRank b h
            let γ' := fieldScalar (n + 1) η * z
            let γ := ρ γ'
            let x := ρ x'
            ∀ (ν : Measure (LeftQuotient (glCentralizer γ)))
              (ν' : Measure (LeftQuotient (glCentralizer γ')))
              (hx : glCentralizer γ = glCentralizer x) (hx' : glCentralizer γ' = glCentralizer x'),
              ∀ (k : ℕ), IsCoprime (k : ℤ) (e : ℤ) →
                ∀ (c : Kˣ) (c' : Lˣ),
                  (T).ord (c : K) = -(k : ℤ) → (U).ord (c' : L) = -(k : ℤ) →
                  (U).ord (determinant x' : L) = ((k * s : ℕ) : ℤ) →
                  ∀ (g g' : (n + 1).Partition → ℂ) (gx gx' : s.Partition → ℂ),
                    IsCyclicCompactGermExpansion.{u,v} F
                      (by rw [one_mul, Nat.mul_comm, ← h] : 1 * (r * (n + 1)) = m + 1)
                      hσ.pos Nat.one_pos hπ κ μ γ ν 0 1 g →
                    IsCyclicCompactGermExpansion.{v,u} E
                      (by simp : 1 * (1 * (n + 1)) = n + 1)
                      Nat.one_pos Nat.one_pos hπ' 1 μ' γ' ν' 0 1 g' →
                    IsCyclicCompactGermExpansion.{u,v} F hF hσ.pos he hπ κ μ x
                      (ν.map (leftQuotientEquivOfEq hx)) k c gx →
                    IsCyclicCompactGermExpansion.{v,u} E hE Nat.one_pos he hπ' 1 μ' x'
                      (ν'.map (leftQuotientEquivOfEq hx')) k c' gx' →
                    (∀ β, inductionTransferFactor b κ σ e₀ x' * gx β = gx' β) →
                    ∀ β, inductionTransferFactor b κ σ e₀ γ' * g β = g' β

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
theorem cyclicInductionPrincipalGermStep :
    CyclicInductionPrincipalGermStepStatement.{u,v} F E := by
  classical
  intro _ _ _ _ hu s m n r e h hF hE he b σ hσ κ hκ e₀ he₀ hEig π hπ π' hπ'
    μF _ μE _ hμF hμE μ _ μ' _ hμ hμ' η hη hη' x' z hz hzdet hreg ρ γ' γ x
    ν ν' hx hx' k hk c c' hc hc' ha g g' gx gx' hG hG' hX hX' hcmp
  have hmatrix : γ.val = (η : K) • (1 + x.val) :=
    restrictionEmbeddingAtRank_principalShift_val b h η x' z hz
  have hmatrix' : γ'.val = algebraMap K L (η : K) • (1 + x'.val) :=
    principalShift_val η x' z hz
  have hz' : z.val = 1 + x'.val := hz.trans (add_comm _ _)
  have hdet' : valuation L γ'.val.det = 1 := by
    rw [hmatrix', ← hz', Matrix.det_smul, map_mul, map_pow,
      val_eq_one_of_val_sub_one_lt_one hη', one_pow, hzdet, mul_one]
  have hdet : valuation K γ.val.det = 1 := by
    apply (ord_eq_zero_iff_valuation_eq_one (determinant γ)).mp
    have hzero : (U).ord (determinant γ' : L) = 0 :=
      (ord_eq_zero_iff_valuation_eq_one (determinant γ')).mpr hdet'
    change (T).ord (determinant (ρ γ') : K) = 0
    rw [ord_determinant_restrictionEmbeddingAtRank F E b h hu, hzero, mul_zero]
  have haF : (T).ord (determinant x : K) = ((k * (r * s) : ℕ) : ℤ) := by
    change (T).ord (determinant (ρ x') : K) = _
    rw [ord_determinant_restrictionEmbeddingAtRank F E b h hu, ha]
    push_cast
    ring
  have hηord : (T).ord (η : K) = 0 :=
    (ord_eq_zero_iff_valuation_eq_one η).mpr (val_eq_one_of_val_sub_one_lt_one hη)
  have hzabs : absE z.val.det = 1 := by
    rw [(U).residueNormalizedAbsoluteValue_eq_normalizedAbs]
    exact ((U).ord_eq_zero_iff_normalizedAbs (determinant z)).mp
      ((ord_eq_zero_iff_valuation_eq_one (determinant z)).mpr hzdet)
  have hfactor := cyclicPrincipalShiftFactor.{u,v} F E hu b σ hσ κ hκ e₀ he₀ hEig η hηord
    x' z hz hreg hzabs (k * s) ha
  change inductionTransferFactor b κ σ e₀ γ' *
      cyclicInducedSlopeScalingFactor ((n + 1) * r) (n + 1) (T).residueCardinality (r * (k * s)) =
    inductionTransferFactor b κ σ e₀ x' at hfactor
  rw [← h, show r * (k * s) = k * (r * s) by ac_rfl] at hfactor
  have hne : e₀ ≠ 0 := by
    intro hzero
    simp [hzero] at he₀
  have hfactor_ne : inductionTransferFactor b κ σ e₀ x' ≠ 0 :=
    inductionTransferFactor_ne_zero hσ b κ hne hEig ⟨x', hreg⟩
  have hq := (T).residueCardinality_eq_pow_finrank U hu
  rw [hσ.2.1] at hq
  have hker (a : Kˣ) : κ a = 1 ↔ (r : ℤ) ∣ (T).ord (a : K) := by
    rw [kappa_eq_one_iff_dvd_order F E κ hu hκ, hσ.2.1]
  exact cyclicPrincipalShiftGerms.{u,v} F E hF hE hσ.pos he hq hπ hπ' κ
    (continuous_kappa_of_unramified F E κ hu hκ) hker μF μE hμF hμE μ μ' hμ hμ'
    (η : K) (algebraMap K L (η : K)) hη hη' γ x γ' x' hmatrix hmatrix' hdet hdet'
    ν ν' hx hx' k hk c c' hc hc' haF ha g g' gx gx' _ _ hG hG' hX hX' hfactor hfactor_ne hcmp

end Langlands.BaseChange
