import Langlands.BaseChange.CyclicPartitionRotationNormalization
import Langlands.BaseChange.CyclicGermTraceSeparation
import Langlands.BaseChange.CyclicSteinbergOrderSliceAtRank
import Langlands.Representation.Classification.BernsteinUnitaryProductIrreducibilityProof
import Langlands.Representation.Classification.LocalFieldUnitaryGenericExhaustionProof

/-! # Column normalization of the partition traces in a compact germ expansion -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear ValuativeRel MeasureTheory Unramified HarmonicAnalysis JacquetLanglands
open Classification Geometric RotationCosetTables MinimalRepresentativeTables
open BushnellKutzko BushnellKutzko.SplitTypeJacquet
open CyclicCenteredSteinberg CyclicSteinbergColumnTrace CyclicSteinbergRotationTrace
open CyclicPrincipalSeriesRowFactorization (rowShape)
open Conductor.UnramifiedPrincipalSeries (IsResidueCardinality)
open Conductor.OrderedUnramifiedProductComparison (data_ord)

universe u v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

set_option hygiene false

local notation "K" => F.Carrier
local notation "T" => F.canonicalTopologicalData
local notation "S" => LocalFieldData.ofInstances K
local notation "ϖ" => Units.mk0 (π : K) (coe_uniformizer_ne_zero hπ)

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1600000 in
private theorem centeredProduct_unitarizable {N n r : ℕ} (h : N = r * n) (hn : 0 < n)
    (hr : 0 < r) (ζ : ℂˣ) (hζ : ‖(ζ : ℂ)‖ = 1) :
    IsUnitarizable (centeredSteinbergProduct.{u, v} F h hn hr ζ) := by
  have hN : 0 < N := h.symm ▸ Nat.mul_pos hr hn
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  let B := rowShape h
  let St := steinberg.{u, v} F d
  let factors (j : Fin B.length) := St.twist ((T).determinantUnramifiedCharacter (d + 1) (ζ ^ j.val))
    ((T).isOpen_ker_determinantUnramifiedCharacter (d + 1) (ζ ^ j.val))
  obtain ⟨hI, hSq⟩ := steinberg_properties F d
  have hSt := glSquareIntegrableUnitarity p F T (d + 1) (Nat.succ_pos d) _ _ hI hSq
  have hU (j : Fin B.length) : IsUnitarizable (factors j).representation := by
    have hz : ‖((ζ ^ j.val : ℂˣ) : ℂ)‖ = 1 := by
      rw [Units.val_pow_eq_pow_val, norm_pow, hζ, one_pow]
    exact (isUnitarizable_twist_iff _
      ((T).norm_determinantUnramifiedCharacter (d + 1) _ hz) _).mpr hSt
  have e : (((T).normalizedProductInductionFunctor B).obj factors).representation.Equiv
      (inducedSteinberg.{u, v} F h ζ) :=
    ((T).normalizedProductInductionObjEquiv B factors).trans
      ((T).normalizedProductInducedEquiv B (fun _ => Representation.Equiv.refl _))
  exact (isUnitarizable_iff_of_equiv e).mp
    (glNormalizedProductInductionUnitarity.{u, v} p F T (m + 1) (Nat.succ_pos m) B factors hU)

open Classical in
/-- The signed rotation pairings identify the germ distributions with the traces
of the operators induced from the column-normalized block intertwiners. -/
def CyclicPartitionGermNormalizationStatement [MeasurableSpace K] [BorelSpace K]
    {s m r e q : ℕ} (hN : e * (r * s) = m + 1) (hr : 0 < r) (he : 0 < e)
    {π : 𝒪[K]} (hπ : Irreducible π)
    (_hϖ : Iwasawa.IsUniformizingElement (valuation K) ϖ)
    (_hq : IsResidueCardinality (F := K) q) (κ : Kˣ →* Circle) (hκ : Continuous κ)
    (μF : Measure K) [μF.IsAddHaarMeasure]
    (μG : Measure (GeneralLinear (m + 1) K)) [μG.IsHaarMeasure] : Prop :=
  FML.ord K (ϖ : K) = 1 →
  μF.real (𝒪[K] : Set K) = 1 →
  μG (standardMaximalCompact K (m + 1)) = 1 →
  (∀ a, κ a = 1 ↔ (r : ℤ) ∣ (T).ord (a : K)) →
  let ζ := Circle.toUnits (κ ϖ)
  let P (β : s.Partition) := partitionSteinbergProduct.{u, v} F (partitionBlockShape β) hN hr he ζ
  ∀ (hP : ∀ β, IsAdmissible (P β)) (D : ∀ _β, Module.End ℂ _),
    (∀ β, IsKappaIntertwiner κ (P β) (D β)) →
    ∀ (k : ℤ), IsCoprime k (e : ℤ) →
      (∀ (values : s.Partition → ℂ) (α : BlockShape s),
        ∑ β, values β * twistedDistribution μG (P β) (hP β) (D β)
          (rotationCosetTest hπ (repeatShape (scaleShape α r (r * s) rfl hr) e (m + 1) hN)
            (k * (r * s : ℕ))) =
          (-1 : ℂ) ^ (((m + 1 : ℕ) : ℤ) * k - k * s) * howeGermShapePairing values α) →
      ∀ β : s.Partition,
        let b := partitionBlockShape β
        let B := scaleShape (scaleShape b r (r * s) rfl hr) e (m + 1) hN he
        let R := blockSteinbergProduct.{u, v} F b he hr ζ
        ∃ (hR : ∀ j, IsAdmissible (R j)) (A : ∀ _j, Module.End ℂ _)
          (hA : ∀ j, IsKappaIntertwiner κ (R j) (A j)),
          (∀ j, ∀ x ∈ fixedVectors (R j) (J0 K (fun a : Fin (B.size j) => a.val / r)), A j x = x) ∧
          twistedDistribution μG (P β) (hP β) (D β) =
            twistedDistribution μG (P β) (isAdmissible_normalizedProductInduced B R hR)
              (inducedKappaIntertwiner B κ hκ R A hA)

open Classical in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5500000 in
theorem cyclicPartitionGermNormalization [MeasurableSpace K] [BorelSpace K]
    {s m r e q : ℕ} (hN : e * (r * s) = m + 1) (hr : 0 < r) (he : 0 < e)
    {π : 𝒪[K]} (hπ : Irreducible π)
    (hϖ : Iwasawa.IsUniformizingElement (valuation K) ϖ)
    (hq : IsResidueCardinality (F := K) q) (κ : Kˣ →* Circle) (hκ : Continuous κ)
    (μF : Measure K) [μF.IsAddHaarMeasure]
    (μG : Measure (GeneralLinear (m + 1) K)) [μG.IsHaarMeasure] :
    CyclicPartitionGermNormalizationStatement.{u, v} F hN hr he hπ hϖ hq κ hκ μF μG := by
  intro hord hμF hμG hker ζ P hP D hD k hk hpair β b B R
  let μi (j : Fin b.length) := glHaar K (B.size j)
  have hmass (j : Fin b.length) : μi j (standardMaximalCompact K (B.size j)) = 1 :=
    glHaar_integralGL _ _
  have hshape (j : Fin b.length) : B.size j = r * (e * b.size j) :=
    Nat.mul_left_comm e r (b.size j)
  have hblocks (j : Fin b.length) :
      ∃ (hR : IsAdmissible (R j)) (A : Module.End ℂ _), IsKappaIntertwiner κ (R j) A ∧
        ∀ x ∈ fixedVectors (R j) (J0 K (fun a : Fin (B.size j) => a.val / r)), A x = x := by
    obtain ⟨hR, A, hA, hfix, _, _⟩ := cyclicSteinbergOrderSliceAtRank.{u, v} F hπ (hshape j)
      (Nat.mul_pos he (b.positive j)) hr hϖ hq κ μF (μi j) hord hμF (hmass j) hker
    exact ⟨hR, A, hA, hfix⟩
  choose hR A hA hfix using hblocks
  let I := inducedKappaIntertwiner B κ hκ R A hA
  let hQ := isAdmissible_normalizedProductInduced B R hR
  have hI : IsKappaIntertwiner κ (P β) I :=
    ⟨inducedKappaIntertwiner_ne_zero B κ hκ R hR A hA, inducedKappaIntertwiner_comp B κ hκ R A hA⟩
  have hϖord : (T).ord (ϖ : K) = 1 :=
    (data_ord (F := K) hϖ ϖ).trans (Conductor.UnramifiedPrincipalSeries.ord_uniformizer hϖ)
  have hprim : IsPrimitiveRoot (ζ : ℂ) r := (kappaUniformizerParameter F ϖ hϖord r hr κ hker).2.2.2
  have hκ₀ (a : Kˣ) (ha : valuation K (a : K) = 1) : κ a = 1 := by
    have ho : (T).ord (a : K) = 0 := (ord_eq_zero_iff_valuation_eq_one a).mpr ha
    exact (hker a).mpr (ho ▸ dvd_zero (r : ℤ))
  let R₀ (j : Fin B.length) := centeredSteinbergProductObj.{u, v} F (hshape j)
    (Nat.mul_pos he (b.positive j)) hr ζ
  have hunitary (j : Fin B.length) :
      (R₀ j).representation.IsIrreducible ∧ IsUnitarizable (R₀ j).representation :=
    ⟨(centeredCyclicSteinbergProperties.{u, v} F (hshape j) (Nat.mul_pos he (b.positive j)) hr
        hπ hϖ hord hq κ hκ₀ hprim μF hμF).1,
      centeredProduct_unitarizable F (hshape j) (Nat.mul_pos he (b.positive j)) hr ζ
        (Circle.norm_coe _)⟩
  have hirr₀ := (bernsteinUnitaryProductIrreducibility.{u, v} F T (m + 1) B R₀ hunitary).1
  obtain ⟨e₀⟩ := nonempty_equiv_toLocalFieldData_normalizedProductInduced T B R
  have hirr : (P β).IsIrreducible := (isIrreducible_iff_of_equiv
    (((T).normalizedProductInductionObjEquiv B R₀).trans e₀)).mp hirr₀
  obtain ⟨z, hz⟩ := exists_twistedDistribution_eq_smul_of_equiv_characterTwist μG
    ((Circle.toUnits.comp κ).comp determinant) hQ hirr (hP β) (Representation.Equiv.refl (P β))
    (hI.twistEquiv hirr) ((hD β).twistEquiv hirr)
  rw [IsKappaIntertwiner.twistEquiv_toLinearMap, IsKappaIntertwiner.twistEquiv_toLinearMap] at hz
  let value : s.Partition → ℂ := Pi.single β 1
  obtain ⟨α, ha⟩ : ∃ α, howeGermShapePairing value α ≠ 0 := by
    by_contra! hzero
    have heq : howeGermShapePairing value = howeGermShapePairing (0 : s.Partition → ℂ) := by
      funext α
      simpa only [howeGermShapePairing, Pi.zero_apply, zero_mul, Finset.sum_const_zero] using hzero α
    have h := congrFun (howeGermShapePairing_injective s heq) β
    simp [value] at h
  let f := rotationCosetTest hπ (repeatShape (scaleShape α r (r * s) rfl hr) e (m + 1) hN)
    (k * (r * s : ℕ))
  let sign := (-1 : ℂ) ^ (((m + 1 : ℕ) : ℤ) * k - k * s)
  have hold : twistedDistribution μG (P β) (hP β) (D β) f =
      sign * howeGermShapePairing value α := by
    rw [← hpair value α]
    simp [value, Pi.single_apply, Finset.sum_ite_eq', f]
  have hnew : twistedDistribution μG (P β) hQ I f =
      sign * howeGermShapePairing value α := by
    have ht := cyclicPartitionRotationNormalization.{u, v} F b hN hr he hπ hϖ hq κ hκ μF μG
      hord hμF hμG hker hR A hA hfix α k hk
    have hcount : howeGermShapePairing value α =
        ((Finset.univ.filter fun a : Tables α b => ∀ i j, a.1 i j ≤ 1).card : ℂ) := by
      rw [card_binaryTables_eq_incidenceCount]
      change howeGermShapePairing value α =
        (incidenceCount (partitionColumnSizes β) (Finsupp.equivFunOnFinite.symm α.size) : ℂ)
      simp [howeGermShapePairing, value, Pi.single_apply, Finset.sum_ite_eq']
    calc
      _ = ((Finset.univ.filter fun a : Tables α b => ∀ i j, a.1 i j ≤ 1).card : ℂ) * sign := ht
      _ = _ := by rw [hcount, mul_comm]
  have hne : (twistedDistribution μG (P β) hQ I) f ≠ 0 := by
    rw [hnew]
    exact mul_ne_zero (zpow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ha
  have hz₁ : z = 1 := by
    have h := congrArg (fun M : Distribution (GeneralLinear (m + 1) K) => M f) hz
    change (twistedDistribution μG (P β) (hP β) (D β)) f =
      z * (twistedDistribution μG (P β) hQ I) f at h
    exact mul_right_cancel₀ hne (h.symm.trans ((hold.trans hnew.symm).trans (one_mul _).symm))
  rw [hz₁, one_smul] at hz
  exact ⟨hR, A, hA, hfix, hz⟩

end Langlands.BaseChange
