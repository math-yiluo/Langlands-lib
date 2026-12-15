import Langlands.Covering.KazhdanPatterson.KPCellExponentMatch
import Langlands.Covering.KazhdanPatterson.KPSphericalJacquetCharacter
import Langlands.BaseChange.RegularElementaryJacquetTraceProof

/-! # Linear regular-cell exponents and the normalized Borel Jacquet multiset -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.BlockShape GeneralLinear.Iwasawa Unramified BaseChange
open Correspondence JacquetLanglands Conductor Jacquet
open scoped NNReal

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{0} p) {r : ℕ}
  {V : Type} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (GeneralLinear (r + 1) F.Carrier) V)

local notation "B" => singletons (r + 1)
local notation "D" => F.canonicalTopologicalData
set_option quotPrecheck false in
local notation "M" => (B).leviSubgroup F.Carrier
set_option quotPrecheck false in
local notation "N" => (B).unipotentSubgroup F.Carrier
set_option quotPrecheck false in
local notation "I" => (B).leviCongruenceOpenSubgroup F.Carrier
set_option quotPrecheck false in
local notation "hMN" => (B).leviSubgroup_le_normalizer_unipotentSubgroup F.Carrier

/-- Identify normalized integral fixed vectors with the fixed space used in the
regular-cell trace. The modulus is trivial on the integral diagonal. -/
def kpCellBorelEquiv : borelJacquetIntegralFixed F ρ ≃ₗ[ℂ]
    fixedVectors (Jacquet.action ρ N M hMN) ((I).toSubgroup.comap (M).subtype) :=
  let e : borelJacquetFixed F ρ ≃ₗ[ℂ] borelJacquetIntegralFixed F ρ :=
    LinearEquiv.ofEq _ _ (borelJacquetNormalization p F r V ρ)
  e.symm.trans (borelJacquetFixedEquiv F ρ)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
theorem kpCellBorelEquiv_conj (a : Fin (r + 1) → F.Carrierˣ) (ν : Fin (r + 1) → ℤ)
    (ha : ∀ i, (D).ord (a i : F.Carrier) = ν i) :
    (kpCellBorelEquiv F ρ).conj
      (((D).leviHalfModulus B (singletonLevi F.Carrier a) : ℂ) •
        borelJacquetLatticeAction F ρ (Multiplicative.ofAdd ν)) =
      elementaryJacquetAction ρ N M hMN (I).toSubgroup (kpCellDiagonal a) := by
  let e := kpCellBorelEquiv F ρ
  let t := singletonLevi F.Carrier a
  let T := borelJacquetLatticeAction F ρ (Multiplicative.ofAdd ν)
  have he : (B).leviEquiv F.Carrier t = (kpCellDiagonal a).val :=
    Subtype.ext (leviEmbedding_singletonLevi_eq_diagonalUnits a)
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply]
  apply Subtype.ext
  change (B).jacquetModuleEquiv ρ (((D).leviHalfModulus (B) t : ℂ) •
    (T x).val) = Jacquet.action ρ N M hMN (kpCellDiagonal a).val ((B).jacquetModuleEquiv ρ x.val)
  rw [← he, show (T x).val = _ from
    borelJacquetLatticeAction_apply_eq_of_ord F ρ _ a ha x]
  exact (congrArg ((B).jacquetModuleEquiv ρ)
    (unnormalizedBorelJacquet_eq_half_smul F ρ t x.val).symm).trans
    (Parabolic.jacquetModuleEquiv_leviCoinvariants F (B) V ρ t x.val)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- For an order-one uniformizer the regular-cell lattice gives the intrinsic
normalized Borel Jacquet exponents, with their full multiplicities. -/
theorem kpCellExponents_eq_borelJacquetMultiset (hρ : IsAdmissible ρ) {ϖ : F.Carrierˣ}
    (hϖ : ValuativeRel.valuation F.Carrier (ϖ : F.Carrier) < 1)
    (hOrd : (D).ord (ϖ : F.Carrier) = 1) :
    kpCellExponents hϖ ρ hρ = borelJacquetMultiset F ρ := by
  apply kpCellCharacterSum_injective
  funext w
  let a := uniformizerDiagonal ϖ w.val
  have ha (i) : (D).ord (a i : F.Carrier) = w.val i := by
    change (D).ord ((ϖ ^ w.val i : F.Carrierˣ) : F.Carrier) = _
    rw [Units.val_zpow_eq_zpow_val, (D).ord_zpow, hOrd, mul_one]
  have hs : (kpDiagonalHalfModulus F.Carrier a : ℂ) =
      ((D).leviHalfModulus B (singletonLevi F.Carrier a) : ℂ) := by
    rw [kpDiagonalHalfModulus_eq_sqrt_leviModulus, (D).leviHalfModulus_apply]
    rfl
  have htuple (c : Fin (r + 1) → ℂˣ) : tupleWeightCharacter c (Multiplicative.ofAdd w.val) =
      ∏ i, (c i : ℂ) ^ w.val i := by
    change ((∏ i, c i ^ w.val i : ℂˣ) : ℂ) = _
    simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val]
  unfold kpCellCharacterSum kpCellExponents
  rw [← trace_eq_kpLatticeExponents, kpCellLattice_trace, pow_one, kpNormalizedCellTrace]
  change ((kpDiagonalHalfModulus F.Carrier a)⁻¹ : ℝ) * LinearMap.trace ℂ _
    (elementaryJacquetAction ρ N M hMN (I).toSubgroup (kpCellDiagonal a)) = _
  rw [← kpCellBorelEquiv_conj F ρ a w.val ha, LinearMap.trace_conj', map_smul,
    smul_eq_mul, Complex.ofReal_inv, hs, inv_mul_cancel_left₀ (Units.ne_zero _),
    borelJacquetWeightTrace p F r V ρ (finiteDimensional_borelJacquetIntegralFixed F ρ hρ) w.val]
  simp only [htuple]

end Langlands.KazhdanPatterson
