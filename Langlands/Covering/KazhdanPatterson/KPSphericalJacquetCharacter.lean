import Langlands.BaseChange.BorelJacquetNormalization
import Langlands.BaseChange.BorelJacquetWeightTrace
import Langlands.Representation.OrbitSpan
import Langlands.Representation.Unramified.StandardHeckeSum
import Langlands.Representation.Jacquet.SphericalBorelJacquet
import Langlands.Representation.Jacquet.LocalCharacterComparison
import Langlands.Representation.Parabolic.NormalizedJacquetAdmissibilityProof
import Langlands.Representation.Jacquet.PrincipalLevelBorelStableImage

/-! # Spherical character values in a strict diagonal chamber -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.BlockShape GeneralLinear.Iwasawa Unramified BaseChange
open Correspondence JacquetLanglands Conductor

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {p : ℕ} [Fact p.Prime] (F : PadicField p) {r : ℕ}
  {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ (GeneralLinear (r + 1) F.Carrier) V}

local notation "B" => singletons (r + 1)
local notation "D" => F.canonicalTopologicalData

set_option maxHeartbeats 800000 in
/-- The integral diagonal fixes the entire Borel Jacquet module of an irreducible
spherical representation. -/
theorem kp_borelJacquetIntegralFixed_eq_top (hi : ρ.IsIrreducible)
    (hs : fixedVectors ρ (sphericalSubgroup F r) ≠ ⊥) :
    borelJacquetIntegralFixed F ρ = ⊤ := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hs
  rw [← borelJacquetNormalization p F r V ρ]
  let q := (B).jacquetMk ρ
  suffices h : (⊤ : Submodule ℂ V) ≤ (borelJacquetFixed F ρ).comap q by
    refine eq_top_iff.mpr fun y _ => ?_
    obtain ⟨v, rfl⟩ := (B).jacquetMk_surjective ρ y
    exact h (show v ∈ (⊤ : Submodule ℂ V) from trivial)
  rw [← span_range_orbit_eq_top hi hx0, Submodule.span_le]
  rintro _ ⟨g, rfl⟩
  obtain ⟨u, hu, ν, k, hk, rfl⟩ := exists_iwasawa (uniformizerUnit_isUniformizingElement F) g
  let a := fun i => (D).uniformizerUnit ^ ν i
  let t := singletonLevi F.Carrier a
  let J := Parabolic.leviCoinvariants B (ρ.comp ((B).parabolic F.Carrier).subtype)
  have he : q (ρ (u * torus (D).uniformizerUnit ν * k) x) = J t (q x) := by
    rw [map_mul, Module.End.mul_apply, show ρ k x = x from hx ⟨k, hk⟩,
      map_mul, Module.End.mul_apply]
    have hq (w : V) : q (ρ u w) = q w :=
      Jacquet.mk_apply_subgroup (ρ.comp ((B).parabolic F.Carrier).subtype)
        ((B).unipotentRadical F.Carrier) (upperUnipotentEquivRadical F.Carrier ⟨u, hu⟩) w
    rw [hq, show torus (D).uniformizerUnit ν = (B).leviEmbedding F.Carrier t from
      (leviEmbedding_singletonLevi_eq_diagonalUnits F a).symm]
    rfl
  change q _ ∈ borelJacquetFixed F ρ
  rw [he]
  intro m
  have hm : J m.val (q x) = q x := congrArg q (show ρ ((B).leviEmbedding F.Carrier m.val) x = x
    from hx ⟨_, m.property⟩)
  change J m.val (J t (q x)) = J t (q x)
  have ht : Commute t m.val := (B).blockScalarLevi_commute F.Carrier a m.val
  rw [← Module.End.mul_apply, ← map_mul, ← ht.eq, map_mul, Module.End.mul_apply, hm]

/-- The full Borel Jacquet quotient of a smooth spherical representation is nonzero. -/
theorem kp_borelJacquet_nontrivial (ha : IsSmooth ρ)
    (hs : fixedVectors ρ (sphericalSubgroup F r) ≠ ⊥) :
    Nontrivial ((B).JacquetModule ρ) := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hs
  have hK : (principalLevelOpenSubgroup F.Carrier r 0).toSubgroup = sphericalSubgroup F r :=
    principalLevelSubgroup_zero F.Carrier r
  obtain ⟨y, hy⟩ := Jacquet.sphericalBorelJacquet_fixed_nonzero ρ ha
    ⟨x, hx0, by rw [hK]; exact hx⟩
  let : Nontrivial (Jacquet.Coinvariants ρ ((B).unipotentSubgroup F.Carrier)) :=
    ⟨⟨y.val, 0, fun he => hy (Subtype.ext he)⟩⟩
  exact ((B).jacquetModuleEquiv ρ).symm.injective.nontrivial

open scoped NNReal

/-- The diagonal character expression obtained by restoring the half-modulus
to the normalized Borel Jacquet weight sum. -/
def kpSphericalChamberTrace (ρ : Representation ℂ (GeneralLinear (r + 1) F.Carrier) V)
    (ν : Fin (r + 1) → ℤ) : ℂ :=
  (Real.sqrt (((D).residueCardinality : ℝ) ^ (-regularElementaryRho ν)) : ℂ) *
    ((borelJacquetMultiset F ρ).map (fun b => ∏ i, (b i : ℂ) ^ ν i)).sum

local instance (n : ℕ) : NonarchimedeanGroup (GeneralLinear n F.Carrier) :=
  (D).generalLinearNonarchimedean n

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- On a diagonal with strictly decreasing orders, the character is the
half-modulus times the sum of the normalized Jacquet weights. -/
theorem kp_spherical_character (ha : IsAdmissible ρ) (hi : ρ.IsIrreducible)
    (hs : fixedVectors ρ (sphericalSubgroup F r) ≠ ⊥)
    (a : Fin (r + 1) → F.Carrierˣ) (ν : Fin (r + 1) → ℤ) (hν : StrictAnti ν)
    (haν : ∀ i, (D).ord (a i : F.Carrier) = ν i)
    {c : ℂ} (hc : HasCharacterValue ρ ha (diagonalUnits a) c) :
    c = kpSphericalChamberTrace F ρ ν := by
  unfold kpSphericalChamberTrace
  have hmono : StrictMono fun i => ValuativeRel.valuation F.Carrier (a i : F.Carrier) := by
    intro i j hij
    have h := hν hij
    rw [← haν, ← haν] at h
    change -WithZero.log ((D).discreteValuation (a j : F.Carrier)) <
      -WithZero.log ((D).discreteValuation (a i : F.Carrier)) at h
    rw [neg_lt_neg_iff, WithZero.log_lt_log ((D).discreteValuation.ne_zero_iff.mpr (a i).ne_zero)
      ((D).discreteValuation.ne_zero_iff.mpr (a j).ne_zero)] at h
    exact (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F.Carrier).toOrderIso.lt_iff_lt.mp h
  let M := (B).leviSubgroup F.Carrier
  let N := (B).unipotentSubgroup F.Carrier
  let hMN := (B).leviSubgroup_le_normalizer_unipotentSubgroup F.Carrier
  let e : borelJacquetIntegralFixed F ρ ≃ₗ[ℂ] Jacquet.Coinvariants ρ N :=
    ((LinearEquiv.ofEq _ _ (kp_borelJacquetIntegralFixed_eq_top F hi hs)).trans
      Submodule.topEquiv).trans ((B).jacquetModuleEquiv ρ)
  let := finiteDimensional_borelJacquetIntegralFixed F ρ ha
  let := e.finiteDimensional
  let J := Jacquet.action ρ N M hMN
  have hJ : IsAdmissible J := isAdmissible_of_finiteDimensional (Jacquet.isSmooth_action ρ N M hMN ha.1)
  have hM := (B).isClosed_leviSubgroup F.Carrier
  let : LocallyCompactSpace M := hM.locallyCompactSpace
  let t := singletonLevi F.Carrier a
  let m := (B).leviEquiv F.Carrier t
  have hm : m.val = diagonalUnits a := leviEmbedding_singletonLevi_eq_diagonalUnits F a
  have hc' : c = LinearMap.trace ℂ (Jacquet.Coinvariants ρ N) (J m) := by
    rw [← hm] at hc
    refine Jacquet.characterValue_eq_of_iwahoriContractions (ρ := ρ) ha
      (Nbar := (B).oppositeUnipotentSubgroup F.Carrier) hM hMN hJ m ?_ hc
      (hasCharacterValue_trace J hJ m)
    intro O hO h1
    obtain ⟨l, hl, hsub⟩ := exists_pos_principalLevelOpenSubgroup_subset F.Carrier r (hO.mem_nhds h1)
    refine ⟨_, isCompact_principalLevelOpenSubgroup F.Carrier r l, hsub, ?_⟩
    rw [hm]
    exact Jacquet.principalLevelBorelContraction a hmono hl
  let T := borelJacquetLatticeAction F ρ (Multiplicative.ofAdd ν)
  have hConj : e.conj (((D).leviHalfModulus (B) t : ℂ) • T) = J m := by
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply]
    change (B).jacquetModuleEquiv ρ (((D).leviHalfModulus (B) t : ℂ) •
      (T x).val) = _
    rw [show (T x).val = _ from
      borelJacquetLatticeAction_apply_eq_of_ord F ρ _ a haν x]
    exact (congrArg ((B).jacquetModuleEquiv ρ)
      (unnormalizedBorelJacquet_eq_half_smul F ρ t x.val).symm).trans
      (Parabolic.jacquetModuleEquiv_leviCoinvariants F (B) V ρ t x.val)
  rw [hc', ← hConj, LinearMap.trace_conj', map_smul, smul_eq_mul]
  have hScalar : ((D).leviHalfModulus (B) t : ℂ) =
      (Real.sqrt (((D).residueCardinality : ℝ) ^ (-regularElementaryRho ν)) : ℂ) := by
    rw [(D).leviHalfModulus_apply, Real.coe_sqrt]
    change (Real.sqrt ((((D).leviModulus (B) (singletonLevi F.Carrier a) : ℝ≥0) : ℝ)) : ℂ) = _
    rw [leviModulus_singletonLevi_of_ord F a ν haν]
  exact congrArg₂ (· * ·) hScalar (borelJacquetWeightTrace p F r V ρ inferInstance ν)

end Langlands.KazhdanPatterson
