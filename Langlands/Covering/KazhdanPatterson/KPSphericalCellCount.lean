import Langlands.Covering.KazhdanPatterson.KPOppositeJacquetCount
import Langlands.Representation.Unramified.SphericalGenerationReduction
import Langlands.Representation.Unramified.SphericalSpectrumExistenceProof
import Langlands.Representation.Unramified.SphericalConstituentUniquenessProof
import Langlands.BaseChange.UnramifiedWeylJacquetSupport.Weyl

/-! # Spherical detection by one opposite regular-cell exponent -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open GeneralLinear Unramified BaseChange BaseChange.WeylJacquet
open Correspondence Langlands.SmoothRep SphericalExistence Classical

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{0} p) {r : ℕ}
  (A : AutomorphicObject.{0,0} F r.succPNat) {ϖ : F.Carrierˣ}
  (hϖ : ValuativeRel.valuation F.Carrier (ϖ : F.Carrier) < 1)
local notation "K" => sphericalOpenSubgroup F r

/-- The number of permutations preserving an ordered tuple, counted via the
full Weyl multiset of the principal series. -/
def kpWeylCount {n : ℕ} (z : Fin n → ℂˣ) : ℕ := (weylTupleMultiset z).count z

theorem kpWeylCount_ne_zero {n : ℕ} (z : Fin n → ℂˣ) : kpWeylCount z ≠ 0 := by
  apply Multiset.count_ne_zero.mpr
  exact Multiset.mem_map.mpr ⟨Equiv.refl _, Finset.mem_univ _, rfl⟩

include hϖ in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- Every weakly norm-decreasing tuple occurs with its full principal series
multiplicity in a spherical constituent. -/
theorem kpJacquetCount_spherical {a : Fin (r+1) → ℂˣ} (hs : IsSphericalConstituent F a A)
    {z : Fin (r+1) → ℂˣ} (ho : IsOppositeWeightOrder z) :
    kpJacquetCount F (r := r) A.obj z = (weylTupleMultiset a).count z := by
  obtain ⟨hsp, S, q, hq⟩ := hs
  let P := Langlands.SmoothRep.of (principalSeriesOfTuple F a) (isSmooth_principalSeriesOfTuple F a)
  let W := P.subrepresentation S
  let N : Subrepresentation W.representation := q.ker
  let Q := W.quotient N
  let e : Q.representation.Equiv A.obj.representation :=
    Representation.Equiv.mk (q.toLinearMap.quotKerEquivOfSurjective hq) (fun g => by
      apply Submodule.linearMap_qext
      apply LinearMap.ext
      intro v
      exact q.isIntertwining _ _ g v)
  have hP : P.IsAdmissible := principalSeriesOfTuple_isAdmissible F a
  let hc := compactOpen_cofinal F F.canonicalTopologicalData (r+1)
  obtain ⟨hW, hC⟩ := kpLevel_admissible hc P hP S
  obtain ⟨hN, hQ⟩ := kpLevel_admissible hc W hW N
  have hle : kpLevelDimension K P ≤ 1 := by
    have hl := (SphericalGeneration.scalarEvaluation F a).finrank_le_finrank_of_injective
      (SphericalGeneration.scalarEvaluation_injective F a)
    rw [Module.finrank_self] at hl
    exact hl
  have hp : 0 < kpLevelDimension K Q := by
    let := hQ.2 K
    let : Nontrivial (fixedVectors Q.representation (K).toSubgroup) :=
      Submodule.nontrivial_iff_ne_bot.mpr ((fixedVectors_ne_bot_iff_of_equiv e _).mpr hsp)
    exact Module.finrank_pos
  have hu := kpLevelDimension_add K (sphericalOpenSubgroup_isCompact F r) P hP S
  have hv := kpLevelDimension_add K (sphericalOpenSubgroup_isCompact F r) W hW N
  change kpLevelDimension K P = kpLevelDimension K W + kpLevelDimension K (P.quotient S) at hu
  change kpLevelDimension K W = kpLevelDimension K (W.subrepresentation N) + kpLevelDimension K Q at hv
  have hzC := kpJacquetCount_vanish_of_spherical_zero F (P.quotient S) z hϖ hC ho (by omega)
  have hzN := kpJacquetCount_vanish_of_spherical_zero F (W.subrepresentation N) z hϖ hN ho (by omega)
  have hcount : kpJacquetCount F P z = kpJacquetCount F Q z := by
    rw [kpJacquetCount_add F P z hP S, hzC, add_zero]
    change kpJacquetCount F W z = _
    rw [kpJacquetCount_add F W z hW N, hzN, zero_add]
  rw [kpJacquetCount_eq F P z hP, kpJacquetCount_eq F Q z hQ,
    borelJacquetMultiset_eq_of_equiv F hQ e] at hcount
  rw [kpJacquetCount_eq F _ z A.property.2, ← hcount]
  exact congrArg (Multiset.count z) (principalSeries_borelJacquetMultiset F a)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- One opposite tuple detects precisely its spherical parameter, even when
the associated principal series is reducible. -/
theorem kpCellExponents_count_opposite (hOrd : F.canonicalTopologicalData.ord (ϖ : F.Carrier) = 1)
    {z : Fin (r+1) → ℂˣ} (ho : IsOppositeWeightOrder z) :
    (kpCellExponents (r := r) hϖ A.obj.representation A.property.2).count z =
      if HasSphericalSpectrum F A (Eigenvalues.ofTuple z) then kpWeylCount z else 0 := by
  rw [kpCellExponents_eq_borelJacquetMultiset F _ _ hϖ hOrd]
  by_cases hspectrum : HasSphericalSpectrum F A (Eigenvalues.ofTuple z)
  · rw [ite_eq_left hspectrum]
    obtain ⟨a, ha, hs⟩ := hspectrum
    obtain ⟨B, hB⟩ := sphericalConstituentExistence p F r z
    obtain ⟨e⟩ := sphericalConstituentUniqueness p F r a z ha A B hs hB
    rw [← kpJacquetCount_eq F A.obj z A.property.2]
    exact kpJacquetCount_spherical F A hϖ ((isSphericalConstituent_iff_of_equiv F z e).mpr hB) ho
  · rw [ite_eq_right hspectrum]
    apply Multiset.count_eq_zero.mpr
    intro hz
    have hs := spherical_of_opposite_borelJacquet_weight F A hz ho
    obtain ⟨s, a, rfl, hsp, hsub⟩ := sphericalSpectrumExistence p F r A hs
    have hle := borelJacquetMultiset_le_of_subquotient F
      (principalSeriesOfTuple_isAdmissible F a) A.property.2 hsub
    rw [principalSeries_borelJacquetMultiset] at hle
    obtain ⟨w, _, hw⟩ := Multiset.mem_map.mp (Multiset.mem_of_le hle hz)
    exact hspectrum ⟨a, by rw [← hw, Eigenvalues.ofTuple_reindex], hsp, hsub⟩

end Langlands.KazhdanPatterson
