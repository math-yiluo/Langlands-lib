import Langlands.Covering.KazhdanPatterson.KPFixedLevelInduction
import Langlands.Covering.KazhdanPatterson.KPCellBorelExponents
import Langlands.BaseChange.UnramifiedWeylJacquetSupport.OppositeOrder
import Langlands.Representation.Parabolic.NormalizedJacquetExactnessProof

/-! # Opposite Borel Jacquet weights in admissible representations -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.BlockShape Unramified BaseChange BaseChange.WeylJacquet
open Correspondence JacquetLanglands Langlands.SmoothRep Jacquet

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{0} p) {r : ℕ}
local notation "B" => singletons (r + 1)
local notation "D" => F.canonicalTopologicalData
set_option quotPrecheck false in
local notation "I" => (B).leviCongruenceOpenSubgroup F.Carrier
local notation "K" => sphericalOpenSubgroup F r

variable (A : Langlands.SmoothRep.{0,0,0} ℂ (GeneralLinear (r + 1) F.Carrier)) (z : Fin (r + 1) → ℂˣ)

/-- The normalized Jacquet multiplicity of a tuple on a smooth representation. -/
def kpJacquetCount : ℕ := borelJacquetMultiplicity F A.representation z

open Classical in
theorem kpJacquetCount_eq (hA : A.IsAdmissible) :
    kpJacquetCount F A z = (borelJacquetMultiset F A.representation).count z :=
  (count_borelJacquetMultiset F _ hA z).symm

set_option maxHeartbeats 800000 in
theorem kpJacquetCount_add (hA : A.IsAdmissible) (S : Subrepresentation A.representation) :
    kpJacquetCount F A z = kpJacquetCount F (A.subrepresentation S) z +
      kpJacquetCount F (A.quotient S) z := by
  let i := hom (A.subtype S)
  let q := hom (A.mkQ S)
  have he : LinearMap.range i.toLinearMap = LinearMap.ker q.toLinearMap := by
    change LinearMap.range S.toSubmodule.subtype = LinearMap.ker S.toSubmodule.mkQ
    rw [Submodule.range_subtype, Submodule.ker_mkQ]
  obtain ⟨hi, hex, hq⟩ := (D).normalizedJacquetMap_exact B i q A.isSmooth
    (A.subtype_injective S) (A.mkQ_surjective S) he
  let hdim : FiniteDimensional ℂ (fixedVectors ((D).normalizedJacquet B A.representation)
      (borelIntegralDiagonal F r)) := finiteDimensional_borelJacquetIntegralFixed F A.representation hA
  exact @finrank_torusWeightSpace_exact _ _ F r _ _ _ _ _ _ _ _ _ _ _ _ hdim
    ((D).isSmooth_normalizedJacquet B A.isSmooth)
    ((D).normalizedJacquetMap B i) ((D).normalizedJacquetMap B q) hi hq hex z

set_option maxHeartbeats 800000 in
theorem kpJacquetCount_vanish_of_level_zero {ϖ : F.Carrierˣ}
    (hϖ : ValuativeRel.valuation F.Carrier (ϖ : F.Carrier) < 1)
    (hA : A.IsAdmissible) (hI : kpLevelDimension I A = 0) : kpJacquetCount F A z = 0 := by
  let := hA.2 I
  have hsub : Subsingleton (fixedVectors A.representation (I).toSubgroup) :=
    (Module.finrank_eq_zero_iff_of_free ℂ _).mp hI
  let w : StrictWeight (r+1) := ⟨fun i => -(i.val : ℤ), fun _ _ h =>
    neg_lt_neg (Int.ofNat_lt.mpr (Fin.lt_def.mp h))⟩
  have hs := fixedJacquetMap_surjective_of_iwahoriContraction A.representation A.isSmooth
    ((B).isCompact_leviCongruenceOpenSubgroup F.Carrier)
    (kpRegularCell_contraction (kpCell_strict hϖ w))
    ((B).leviSubgroup_le_normalizer_unipotentSubgroup F.Carrier) (hA.2 I)
  let e := kpCellBorelEquiv F A.representation
  have : Subsingleton (borelJacquetIntegralFixed F A.representation) := by
    constructor
    intro x y
    apply e.injective
    obtain ⟨u, hu⟩ := hs (e x)
    obtain ⟨v, hv⟩ := hs (e y)
    rw [← hu, ← hv, Subsingleton.elim u v]
  change Module.finrank ℂ (borelJacquetWeightSpace F A.representation z) = 0
  exact Module.finrank_zero_of_subsingleton

set_option maxHeartbeats 800000 in
/-- Even for a reducible admissible representation, an opposite-order weight
requires a nonzero spherical fixed vector. -/
theorem kpJacquetCount_vanish_of_spherical_zero {ϖ : F.Carrierˣ}
    (hϖ : ValuativeRel.valuation F.Carrier (ϖ : F.Carrier) < 1)
    (hA : A.IsAdmissible) (ho : IsOppositeWeightOrder z) :
    kpLevelDimension K A = 0 → kpJacquetCount F A z = 0 := by
  classical
  let hc := compactOpen_cofinal F D (r+1)
  refine kpFixedLevelInduction I ((B).isCompact_leviCongruenceOpenSubgroup F.Carrier) hc A
    (fun W => kpLevelDimension K W = 0 → kpJacquetCount F W z = 0) ?_ ?_ ?_ hA
  · intro W hW hI _
    exact kpJacquetCount_vanish_of_level_zero F W z hϖ hW hI
  · intro W hW hi hK
    rw [kpJacquetCount_eq F W z hW]
    apply Multiset.count_eq_zero.mpr
    intro hz
    have hs := spherical_of_opposite_borelJacquet_weight F
      (r := r) (⟨W, hi, hW⟩ : AutomorphicObject F r.succPNat) hz ho
    let := hW.2 K
    let : Nontrivial (fixedVectors W.representation (K).toSubgroup) :=
      Submodule.nontrivial_iff_ne_bot.mpr hs
    exact (Module.finrank_pos (R := ℂ) (M := fixedVectors W.representation (K).toSubgroup)).ne' hK
  · intro W hW S hu hq hK
    rw [kpLevelDimension_add K (sphericalOpenSubgroup_isCompact F r) W hW S] at hK
    rw [kpJacquetCount_add F W z hW S, hu (by omega), hq (by omega), add_zero]

end Langlands.KazhdanPatterson
