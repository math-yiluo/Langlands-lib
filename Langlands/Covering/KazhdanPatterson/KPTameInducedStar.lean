import Langlands.Covering.KazhdanPatterson.KPTameTorusDegree
import Langlands.Covering.KazhdanPatterson.KPCoverInducedCharacterFormulaProof
import Langlands.Covering.KazhdanPatterson.KPDiagonalStarSign
import Langlands.Covering.KazhdanPatterson.KPHeckeIntegralConjugation
import Langlands.Covering.KazhdanPatterson.KPSplitHeckeIntegralGeometry
import Langlands.BaseChange.LeviClassSystem

/-! # The induced character at regular star lifts for tame tuples -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.BlockShape GeneralLinear.Iwasawa JacquetLanglands KTheory BaseChange
open NormalizedTwoCocycle.Extension (projection sectionMap)

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n k : ℕ}

/-- The diagonal character sum weighted by the relative discriminants at the
indicated powers. The characters are evaluated before taking powers. -/
def kpTupleLeviSum (χ : Fin r → Fˣ →* ℂˣ) (d : Fin k → Fin r → Fˣ) (m : ℕ) : ℂ :=
  ∑ j, relativeDiscriminantWeight (singletons r) (singletonLevi F (d j ^ m)) *
    ∏ i, (χ i (d j i) : ℂ)

variable [NeZero n] (hn : (n : F) ≠ 0) (hζ : (primitiveRoots n F).Nonempty)
  (K : CentralTwoCocycle (GeneralLinear (r+1) F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
  (hK : ∀ t u : Fin (r+1) → Fˣ, K (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u)

local notation "σ" => K.pointwiseMul (determinantTwist (r := r+1) H c)

variable {D : LocalSplitData (projection (K.pointwiseMul (determinantTwist (r := r+1) H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  {P : KPPrincipalSeriesCharacter (K.pointwiseMul (determinantTwist (r := r+1) H c)) D ε}
  {p : ℕ} [Fact p.Prime] {E : PadicField.{0} p}
  {e : E.Carrier ≃+* F} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {hσ : ∀ a b : Fin (r+1) → Fˣ,
    (K.pointwiseMul (determinantTwist (r := r+1) H c)) (diagonalUnits a, diagonalUnits b) = torusPairing H c a b}
  {z : Fin (r+1) → ℂˣ}

include hH hK in
/-- Compute the genuine character using any complete list of torus classes
for the regular power, with simultaneous diagonalizations of its root. -/
theorem IsKPTameTupleSeries.inducedStar (hP : IsKPTameTupleSeries E e σ D H c hA hσ ε z P)
    (hcop : Int.gcd (n : ℤ) (((r+1 : ℕ) : ℤ) * (1 + 2 * c) - 1) = 1)
    (x : GeneralLinear (r+1) F) (hr : IsRegularSemisimple (x ^ n))
    (d : Fin k → Fin (r+1) → Fˣ)
    (hd : IsLeviClassSystem (singletons (r+1)) (x ^ n) (fun j => singletonLevi F (d j ^ n)))
    (g : Fin k → GeneralLinear (r+1) F) (hg : ∀ j, (g j)⁻¹ * x * g j = diagonalUnits (d j)) :
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := LocalFieldTopology.generalLinear_t2Space F (r+1)
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r+1)
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    HasCharacterValue (P.principalSeries hn).obj.representation
      (P.isAdmissible_principalSeries hn) (kpTwistedStarMap hn K H c x)
      ((n : ℂ) ^ (r+1) * kpTupleLeviSum (fun i => kpTransportCharacter E e (z i)) d n) := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r+1)
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  have : LocallyCompactSpace (leviPreimage (singletons (r+1)) σ) :=
    (kpParabolicTriple σ D hn (singletons (r+1))).closed_M.locallyCompactSpace
  have := P.finiteDimensional_torusRepresentation hn
  have hg' (j) : (g j)⁻¹ * x ^ n * g j = diagonalUnits (d j ^ n) := by
    rw [map_pow, ← hg]
    simpa only [inv_inv] using (conj_pow (a := (g j)⁻¹) (b := x) (i := n)).symm
  let a := fun j => (n : ℂ) ^ (r+1) * ∏ i, (kpTransportCharacter E e (z i) (d j i) : ℂ)
  have hs : (n : ℂ) ^ (r+1) * kpTupleLeviSum (fun i => kpTransportCharacter E e (z i)) d n =
      ∑ j, relativeDiscriminantWeight (singletons (r+1)) (singletonLevi F (d j ^ n)) * a j := by
    rw [kpTupleLeviSum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [hs]
  refine kpCoverInducedCharacterFormula F n hn (r+1) (Nat.succ_pos r) (singletons (r+1))
    σ D ε P.torusRepresentation (P.isAdmissible_torusRepresentation hn) (x ^ n) hr _
    (projection_kpTwistedStarMap hn K H c x) k _ hd g
    (fun j => (hg' j).trans (leviEmbedding_singletonLevi_eq_diagonalUnits _).symm) a ?_
  intro j
  have hi := (kp_isRegularSemisimple_diagonalUnits_iff (d j ^ n)).mp
    ((hg' j) ▸ isRegularSemisimple_conj hr (g j))
  have he : (sectionMap σ (g j))⁻¹ * kpTwistedStarMap hn K H c x * sectionMap σ (g j) =
      ((kpTorusPowerSection σ H c n hA hσ (d j)).val : (σ).Extension) := by
    rw [← kpTwistedStarMap_conj hn K H c, hg, kpTwistedStarMap_diagonalUnits hn hζ hA K H c hH hK _ hi,
      kpTorusPowerSection_apply_coe]
  have ht := hasCharacterValue_trace P.torusRepresentation.obj.representation
    (P.isAdmissible_torusRepresentation hn) (kpTorusPowerSection σ H c n hA hσ (d j)).val
  rw [hP.torus_trace hn hcop] at ht
  convert ht using 1
  exact Subtype.ext he

end Langlands.KazhdanPatterson
