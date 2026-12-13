import Langlands.Covering.KazhdanPatterson.KPRankTwoPrincipalStarValue
import Langlands.Covering.KazhdanPatterson.KPRankTwoTorusDegree
import Langlands.Covering.KazhdanPatterson.KPCoverInducedCharacterFormulaStatement
import Langlands.Covering.KazhdanPatterson.KPNormalizedWeylIntertwiningProof
import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesInterpolation

/-! # The lift of an irreducible principal series in rank two -/

noncomputable section

namespace Langlands.KazhdanPatterson.KPPrincipalSeriesCharacter

open GeneralLinear GeneralLinear.BlockShape GeneralLinear.Iwasawa JacquetLanglands KTheory
open NormalizedTwoCocycle.Extension (projection sectionMap)

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} [NeZero n] (hn : (n : F) ≠ 0) (hζ : (primitiveRoots n F).Nonempty)
  (K : CentralTwoCocycle (GeneralLinear 2 F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
  (hK : ∀ t u : Fin 2 → Fˣ, K (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u)


variable {D : LocalSplitData (projection (K.pointwiseMul (determinantTwist H 0)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (P : KPPrincipalSeriesCharacter (K.pointwiseMul (determinantTwist H 0)) D ε)
  (hσ : ∀ t u : Fin 2 → Fˣ, (K.pointwiseMul (determinantTwist H 0)) (diagonalUnits t, diagonalUnits u) =
    torusPairing H 0 t u)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)


/-- The normalized ordinary principal series associated to the characters of the two
central power sections. -/
abbrev rankTwoTransfer := rankTwoLinearPrincipal (P.rankTwoParameter H hσ hA)

variable (hInd : KPCoverInducedCharacterFormulaStatement.{0,0})

include hInd hH hK in
/-- The induced character formula gives the predicted values on the entire regular
power locus, independently of irreducibility. -/
theorem rankTwo_principal_star (x : GeneralLinear 2 F) (hr : IsRegularSemisimple (x ^ n)) :
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := LocalFieldTopology.generalLinear_t2Space F 2
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F 2
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F 2
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    ∃ a : ℂ, HasCharacterValue (P.principalSeries hn).obj.representation
      (P.isAdmissible_principalSeries hn) (kpTwistedStarMap hn K H 0 x) a ∧
        IsRankTwoPrincipalStarValue n (P.rankTwoParameter H hσ hA) x a := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F 2
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F 2
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F 2
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  let σ := K.pointwiseMul (determinantTwist H 0)
  have : LocallyCompactSpace (leviPreimage (singletons 2) σ) :=
    (kpParabolicTriple σ D hn (singletons 2)).closed_M.locallyCompactSpace
  have := P.finiteDimensional_torusRepresentation hn
  have hf := hInd F n hn 2 (by decide) (singletons 2) σ D ε P.torusRepresentation
    (P.isAdmissible_torusRepresentation hn) (x ^ n) hr _ (projection_kpTwistedStarMap hn K H 0 x)
  have hsplit (g : GeneralLinear 2 F) (d : Fin 2 → Fˣ) (hx : x = g⁻¹ * diagonalUnits d * g)
      (hd : Function.Injective (d ^ n)) :
      ∃ a : ℂ, HasCharacterValue (P.principalSeries hn).obj.representation
        (P.isAdmissible_principalSeries hn) (kpTwistedStarMap hn K H 0 x) a ∧
        (kpWeylDiscriminantFactor (x ^ n) : ℂ) * a =
          ((powMonoidHom n : Fˣ →* Fˣ).range.index : ℂ) *
            rankTwoWeylNumerator (P.rankTwoParameter H hσ hA 0) (P.rankTwoParameter H hσ hA 1) d := by
    have hx' : x ^ n = g⁻¹ * diagonalUnits (d ^ n) * g := by
      rw [hx, map_pow]
      simpa only [inv_inv] using (conj_pow (a := g⁻¹) (b := diagonalUnits d) (i := n))
    let w (j : Fin 2) := g⁻¹ * permutation 2 F (rankTwoOrder j)
    let a (j : Fin 2) := ((powMonoidHom n : Fˣ →* Fˣ).range.index : ℂ) *
      ((P.rankTwoParameter H hσ hA 0 (d (rankTwoOrder j 0)) : ℂ) *
        (P.rankTwoParameter H hσ hA 1 (d (rankTwoOrder j 1)) : ℂ))
    refine ⟨_, hf 2 (rankTwoLeviClasses (d ^ n)) (hx'.symm ▸ rankTwo_isLeviClassSystem g _ hd)
      w (fun j => by rw [hx']; exact rankTwoLeviClasses_conj g _ j) a ?_, ?_⟩
    · intro j
      have hw : (w j)⁻¹ * x * w j = diagonalUnits (d ∘ rankTwoOrder j) := by
        rw [hx]
        exact (rankTwoLeviClasses_conj g d j).trans (leviEmbedding_singletonLevi_eq_diagonalUnits _)
      have hi : Function.Injective ((d ∘ rankTwoOrder j) ^ n) := hd.comp (rankTwoOrder j).injective
      have he : (sectionMap σ (w j))⁻¹ * kpTwistedStarMap hn K H 0 x * sectionMap σ (w j) =
          ((kpTorusPowerSection σ H 0 n hA hσ (d ∘ rankTwoOrder j)).val : σ.Extension) := by
        rw [← kpTwistedStarMap_conj hn K H 0, hw,
          kpTwistedStarMap_diagonalUnits hn hζ hA K H 0 hH hK _ hi, kpTorusPowerSection_apply_coe]
      have ht := hasCharacterValue_trace P.torusRepresentation.obj.representation
        (P.isAdmissible_torusRepresentation hn) (kpTorusPowerSection σ H 0 n hA hσ
          (d ∘ rankTwoOrder j)).val
      rw [P.rankTwo_torus_trace H hσ (hilbertNormResiduePairing_skew hζ hH)
        (hilbertNormResiduePairing_radical hζ hH) hn hA] at ht
      convert ht using 1
      exact Subtype.ext he
      rfl
    · rw [hx', rankTwoLeviClasses_weight g _ hd a]
      simp [a, rankTwoWeylNumerator, rankTwoOrder, mul_add, mul_comm]
  have hnonsplit (h : ¬∃ (g : GeneralLinear 2 F) (d : Fin 2 → Fˣ), x ^ n = g⁻¹ * diagonalUnits d * g) :
      HasCharacterValue (P.principalSeries hn).obj.representation (P.isAdmissible_principalSeries hn)
        (kpTwistedStarMap hn K H 0 x) 0 := by
    have hz := hf 0 Fin.elim0 (rankTwo_isLeviClassSystem_empty _ h) Fin.elim0 (fun j => Fin.elim0 j)
      Fin.elim0 (fun j => Fin.elim0 j)
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hz
    exact hz
  have hv : ∃ a : ℂ, HasCharacterValue (P.principalSeries hn).obj.representation
      (P.isAdmissible_principalSeries hn) (kpTwistedStarMap hn K H 0 x) a := by
    by_cases h : ∃ (g : GeneralLinear 2 F) (d : Fin 2 → Fˣ), x ^ n = g⁻¹ * diagonalUnits d * g
    · obtain ⟨g, d, he⟩ := h
      obtain ⟨e, hx, hi⟩ := rankTwo_split_of_regular_power x n hr g d he
      obtain ⟨a, ha, _⟩ := hsplit g e hx hi
      exact ⟨a, ha⟩
    · exact ⟨0, hnonsplit h⟩
  obtain ⟨a, ha⟩ := hv
  refine ⟨a, ha, ?_, fun h => ha.unique (hnonsplit h)⟩
  intro g d hx hd
  obtain ⟨b, hb, he⟩ := hsplit g d hx hd
  rw [ha.unique hb, he, ite_eq_left ⟨P.rankTwoParameter_root H hσ hA 0, P.rankTwoParameter_root H hσ hA 1⟩]

include hInd hH hK in
/-- Under the covered induced character formula, the ordinary transfer is a lift
whenever the genuine and ordinary principal series are irreducible. -/
theorem isKPCharacterLift_rankTwoTransfer
    (hi : letI := D.topology; (P.principalSeries hn).obj.representation.IsIrreducible)
    (hπ : (P.rankTwoTransfer K H hσ hA).IsIrreducible) :
    letI := D.topology
    IsKPCharacterLift hn K H 0 D ε (P.principalSeries hn).obj.representation
      (P.rankTwoTransfer K H hσ hA) := by
  let := D.topology
  apply (isKPCharacterLift_rankTwoLinearPrincipal_iff hn hζ K H hH hK ε _
    (P.rankTwoParameter_open H hσ hn hA) D _ hi (P.principalSeries hn).property hπ
    (P.isAdmissible_principalSeries hn)).mpr
  exact rankTwo_principal_star hn hζ K H hH hK P hσ hA hInd

end Langlands.KazhdanPatterson.KPPrincipalSeriesCharacter
