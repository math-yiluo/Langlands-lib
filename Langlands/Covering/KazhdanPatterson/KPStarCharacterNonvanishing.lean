import Langlands.Covering.KazhdanPatterson.KPStarCharacterDeterminationReductionProof
import Langlands.Covering.KazhdanPatterson.KPRankTwoPrincipalStarValue
import Langlands.Representation.Character.ProportionalSeparation

/-! # Nonvanishing of genuine characters on star lifts -/

noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory JacquetLanglands KTheory Classification
open NormalizedTwoCocycle.Extension (projection)
open GeneralLinear.Iwasawa (diagonalUnits)

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n r : ℕ} (hn : (n : F) ≠ 0)

/-- The character has a nonzero value at the star of some element with regular power. -/
def HasNonzeroKPStarValue
    (K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (D : LocalSplitData (projection (K.pointwiseMul (determinantTwist H c))))
    {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
    (L : KPGenuineSmoothRep.{0, 0} (K.pointwiseMul (determinantTwist H c)) D.topology ε)
    (hL : letI := D.topology; IsAdmissible L.obj.representation) : Prop :=
  letI := D.topology
  haveI := D.isTopologicalGroup
  haveI := LocalFieldTopology.generalLinear_t2Space F r
  haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  haveI := D.t2Space
  haveI := D.locallyCompactSpace
  haveI := D.totallyDisconnectedSpace
  ∃ x : GeneralLinear r F, IsRegularSemisimple (x ^ n) ∧
    ∃ a : ℂ, a ≠ 0 ∧ HasCharacterValue L.obj.representation hL (kpTwistedStarMap hn K H c x) a

variable [NeZero n] (hζ : (primitiveRoots n F).Nonempty)

/-- Good regular support and the local character theorem imply star nonvanishing. -/
theorem hasNonzeroKPStarValue_of_support [CharZero F] (support : KPGoodRegularSupportStatement)
    (localChar : KPCharacterLocalIntegrabilityStatement)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
    (hr : 0 < r) (c : ℤ)
    (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
    (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F)
    (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) :
    let K := steinbergKPCocycle hc ψ n hn hA H 0
    let G := K.pointwiseMul (determinantTwist H c)
    ∀ (D : LocalSplitData (projection G)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      (ω : Subgroup.center G.Extension →* ℂˣ),
    letI := D.topology
    ∀ (L : KPGenuineSmoothRep.{0, 0} G D.topology ε) (hL : IsAdmissible L.obj.representation),
      L.obj.IsIrreducible → HasScalarCharacter L.obj.representation (Subgroup.center G.Extension).subtype ω →
        HasNonzeroKPStarValue hn K H c D L hL := by
  intro K G D ε ω
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  let : MeasurableSpace G.Extension := borel _
  have : BorelSpace G.Extension := ⟨rfl⟩
  intro L hL hi hω
  obtain ⟨Θ, hΘ, val, -⟩ := localChar F n hζ hn hA H hH r hr c hc ψ hψ D L.obj
    L.obj.representation hL hi
  let μ : Measure G.Extension := Measure.haar
  obtain ⟨f, hf⟩ := CharacterSeparation.exists_distribution_ne_zero μ hL hi
  have hex : ∃ g : G.Extension, IsRegularSemisimple (projection G g) ∧ Θ g ≠ 0 := by
    by_contra! h
    apply hf
    rw [(hΘ μ).2 f]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_regularSemisimple_projection G D hn μ] with g hg
    rw [h g hg, mul_zero, Pi.zero_apply]
  obtain ⟨g, hg, hne⟩ := hex
  have hgood := isGoodCoverElement_of_character_ne_zero L (val g hg) hne
  obtain ⟨z, x, hz, hx⟩ := support F n hζ hn hA H hH r hr c hc ψ hψ g hg hgood
  let s := kpTwistedStarMap hn K H c x
  have hs : projection G s = x ^ n := projection_kpTwistedStarMap hn K H c x
  have hm : g * s⁻¹ * z.val⁻¹ ∈ Subgroup.center G.Extension := by
    apply G.ker_projection_le_center
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, map_inv, hs, hz,
      mul_inv_cancel_right, mul_inv_cancel]
  let w : Subgroup.center G.Extension := ⟨g * s⁻¹, by
    simpa only [inv_mul_cancel_right] using (Subgroup.center G.Extension).mul_mem hm z.property⟩
  have hval := val s (hs.symm ▸ hx)
  refine ⟨x, hx, Θ s, ?_, hval⟩
  have ht := BaseChange.hasCharacterValue_mul_left_of_scalar hval (hω w)
  rw [show (Subgroup.center G.Extension).subtype w * s = g from inv_mul_cancel_right _ _] at ht
  rw [(val g hg).unique ht] at hne
  exact right_ne_zero_of_mul hne

/-- If an ordinary irreducible principal series admits a lift with a nonzero star value,
both inducing characters are trivial on the roots of unity of order dividing `n`. -/
theorem IsKPCharacterLift.rankTwo_trivial_on_roots
    (K : CentralTwoCocycle (GeneralLinear 2 F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
    (hK : ∀ t u : Fin 2 → Fˣ, K (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u)
    (D : LocalSplitData (projection (K.pointwiseMul (determinantTwist H 0))))
    {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
    (L : KPGenuineSmoothRep.{0, 0} (K.pointwiseMul (determinantTwist H 0)) D.topology ε)
    (hL : letI := D.topology; IsAdmissible L.obj.representation)
    (χ : Fin 2 → Fˣ →* ℂˣ) (hχ : ∀ i, IsOpen ((χ i).ker : Set Fˣ))
    (h : letI := D.topology; IsKPCharacterLift hn K H 0 D ε L.obj.representation
      (rankTwoLinearPrincipal χ)) (hne : HasNonzeroKPStarValue hn K H 0 D L hL) :
    ∀ i (z : rootsOfUnity n F), χ i z.val = 1 := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F 2
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F 2
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F 2
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  obtain ⟨x, hr, a, ha, hv⟩ := hne
  obtain ⟨b, hb, he⟩ := (isKPCharacterLift_rankTwoLinearPrincipal_iff hn hζ K H hH hK ε χ hχ D
    _ h.1 h.2.1 h.2.2.1 hL).mp h x hr
  have hb0 : b ≠ 0 := hv.unique hb ▸ ha
  have hs : ∃ (g : GeneralLinear 2 F) (d : Fin 2 → Fˣ), x ^ n = g⁻¹ * diagonalUnits d * g :=
    Classical.byContradiction fun hns => hb0 (he.2 hns)
  obtain ⟨g, d, heq⟩ := hs
  obtain ⟨e, hx, hi⟩ := rankTwo_split_of_regular_power x n hr g d heq
  have hw := he.1 g e hx hi
  split at hw
  · rename_i hroot
    intro i
    fin_cases i
    · exact hroot.1
    · exact hroot.2
  · exact False.elim (mul_ne_zero (Complex.ofReal_ne_zero.mpr (kpWeylDiscriminantFactor_pos hr).ne') hb0 hw)

end Langlands.KazhdanPatterson
