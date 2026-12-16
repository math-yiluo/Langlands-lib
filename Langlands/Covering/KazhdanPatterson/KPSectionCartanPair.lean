import Langlands.Covering.KazhdanPatterson.KPSectionLinearVector
import Langlands.Analysis.Local.CompactOpenIndexHaarProof

/-! # Strict regular tests realizing the compact Cartan traces -/

noncomputable section
set_option maxHeartbeats 1000000
namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.BlockShape GeneralLinear.Iwasawa JacquetLanglands BaseChange
open NormalizedTwoCocycle.Extension (projection inl)
open KTheory CharZeroLocalField Unramified Correspondence Hecke.TestFunction
open HarmonicAnalysis HarmonicAnalysis.Distribution _root_.MeasureTheory
open scoped Classical
attribute [local instance] trivialCoefficientAction heckeFieldTopology heckeFieldValuativeRel
  heckeFieldLocalField
  LocalFieldTopology.t2Space LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace

section Mass
variable {G C : Type} [Group G] [Group C] [TopologicalSpace G] [IsTopologicalGroup G]

omit [IsTopologicalGroup G] in
theorem LocalSplitData.liftSubgroup_relIndex {q : C →* G} (D : LocalSplitData q)
    (J : OpenSubgroup G) :
    (D.liftSubgroup J).relIndex D.lift.range = J.toSubgroup.relIndex D.base.toSubgroup := by
  rw [LocalSplitData.liftSubgroup, MonoidHom.range_eq_map,
    Subgroup.relIndex_map_map_of_injective _ _ D.lift_injective, Subgroup.relIndex_top_right]
  rfl

private theorem mass_relIndex [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (K I : OpenSubgroup G) (hK : IsCompact (K : Set G)) (h : I.toSubgroup ≤ K.toSubgroup) :
    (μ.real (K : Set G) : ℂ) = (I.toSubgroup.relIndex K.toSubgroup : ℂ) * μ.real (I : Set G) := by
  have he := Haar.relIndex_mul_measure μ K.toSubgroup I.toSubgroup hK K.isOpen I.isOpen h
  change (I.toSubgroup.relIndex K.toSubgroup : ENNReal) * μ (I : Set G) = μ (K : Set G) at he
  rw [Measure.real, Measure.real, ← he, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    Complex.ofReal_mul, Complex.ofReal_natCast]
end Mass

variable {p : ℕ} [Fact p.Prime] (E : PadicField.{0} p) {r n : ℕ}
local notation "F" => E.Carrier
local notation "G" => GeneralLinear (r+1) E.Carrier
local notation "e₀" => RingEquiv.refl E.Carrier
local notation "I" => leviCongruenceOpenSubgroup E.Carrier (singletons (r+1))
local notation "K" => sphericalOpenSubgroup E r

private theorem ordinary_model_refl (A : AutomorphicObject.{0,0} E r.succPNat) :
    kpCellOrdinaryModel E A e₀ continuous_id continuous_id = A.obj.representation := by
  apply MonoidHom.ext
  intro g
  change A.obj.representation (GeneralLinear.fieldEquiv (r+1) e₀ continuous_id continuous_id g) = _
  apply congrArg A.obj.representation
  apply Units.ext
  rfl

variable [NeZero n] [Fintype (rootsOfUnity n E.Carrier)]
  {hn : (n : E.Carrier) ≠ 0} (κ : CentralTwoCocycle (GeneralLinear (r+1) E.Carrier) (rootsOfUnity n E.Carrier))
  (H : E.Carrierˣ →* E.Carrierˣ →* rootsOfUnity n E.Carrier) (c : ℤ)
local notation "σ" => κ.pointwiseMul (determinantTwist H c)
variable (D : LocalSplitData (projection (κ.pointwiseMul (determinantTwist (r := r+1) H c))))
  (hD : IsKPNormalizedIntegralSplitData (κ.pointwiseMul (determinantTwist H c)) D hn)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n E.Carrier))
  (ϖ : E.Carrierˣ) (b : SphericalDominantExponents r)

set_option backward.isDefEq.respectTransparency false in
/-- A strict regular combination with orbital match and with the two Cartan traces
on prescribed families. The Haar measures on the groups can be chosen independently. -/
def IsKPSectionCartanPair (S : Set (AutomorphicObject.{0,0} E r.succPNat))
    (T : Set (KPCellCompetitor σ D ε)) (a : StrictWeight (r+1) →₀ ℂ) : Prop :=
  letI := D.topology
  letI := D.isTopologicalGroup
  letI := D.t2Space
  letI := D.locallyCompactSpace
  letI := D.totallyDisconnectedSpace
  let f := kpInterpolatedCellTest ϖ a
  let ft := kpSectionInterpolatedTest σ D H c ε.val ϖ a
  IsAntiGenuine (inl σ) ε.val ft ∧ KPStarOrbitalMatch hn κ H c f ft ∧
  (∀ [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure], ∀ A ∈ S,
    Character.distribution μ A.obj.representation A.property.2 f =
      Character.distribution μ A.obj.representation A.property.2 (kpSectionLinearCartanTest E ϖ b)) ∧
  (∀ [MeasurableSpace (σ).Extension] [BorelSpace (σ).Extension]
    (ν : Measure (σ).Extension) [ν.IsHaarMeasure], ∀ X ∈ T,
    Character.distribution ν X.val.obj.representation X.property.1 ft =
      Character.distribution ν X.val.obj.representation X.property.1
        (kpSectionCoverCartanTest hD ε.val (uniformizerDiagonal ϖ b.val)))

variable (hζ : (primitiveRoots n E.Carrier).Nonempty)
  (hn1 : LocalField.residueNormalizedAbsoluteValue E.Carrier (n : E.Carrier) = 1)
  (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
  (hκ : ∀ t u : Fin (r+1) → E.Carrierˣ, κ (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u)
  (hnp : n.Coprime (residueChar E.Carrier))
  (hϖ : IsUniformizingElement (ValuativeRel.valuation E.Carrier) ϖ)
  (hgen : HasKPStandardGenerators E.Carrier r ϖ)

set_option backward.isDefEq.respectTransparency false in
include hζ hn1 hH hκ hnp hϖ hgen in
/-- The families need only be finite after restricting to objects with cell-level invariants. -/
theorem exists_kpSectionCartanPair (S : Set (AutomorphicObject.{0,0} E r.succPNat))
    (T : Set (KPCellCompetitor σ D ε))
    (hS : {A ∈ S | Nontrivial (fixedVectors A.obj.representation (I).toSubgroup)}.Finite)
    (hT : letI := D.topology
      {X ∈ T | Nontrivial (fixedVectors X.val.obj.representation (D.liftSubgroup I))}.Finite) :
    ∃ a, IsKPSectionCartanPair E κ H c D hD ε ϖ b S T a := by
  let _ := D.topology
  let _ := D.isTopologicalGroup
  let _ := D.t2Space
  let _ := D.locallyCompactSpace
  let _ := D.totallyDisconnectedSpace
  have hk : D.base.toSubgroup = (K).toSubgroup := by
    rw [hD.1]
    exact (integralSubgroup_eq_entrywise _).symm
  let m := (I).toSubgroup.relIndex (K).toSubgroup
  let B := fun t => (m : ℂ) * kpSectionCartanSpectrum hϖ E e₀ continuous_id continuous_id b t
  have hb : B none = 0 := mul_zero _
  obtain ⟨a, ha, hm, hl, ht⟩ := exists_kpSectionTracePair E e₀ continuous_id continuous_id
    κ H c D hD ε B hζ hn1 hH hκ hnp hϖ hgen hb S T (by simp only [ordinary_model_refl]; exact hS) hT
  refine ⟨a, ha, hm, ?_, ?_⟩
  · intro _ _ μ _ A hA
    have hj := kpCellLevel_le_base σ D hD
    rw [hk] at hj
    have he := hl μ A hA
    simp only [ordinary_model_refl] at he
    rw [he, kpSectionLinearCartanTrace E hϖ b μ A,
      mass_relIndex μ (K) (I) (sphericalOpenSubgroup_isCompact E r) hj]
    dsimp only [B, m]
    ring
  · intro _ _ ν _ X hX
    have hσ : ∀ t u : Fin (r+1) → Fˣ, (σ) (diagonalUnits t, diagonalUnits u) = torusPairing H c t u := by
      intro t u
      rw [CentralTwoCocycle.pointwiseMul_apply, hκ, determinantTwist_apply,
        determinant_diagonalUnits, determinant_diagonalUnits, torusPairing_apply,
        zpow_zero, mul_one, torusPairing_apply]
      rfl
    have hj : D.liftSubgroup (I) ≤ D.lift.range := by
      rintro x ⟨k, _, rfl⟩
      exact ⟨k, rfl⟩
    have hmass : (ν.real (D.lift.range : Set (σ).Extension) : ℂ) =
        (m : ℂ) * ν.real (D.liftSubgroup (I) : Set (σ).Extension) := by
      have hi : (D.liftSubgroup (I)).relIndex D.lift.range = m := by
        rw [D.liftSubgroup_relIndex, hk]
      rw [← hi]
      exact mass_relIndex ν (kpLiftOpenSubgroup σ D) (D.liftOpenSubgroup (I))
        (isCompact_kpLiftOpenSubgroup hD) hj
    rw [ht ν X hX, kpSectionCoverCartanTrace hϖ E e₀ continuous_id continuous_id b hD
      hζ hn1 (fun a => Subtype.ext a.property) H c hH hσ hnp hgen X.val ν X.property.1 X.property.2, hmass]
    dsimp only [B]
    ring

end Langlands.KazhdanPatterson
