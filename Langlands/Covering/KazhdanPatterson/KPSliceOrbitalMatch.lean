import Langlands.Covering.KazhdanPatterson.KPSemisimpleSlice
import Langlands.Covering.KazhdanPatterson.KPPrincipalSliceMatch
import Langlands.Covering.KazhdanPatterson.KPOrbitalMatchComposition
import Langlands.HarmonicAnalysis.UnitConjugation.SliceRegularSet
import Langlands.HarmonicAnalysis.UnitConjugation.SliceDiscriminantFactor
import Langlands.Group.GL.LeviCentralQuotientMeasure

/-! # Normalized orbital matching through a prescribed semisimple slice -/

noncomputable section
namespace Langlands.KazhdanPatterson

open MeasureTheory QuotientIntegration Filter _root_.Topology HarmonicAnalysis UnitConjugation
open LinearHaarScaling.Internal (absE)
open _root_.Algebra

variable {F A B : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  [Ring A] [Algebra F A] [FiniteDimensional F A] [TopologicalSpace A]
  [IsTopologicalRing A] [MeasurableSpace Aˣ] [BorelSpace Aˣ]
  [Ring B] [Algebra F B] [FiniteDimensional F B] [TopologicalSpace B]
  [IsTopologicalRing B] [MeasurableSpace Bˣ] [BorelSpace Bˣ]

/-- The stabilizer identification in a match is induced by a specified homomorphism. -/
def KPOrbitalMatchVia (i : B →ₐ[F] A) (μA : Measure Aˣ) (μB : Measure Bˣ)
    (g : SchwartzBruhat A) (f : SchwartzBruhat B) (x : B) (y : A) : Prop :=
  ∃ E : conjugationCentralizer x ≃ₜ* conjugationCentralizer y,
    (∀ γ, (E γ).val = Units.map i.toMonoidHom γ.val) ∧ KPOrbitalMatchAt F μA μB g f x y E

private theorem abs_local {D : Type*} [TopologicalSpace D] {a : D → F} (ha : Continuous a)
    (d : D) (hd : a d ≠ 0) : ∀ᶠ x in 𝓝 d, (absE (a x)).toReal = (absE (a d)).toReal := by
  let r := LocalField.residueNormalizedAbsoluteValue F
  have hn : IsNonarchimedean r := LocalField.residueNormalizedAbsoluteValue_add_le_max F
  have hc : Continuous (fun x => r (a x - a d)) :=
    (Plancherel.continuous_residueNormalizedAbsoluteValue F).comp (ha.sub continuous_const)
  have hp : r (a d - a d) < r (a d) := by simpa using r.pos hd
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hp)] with x hx
  simp only [absE_toReal_eq_residueNormalizedAbsoluteValue]
  simpa only [sub_add_cancel] using hn.add_eq_right_of_lt r.map_neg (show r (a x - a d) < r (a d) from hx)

variable [CharZero F] [IsSemisimpleRing A] [IsModuleTopology F A]

local notation "C(" F "," S ")" => Subalgebra.centralizer F {S}

variable {S : A} [IsTopologicalRing (C(F, S))] [MeasurableSpace (C(F, S))ˣ]
  [BorelSpace (C(F, S))ˣ] {U : Set (C(F, S))}

omit [MeasurableSpace Aˣ] [BorelSpace Aˣ] [IsSemisimpleRing A]
    [MeasurableSpace (C(F, S))ˣ] [BorelSpace (C(F, S))ˣ] in
/-- On a neighborhood of the center a single nonzero scalar accounts for the transverse
part of the discriminant. -/
theorem KPSemisimpleSlice.delta (h : KPSemisimpleSlice S U)
    (hs : (_root_.Algebra.lmul F A S).IsSemisimple) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in 𝓝 (⟨S, by simp [Subalgebra.mem_centralizer_iff]⟩ : C(F, S)),
      (x.val ∈ regularSet F A ↔ x ∈ regularSet F (C(F, S))) ∧
      (x.val ∈ regularSet F A → kpLieDelta F x.val = kpLieDelta F x * c) := by
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  let s : C(F, S) := ⟨S, by simp [Subalgebra.mem_centralizer_iff]⟩
  let a := fun x : C(F, S) => (sliceIntertwiner x x).charpoly.coeff 0
  have ha : a s ≠ 0 := by
    apply ((LinearMap.not_hasEigenvalue_zero_tfae (sliceIntertwiner s s)).out 3 6).mpr
    intro w hw
    exact h.injective s h.center (hw.trans (map_zero _).symm)
  have hc := isCompl_centralizer_range_adjoint hs
  have hr := sliceRegularSet F A S hc U ⟨s, h.center⟩ h.clopen.2 h.saturation.2 h.injective
  refine ⟨Real.sqrt (absE (a s)).toReal, Real.sqrt_pos.mpr ?_, ?_⟩
  · rw [absE_toReal_eq_residueNormalizedAbsoluteValue]
    exact (LocalField.residueNormalizedAbsoluteValue F).pos ha
  filter_upwards [h.clopen.2.mem_nhds h.center, abs_local (continuous_sliceDiscriminantFactor S) s ha]
    with x hx he
  refine ⟨hr x hx, fun hX => ?_⟩
  rw [← he]
  exact adjointEtaWeight_slice F hc x (h.injective x hx) hX ((hr x hx).mp hX)

set_option maxHeartbeats 900000 in
/-- Either test may be prescribed, with the same Haar measures and center. -/
theorem KPSemisimpleSlice.match_both (h : KPSemisimpleSlice S U)
    (hs : (_root_.Algebra.lmul F A S).IsSemisimple)
    (μA : Measure Aˣ) [μA.IsHaarMeasure] (μB : Measure (C(F, S))ˣ) [μB.IsHaarMeasure] :
    let s : C(F, S) := ⟨S, by simp [Subalgebra.mem_centralizer_iff]⟩
    let P := fun g f => ∀ᶠ x in 𝓝 s,
      (x.val ∈ regularSet F A ↔ x ∈ regularSet F (C(F, S))) ∧
      (x.val ∈ regularSet F A → KPOrbitalMatchVia (C(F, S)).val μA μB g f x x.val)
    (∀ g, ∃ f, P g f) ∧ (∀ f, ∃ g, P g f) := by
  intro s P
  let B := C(F, S)
  let : T2Space F := LocalFieldTopology.t2Space F
  let : T2Space A := t2Space_of_finiteDimensional F A
  let : LocallyCompactSpace A := locallyCompactSpace_of_finiteDimensional F A
  let : SecondCountableTopology A := secondCountableTopology_of_finiteDimensional F A
  let : TotallyDisconnectedSpace F := LocalFieldTopology.totallyDisconnectedSpace F
  let : TotallyDisconnectedSpace A :=
    (finiteDimensionalCoordinates F A).toHomeomorph.isEmbedding.isTotallyDisconnected_range.mp
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  have hB : IsClosed (B : Set A) := Set.isClosed_centralizer {S}
  let : IsSemisimpleRing B := isSemisimpleRing_centralizer_of_isSemisimple hs
  let : IsModuleTopology F B := UnitConjugation.isModuleTopology_submodule B.toSubmodule
  let : LocallyCompactSpace B := hB.locallyCompactSpace
  let : SecondCountableTopology B := inferInstanceAs (SecondCountableTopology ↥(B : Set A))
  let : LocallyCompactSpace U := h.clopen.2.locallyCompactSpace
  have hValA := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := A)
  have hValB := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := B)
  let : LocallyCompactSpace Aˣ := hValA.locallyCompactSpace
  let : LocallyCompactSpace Bˣ := hValB.locallyCompactSpace
  let : SecondCountableTopology Aˣ := hValA.isEmbedding.secondCountableTopology
  let : SecondCountableTopology Bˣ := hValB.isEmbedding.secondCountableTopology
  let : TotallyDisconnectedSpace Aˣ := hValA.isEmbedding.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  let : μA.IsMulRightInvariant := unitGroupUnimodularity F A μA
  let : μA.IsInvInvariant := Langlands.isInvInvariant_of_isMulRightInvariant μA
  obtain ⟨c, hc, hδ⟩ := h.delta hs
  obtain ⟨ha, hb⟩ := kpPrincipalSliceMatch_both hB h.clopen h.saturation h.openMap h.invariant
    h.transport μA μB
  have hP (g : SchwartzBruhat A) (f : SchwartzBruhat B) (hm : KPPrincipalSliceMatch U μA μB g f) :
      P g ((c : ℂ) • f) := by
    filter_upwards [h.clopen.2.mem_nhds h.center, hδ] with x hx hd
    refine ⟨hd.1, fun hX => ?_⟩
    have ht : ∀ γ ∈ conjugationCentralizer x.val, (γ : A) ∈ B := fun γ hγ =>
      h.transport γ x x hx hx ((mem_conjugationCentralizer_iff_smul _ _).mp hγ)
    let E := sliceConjugationCentralizerEquiv B x ht
    refine ⟨E, fun _ => rfl, KPOrbitalMatchAt.of_compatible (hd.1.mp hX) ?_⟩
    intro _ _ _ _ μH _ _ μJ _ _ νA νB hp hA hB' hconvA hconvB
    let : LocallyCompactSpace (conjugationCentralizer x.val) :=
      (isClosed_conjugationCentralizer x.val).locallyCompactSpace
    let : SecondCountableTopology (conjugationCentralizer x.val) :=
      inferInstanceAs (SecondCountableTopology ↥(conjugationCentralizer x.val : Set Aˣ))
    have he : μH.map Subtype.val = μJ.map (fun t => Units.map B.val.toMonoidHom t.val) := by
      rw [← hp.map_eq, Measure.map_map measurable_subtype_coe hp.measurable]
      rfl
    have hi : orbitalDistribution x.val νA hconvA g = orbitalDistribution x νB hconvB f :=
      (hm.orbital h.clopen.2 x hx μH μJ νA νB hA hB' he hconvB).2
    rw [map_smul, hi, hd.2 hX, mul_smul]
    simp only [Complex.real_smul, smul_eq_mul]
  constructor
  · intro g
    obtain ⟨f, -, hf⟩ := ha g
    exact ⟨_, hP g f hf⟩
  · intro f
    obtain ⟨g, -, hg⟩ := hb ((c : ℂ)⁻¹ • f)
    have hne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    exact ⟨g, by simpa only [smul_inv_smul₀ hne] using hP g _ hg⟩

/-- The two projections are surjective on germs of regular orbital integrals
at any prescribed semisimple element of a nonzero algebra. -/
theorem kpSliceOrbitalMatch [Nontrivial A]
    (hs : (_root_.Algebra.lmul F A S).IsSemisimple)
    (μA : Measure Aˣ) [μA.IsHaarMeasure] (μB : Measure (C(F, S))ˣ) [μB.IsHaarMeasure] :
    let s : C(F, S) := ⟨S, by simp [Subalgebra.mem_centralizer_iff]⟩
    let P := fun g f => ∀ᶠ x in 𝓝 s,
      (x.val ∈ regularSet F A ↔ x ∈ regularSet F (C(F, S))) ∧
      (x.val ∈ regularSet F A → KPOrbitalMatchVia (C(F, S)).val μA μB g f x x.val)
    (∀ g, ∃ f, P g f) ∧ (∀ f, ∃ g, P g f) := by
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  let : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  let : NormedRing A := BaseChange.finiteAlgebraNormedRing F A
  let : NormedAlgebra F A := BaseChange.finiteAlgebraNormedAlgebra F A
  obtain ⟨U, h⟩ := kpSemisimpleSlice_exists F S hs
  exact h.match_both hs μA μB

end Langlands.KazhdanPatterson
