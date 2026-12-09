import Langlands.BaseChange.Unitary.KottwitzFixedPointTransport
import Langlands.BaseChange.Unitary.KottwitzUnitOrbitFormula
import Langlands.BaseChange.RegularTransferMeasures

/-! Equality of the unit orbital integrals by transport of the stabilizer masses. -/

noncomputable section

namespace Langlands.BaseChange.Unitary

open Langlands.QuotientIntegration Langlands.TraceFormula
open MeasureTheory MeasureTheory.Measure Topology
open scoped ENNReal KottwitzBorel

universe u

namespace KottwitzLevel

variable {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
variable (D : KottwitzLevel A) (t : KottwitzTwist D.l)
variable {γ : D.G} {δ : D.GE}

local notation "CG" => D.ordinaryCentralizer γ
local notation "CE" => D.centralizer t δ
local notation "θG" => MonoidHom.id D.G
local notation "θE" => MulEquiv.toMonoidHom (D.theta t)

private def centralizerHomeomorph (c : A) (f : CG ≃* CE)
    (hf : ∀ h : CG, ((f h : D.GE) : A) = c * ((h : D.G) : A) * c⁻¹) : CG ≃ₜ* CE where
  toMulEquiv := f
  continuous_toFun := by
    have he : IsEmbedding (fun h : CE => h.val.val) := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
    apply he.continuous_iff.mpr
    change Continuous (fun h : CG => (f h).val.val)
    simp_rw [hf]
    fun_prop
  continuous_invFun := by
    have he : IsEmbedding (fun h : CG => h.val.val) := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
    apply he.continuous_iff.mpr
    have hi (h : CE) : (f.symm h).val.val = c⁻¹ * h.val.val * c := by
      have hh := hf (f.symm h)
      rw [f.apply_symm_apply] at hh
      rw [hh]
      group
    change Continuous (fun h : CE => (f.symm h).val.val)
    simp_rw [hi]
    fun_prop

variable [T2Space A] [LocallyCompactSpace D.GE] [SecondCountableTopology D.GE]

set_option maxHeartbeats 800000 in
private theorem unitMatching_of_equiv (hσ : Continuous D.σ) (ko : IsOpen (D.KE : Set D.GE))
    (kc : IsCompact (D.KE : Set D.GE))
    (e : D.ordinaryFixedCosets γ ≃ D.twistedCosets t δ) (f : CG ≃ₜ* CE)
    (he : ∀ (h : CG) (x : D.ordinaryFixedCosets γ), e (h • x) = f h • e x) :
    D.unitMatching t γ δ ko f := by
  intro μG μE _ _ m _ _
  dsimp only
  intro νG νE hνG hνE hμG hμE
  let mE := Measure.map f m
  let : IsMulRightInvariant mE := isMulRightInvariant_map f m
  let : IsHaarMeasure mE := f.isHaarMeasure_map m
  have hG := D.isClosedEmbedding_includeFixed hσ
  let : LocallyCompactSpace D.G := hG.locallyCompactSpace
  let : SecondCountableTopology D.G := hG.isEmbedding.secondCountableTopology
  have hCG : IsClosed (CG : Set D.G) := isClosed_twistedCentralizer θG continuous_id γ
  have hCE : IsClosed (CE : Set D.GE) := isClosed_twistedCentralizer θE (D.continuous_theta t hσ) δ
  let : LocallyCompactSpace CG := hCG.locallyCompactSpace
  let : LocallyCompactSpace CE := hCE.locallyCompactSpace
  let : SecondCountableTopology CG := IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology CE := IsEmbedding.subtypeVal.secondCountableTopology
  let : μG.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  let : μE.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  let : m.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  let : mE.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  let KG := D.openK ko
  let KE := D.openKE ko
  have hKG : IsCompact (KG : Set D.G) := D.isCompact_openK hσ ko kc
  have hθG : ∀ k ∈ KG, θG k ∈ KG := fun _ h => h
  have hθE : ∀ k ∈ KE, θE k ∈ KE := D.theta_mem_KE t
  have hformulaG := unitOrbitFormula_of_compatible θG γ KG hθG hKG hCG μG m νG hνG hμG
  have hformulaE := unitOrbitFormula_of_compatible θE δ KE hθE kc hCE μE mE νE hνE hμE
  let qG := unitDoubleCosetsEquiv θG γ KG hθG
  let qE := unitDoubleCosetsEquiv θE δ KE hθE
  let orbitEquiv := equivOrbitQuotients e f.toMulEquiv he
  let dEquiv := qG.trans (orbitEquiv.trans qE.symm)
  have hterms (d : compactOpenTwistedDoubleCosets θG γ KG) :
      (m {h : CG | d.val.out⁻¹ * (h : D.G) * d.val.out ∈ KG})⁻¹ =
        (mE {h : CE | (dEquiv d).val.out⁻¹ * (h : D.GE) * (dEquiv d).val.out ∈ KE})⁻¹ := by
    let x := d.val.out
    let xcos : D.ordinaryFixedCosets γ := fixedCosetOfRep θG γ KG.toSubgroup x d.property
    obtain ⟨y, hy, hy'⟩ := (e xcos).property
    let ycos : D.twistedCosets t δ := fixedCosetOfRep θE δ KE.toSubgroup y hy'
    have hexy : ycos = e xcos := Subtype.ext hy
    let d' : compactOpenTwistedDoubleCosets θE δ KE :=
      ⟨DoubleCoset.mk CE KE.toSubgroup y, (compactOpenTwistedDoubleCosets_mk_iff θE δ KE hθE y).mpr hy'⟩
    have hd' : dEquiv d = d' := by
      apply qE.injective
      have h₁ : qE (dEquiv d) = orbitEquiv (qG d) := qE.apply_symm_apply _
      have h₂ : orbitEquiv (qG d) = Quotient.mk (MulAction.orbitRel CE (D.twistedCosets t δ)) (e xcos) := rfl
      have h₃ : qE d' = Quotient.mk (MulAction.orbitRel CE (D.twistedCosets t δ)) ycos :=
        unitDoubleCosetsEquiv_rep θE δ KE hθE y hy'
      exact h₁.trans (h₂.trans ((congrArg (Quotient.mk (MulAction.orbitRel CE _)) hexy.symm).trans h₃.symm))
    have hstab : mE {h : CE | y⁻¹ * (h : D.GE) * y ∈ KE} = m {h : CG | x⁻¹ * (h : D.G) * x ∈ KG} := by
      have hyOpen := isOpen_compactOpenOrbitStabilizer CE KE y
      have hm : Measurable (f : CG → CE) := f.continuous.measurable
      change Measure.map (f : CG → CE) m _ = _
      rw [Measure.map_apply hm hyOpen.measurableSet]
      congr 1
      ext h
      change y⁻¹ * (f h : D.GE) * y ∈ KE.toSubgroup ↔ x⁻¹ * (h : D.G) * x ∈ KG.toSubgroup
      rw [← smul_fixes_fixedCosetOfRep_iff θE δ KE.toSubgroup y hy',
        ← smul_fixes_fixedCosetOfRep_iff θG γ KG.toSubgroup x d.property]
      change f h • ycos = ycos ↔ h • xcos = xcos
      rw [hexy]
      constructor
      · intro hh
        exact e.injective ((he h xcos).trans hh)
      · intro hh
        exact (he h xcos).symm.trans (congrArg e hh)
    calc
      _ = (mE {h : CE | y⁻¹ * (h : D.GE) * y ∈ KE})⁻¹ := by rw [hstab]
      _ = νE (compactOpenDoubleCoset CE KE d'.val) :=
        (unitDoubleCoset_mass θE δ KE kc hCE μE mE νE hνE hμE y).symm
      _ = νE (compactOpenDoubleCoset CE KE (DoubleCoset.mk CE KE.toSubgroup (dEquiv d).val.out)) := by
        rw [DoubleCoset.out_eq', hd']
      _ = _ := unitDoubleCoset_mass θE δ KE kc hCE μE mE νE hνE hμE (dEquiv d).val.out
  have hs : unitStabilizerSum θG γ KG m = unitStabilizerSum θE δ KE mE := by
    unfold unitStabilizerSum
    exact (tsum_congr hterms).trans (dEquiv.tsum_eq (fun d =>
      (mE {h : CE | d.val.out⁻¹ * (h : D.GE) * d.val.out ∈ KE})⁻¹))
  refine ⟨hformulaG, hformulaE, ?_, ?_⟩
  · exact hformulaG.1.trans ((congrArg (fun a : ℝ≥0∞ => (a.toReal : ℂ)) hs).trans hformulaE.1.symm)
  · have hfin : unitStabilizerSum θG γ KG m ≠ ∞ ↔ unitStabilizerSum θE δ KE mE ≠ ∞ := by rw [hs]
    exact hformulaG.2.1.trans (hfin.trans hformulaE.2.1.symm)

end KottwitzLevel

/-- Kottwitz's equality of unit orbital integrals, including the orbit sum,
integrability and vanishing assertions. -/
theorem kottwitzUnitOrbitalIntegral_eq : KottwitzUnitOrbitalIntegralStatement.{u} := by
  intro A _ D t _ _ _ _ _ hσ kc ko
  have hG := D.isClosedEmbedding_includeFixed hσ
  refine ⟨hG.isClosed_range, (D.openK ko).isOpen, D.isCompact_openK hσ ko kc,
    fun γ => unitVanishing_of_no_fixedCosets (MonoidHom.id D.G) γ (D.openK ko),
    fun δ => unitVanishing_of_no_fixedCosets (D.theta t).toMonoidHom δ (D.openKE ko), ?_⟩
  intro γ δ c hc
  obtain ⟨e, f, _, hf, he⟩ := D.fixedPointTransport_of_corresponds t hc
  let F := D.centralizerHomeomorph t c f hf
  exact ⟨F, hf, D.unitMatching_of_equiv t hσ ko kc e F he⟩

end Langlands.BaseChange.Unitary
