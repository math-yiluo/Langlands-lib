import Langlands.Analysis.Local.QuotientMass
import Langlands.Analysis.Local.QuotientNormalizingFunction
import Langlands.HarmonicAnalysis.Distribution.PrincipalOrbitIntegrals
import Langlands.HarmonicAnalysis.UnitConjugation.LieSlicePrincipalAveraging
import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupOrbitalMeasureTransport
import Langlands.TraceFormula.TwistedOrbital

/-! # Orbital vanishing for a group slice with open projected image -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Function MeasureTheory MeasureTheory.Measure QuotientIntegration Set TraceFormula
open _root_.Topology

variable {B : Type*} [Ring B] [TopologicalSpace B] [IsTopologicalRing B] {U : Set B}

/-- The orbit map into an invariant slice on the quotient by the unit centralizer. -/
def sliceOrbitalPoint
    (hInv : ∀ g : Bˣ, ∀ x ∈ U, conjugationHomeomorph g x ∈ U) (x : U) :
    LeftQuotient (conjugationCentralizer x.val) → U :=
  descend _ (fun g => conjugationHomeomorphOn U hInv g⁻¹ x) (by
    intro t g
    have ht : conjugationHomeomorph t.val⁻¹ x.val = x.val := by
      rw [conjugationHomeomorph_eq_smul]
      exact (mem_conjugationCentralizer_iff_smul _ _).mp
        ((conjugationCentralizer x.val).inv_mem t.property)
    apply Subtype.ext
    change conjugationHomeomorph (t.val * g)⁻¹ x.val = conjugationHomeomorph g⁻¹ x.val
    rw [mul_inv_rev, conjugationHomeomorph_mul, ht])

@[simp] theorem sliceOrbitalPoint_mk
    (hInv : ∀ g : Bˣ, ∀ x ∈ U, conjugationHomeomorph g x ∈ U) (x : U) (g : Bˣ) :
    sliceOrbitalPoint hInv x (leftQuotientMap (conjugationCentralizer x.val) g) =
      conjugationHomeomorphOn U hInv g⁻¹ x := rfl

variable {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
  [LocallyCompactSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  [T2Space B] [MeasurableSpace Bˣ]
  (p : H →* Bˣ) (x : U) (γ : E)

local notation "S" => twistedCentralizer (MonoidHom.id E) γ
local notation "T" => conjugationCentralizer x.val
local notation "L" => Subgroup.comap p T

/-- Vanishing of a group orbital integral of a principal fiber average gives
vanishing of the first-coordinate average on the projected subgroup orbit. -/
theorem subgroupOrbitalDistribution_eq_zero_of_groupSliceAveraging
    [MeasurableSpace S] [BorelSpace S] [MeasurableSpace T] [BorelSpace T]
    [MeasurableSpace (LeftQuotient S)] [BorelSpace (LeftQuotient S)]
    [MeasurableSpace (LeftQuotient T)] [BorelSpace (LeftQuotient T)]
    [MeasurableSpace (LeftQuotient L)] [BorelSpace (LeftQuotient L)]
    (j : H →* E) (hj : Continuous j) (hp : Continuous p) (hopen : IsOpenMap p)
    (Γ : Subgroup Bˣ) [Γ.Normal] (hΓ : p.range = Γ)
    (hU : IsClopen U) (hInv : ∀ g : Bˣ, ∀ y ∈ U, conjugationHomeomorph g y ∈ U)
    (μE : Measure E) [μE.IsHaarMeasure] [μE.IsInvInvariant]
    (μH : Measure H) [IsFiniteMeasureOnCompacts μH]
    (μD : Measure Bˣ)
    (μS : Measure S) [μS.IsHaarMeasure] [μS.IsMulRightInvariant]
    (μL : Measure L) [μL.IsHaarMeasure] [μL.IsMulRightInvariant] [μL.Regular]
    (μT : Measure T) [μT.IsMulRightInvariant]
    (νE : Measure (LeftQuotient S)) (νH : Measure (LeftQuotient L))
    (νD : Measure (LeftQuotient T))
    (hνE : IsCompatible S μE μS νE) (hνH : IsCompatible L μH μL νH)
    (hνD : IsCompatible T μD μT νD)
    (hMeasure : μS.map Subtype.val = μL.map (fun t : L => j t.val))
    (hconv : OrbitalIntegralConverges x.val νD)
    (a : SchwartzBruhat (E × U)) (f : SchwartzBruhat E)
    (hFiber : ∀ g : E, f (g⁻¹ * γ * g) =
      ∫ h, a (g⁻¹ * j h, conjugationHomeomorphOn U hInv (p h)⁻¹ x) ∂μH)
    (hZero : orbitalIntegral γ νE f = 0) :
    subgroupOrbitalDistribution x.val Γ νD hconv
      (SchwartzBruhat.extendZero hU.2 (Distribution.partialApplyFst (Distribution.ofMeasure μE) a))
      = 0 := by
  have hS : IsClosed (S : Set E) :=
    isClosed_eq ((continuous_inv.mul continuous_const).mul continuous_id) continuous_const
  have hT : IsClosed (T : Set Bˣ) := by
    change IsClosed {g : Bˣ | g ∈ conjugationCentralizer x.val}
    simp only [mem_conjugationCentralizer_iff]
    exact isClosed_eq (Units.continuous_val.mul continuous_const)
      (continuous_const.mul Units.continuous_val)
  let e := subgroupOrbitQuotientMap p T
  let ξ := sliceOrbitalPoint hInv x ∘ e
  have he : MeasurableEmbedding e :=
    (isOpenEmbedding_subgroupOrbitQuotientMap p T hp hopen).measurableEmbedding
  let : νH.Regular := hνH.regular
  let : νD.Regular := hνD.regular
  let : νD.IsOpenPosMeasure := hνD.isOpenPosMeasure
  obtain ⟨c, hc, hmap⟩ := exists_pos_map_subgroupOrbitQuotientMap p T hp hopen hT Γ hΓ
    μL νH hνH.nonzero hνH.right_invariant νD hνD.right_invariant
  have hmap' : νH.map e = ENNReal.ofReal c • νD.restrict (subgroupOrbitCell T Γ) := hmap
  have hξ (b : SchwartzBruhat U) :
      orbitalIntegrand x.val (SchwartzBruhat.extendZero hU.2 b) =
        fun q => b (sliceOrbitalPoint hInv x q) := by
    funext q
    induction q using Quotient.inductionOn with
    | _ g =>
      rw [orbitalIntegrand_mk]
      have hpoint : ((g⁻¹ : Bˣ) : B) * x.val * (g : B) =
          (conjugationHomeomorphOn U hInv g⁻¹ x).val := by simp
      rw [hpoint, SchwartzBruhat.extendZero_apply_subtype]
      rfl
  have hξconv (b : SchwartzBruhat U) : Integrable (fun q => b (ξ q)) νH := by
    have hb := (hconv (SchwartzBruhat.extendZero hU.2 b)).restrict
      (s := subgroupOrbitCell T Γ)
    rw [hξ] at hb
    exact he.integrable_map_iff.mp
      (hmap'.symm ▸ hb.smul_measure (c := ENNReal.ofReal c) ENNReal.ofReal_ne_top)
  have hf : Continuous (twistedOrbitFunction (MonoidHom.id E) γ f) := by
    apply (leftQuotient_isOpenQuotientMap S).isQuotientMap.continuous_iff.mpr
    exact f.continuous.comp ((continuous_inv.mul continuous_const).mul continuous_id)
  obtain ⟨ρ, _, hρ, _⟩ := exists_continuous_isNormalizingFunction S hS μS
  obtain ⟨_, hi⟩ := SchwartzBruhat.principalOrbitIntegral_eq j hj hS (hT.preimage hp)
    hνE hνH hMeasure hρ ξ hξconv a _ hf.measurable (by
      intro g
      change f (g⁻¹ * γ * g) = _
      simpa only [ξ, e, comp_apply,
        subgroupOrbitQuotientMap_mk, sliceOrbitalPoint_mk] using hFiber g)
  change orbitalIntegral γ νE f = _ at hi
  rw [hZero] at hi
  let b := Distribution.partialApplyFst (Distribution.ofMeasure μE) a
  have hi' : (0 : ℂ) = ∫ q, orbitalIntegrand x.val (SchwartzBruhat.extendZero hU.2 b) q ∂νH.map e := by
    rw [he.integral_map, hξ]
    exact hi
  rw [hmap', integral_smul_measure, ENNReal.toReal_ofReal hc.le] at hi'
  rw [subgroupOrbitalDistribution_apply]
  exact (smul_eq_zero.mp hi'.symm).resolve_left hc.ne'

end Langlands.HarmonicAnalysis.UnitConjugation
