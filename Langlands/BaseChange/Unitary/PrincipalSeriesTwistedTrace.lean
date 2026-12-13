import Langlands.BaseChange.Unitary.PrincipalSeriesJacquetWeights
import Langlands.BaseChange.Unitary.PrincipalSeriesPermutedTrace
import Langlands.Representation.Jacquet.TwistedElementaryTraceProof

/-! # The twisted elementary traces of cyclic principal series subquotients -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Langlands.HarmonicAnalysis
open Langlands.Shimura (CompactOpenLevel)
open Langlands.Group.RelativeWeyl

universe u

namespace Langlands.BaseChange.Unitary.PrincipalSeries.CyclicBorelAction

variable {G : Type u} [Group G] [TopologicalSpace G] {B : BorelData G}
  {σ : CyclicBorelAction B} {V : SmoothRep.{0, u, u} ℂ G} (A : σ.Intertwiner V)

/-- The descended cyclic operator on the unnormalized Jacquet module. -/
def Intertwiner.jacquetAction : Module.End ℂ (B.jacquet V) :=
  let E := Jacquet.Localization.trivialEquiv V.representation B.borel.U B.borel.M
    B.borel.normalizes
  E.toLinearEquiv.symm.conj
    (Jacquet.coinvariantTwist V.representation B.borel.U A.equiv σ.preserves_radical)

theorem Intertwiner.isJacquetAction : σ.IsJacquetAction A A.jacquetAction := by
  intro v
  let E := Jacquet.Localization.trivialEquiv V.representation B.borel.U B.borel.M
    B.borel.normalizes
  exact E.toLinearEquiv.symm_apply_apply (Jacquet.Localization.mk V.representation B.borel.U 1 (A.equiv v))

variable {H : Type*} [Group H] [TopologicalSpace H] {B₀ : BorelData H}
  (N : σ.NormComparison B₀)

theorem NormComparison.pullback_weylCharacter_fixed (χ : B₀.UnramifiedCharacter)
    (w : σ.fixedWeyl) (t : B.borel.M) :
    (N.pullback χ).weylCharacter w.val t =
      χ.weylCharacter (N.fixedEquiv.symm w) (N.norm t) := by
  have he := N.equivariant ((N.fixedEquiv.symm w)⁻¹) t
  rw [map_inv, MulEquiv.apply_symm_apply] at he
  exact congrArg χ.toMonoidHom he

variable [NonarchimedeanGroup G] [LocallyCompactSpace G] [T2Space G]
  [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
  {T : TorusCoordinates B} {T₀ : TorusCoordinates B₀} (R : RootData T) (R₀ : RootData T₀)

local instance levelHaar_isHaarMeasure : B.levelHaar.IsHaarMeasure := by
  unfold BorelData.levelHaar BorelData.compactOpenHaar
  infer_instance

variable {A}

omit [TotallyDisconnectedSpace G] in
theorem twistedElementaryTest_eq_baseChange
    (hcomm : ∀ a ∈ B.borel.M, ∀ b ∈ B.borel.M, a * b = b * a) {t : B.borel.M}
    (hc : Continuous σ.automorphism) (h : IsElementarySupport B σ.automorphism t)
    (hopen : IsOpen (BaseChange.elementarySupport B.level B.borel.M t σ.automorphism)) :
    elementaryTest B h = BaseChange.elementaryTest B.level B.borel.M t σ.automorphism B.levelHaar
      B.borel.closed_M hc hopen := by
  ext x
  rw [elementaryTest_apply]
  change _ = ((B.levelHaar (B.level.subgroup : Set G)).toReal : ℂ)⁻¹ *
    (BaseChange.elementarySupport B.level B.borel.M t σ.automorphism).indicator
      (fun _ => (1 : ℂ)) x
  rw [levelHaar_level, ENNReal.toReal_one, Complex.ofReal_one, inv_one, one_mul,
    elementarySupport_eq_baseChange B hcomm]

include R in
/-- Evaluate the twisted distribution through the action on the whole Jacquet module.
The labels used here only serve to show that the compact part of the torus acts trivially. -/
theorem twistedDistribution_eq_trace_jacquetAction
    (hcomm : ∀ a ∈ B.borel.M, ∀ b ∈ B.borel.M, a * b = b * a)
    (hc : Continuous σ.automorphism) {χ : B.UnramifiedCharacter} {S : Finset B.W}
    (hw : B.HasWeylWeights χ V S) (hV : V.IsAdmissible)
    {J : Module.End ℂ (B.jacquet V)} (hJ : σ.IsJacquetAction A J)
    (t : B.borel.M) (hlevel : ∃ (L : CompactOpenLevel G) (Nbar : Subgroup G),
      Jacquet.IsElementaryTraceLevel B.level L B.borel.U B.borel.M Nbar t σ.automorphism ∧
      (∀ g, σ.automorphism g ∈ L.subgroup ↔ g ∈ L.subgroup) ∧
      (∀ g, σ.automorphism g ∈ Nbar ↔ g ∈ Nbar)) :
    ∃ h : IsElementarySupport B σ.automorphism t,
      twistedDistribution B.levelHaar V.representation hV A.equiv.toLinearMap (elementaryTest B h) =
        Jacquet.elementaryTraceDensity B.borel.U B.borel.M B.borel.closed_U B.borel.normalizes t *
          LinearMap.trace ℂ (B.jacquet V) ((B.jacquet V).ρ t ∘ₗ J) := by
  obtain ⟨L, Nbar, hlev, hL, hNb⟩ := hlevel
  have hopen := hlev.isOpen_elementarySupport
  have hsupp : IsElementarySupport B σ.automorphism t := by
    rw [IsElementarySupport, elementarySupport_eq_baseChange B hcomm]
    exact ⟨hopen, BaseChange.isCompact_elementarySupport _ _ _ _ B.borel.closed_M hc⟩
  refine ⟨hsupp, ?_⟩
  rw [twistedElementaryTest_eq_baseChange hcomm hc hsupp hopen]
  let tc : Subgroup.center B.borel.M := ⟨t, Subgroup.mem_center_iff.mpr fun g =>
    Subtype.ext (hcomm _ g.property _ t.property)⟩
  have he := Jacquet.twistedElementaryTraceStatement B.levelHaar V.representation hV B.level L
    B.borel.U B.borel.M Nbar B.borel.closed_U B.borel.closed_M B.borel.normalizes tc σ.degree
    σ.automorphism A.equiv σ.degree_pos σ.period A.period hlev hL hNb hc σ.preserves_radical
    σ.preserves_torus σ.preserves_level hopen
  exact he.2.trans (congrArg (_ * ·) (σ.trace_twistedElementaryJacquetAction_eq
    (B.torusAction_mem_level R) hw A J hJ σ.preserves_radical σ.preserves_torus σ.preserves_level tc))

variable (hcomm : ∀ a ∈ B.borel.M, ∀ b ∈ B.borel.M, a * b = b * a)
  (hc : Continuous σ.automorphism)
  (hlevel : ∀ t : B.borel.M, IsRegularTorusPoint R t → IsRegularTorusPoint R₀ (N.norm t) →
    ∃ (L : CompactOpenLevel G) (Nbar : Subgroup G),
      Jacquet.IsElementaryTraceLevel B.level L B.borel.U B.borel.M Nbar t σ.automorphism ∧
      (∀ g, σ.automorphism g ∈ L.subgroup ↔ g ∈ L.subgroup) ∧
      (∀ g, σ.automorphism g ∈ Nbar ↔ g ∈ Nbar))
  (hdens : ∀ t : B.borel.M,
    Jacquet.elementaryTraceDensity B.borel.U B.borel.M B.borel.closed_U B.borel.normalizes t *
      (B.borel.halfModulus t : ℂ) = elementaryFactor R₀ (N.norm t))

include hcomm hc hlevel hdens in
/-- Twisted trace weights from ordinary Weyl labels. The coefficient is the trace of the
cyclic operator on the corresponding generalized Jacquet weight space. -/
theorem NormComparison.hasTwistedTraceWeights_of_hasWeylWeights
    (hδ : ∀ s, B.borel.halfModulus (σ.torusAutomorphism s) = B.borel.halfModulus s)
    {χ : B₀.UnramifiedCharacter} {labels : Finset B.W}
    (hw : B.HasWeylWeights (N.pullback χ) V labels) (hV : V.IsAdmissible)
    (A : σ.Intertwiner V) :
    N.HasTwistedTraceWeights R R₀ χ A labels (jacquetTwistCoefficient A.jacquetAction) := by
  classical
  have hfin : FiniteDimensional ℂ (B.jacquet V) := by
    obtain ⟨m, e, s, he⟩ := hw
    exact s.finiteDimensional_of_graded fun i =>
      LinearEquiv.finiteDimensional (he i).some.toLinearEquiv.symm
  refine ⟨hw, hfin, A.jacquetAction, hV, A.isJacquetAction, fun η hη => ?_, fun t ht hn => ?_⟩
  · exact exists_mapsTo_jacquetWeightSpace_of_fixed hδ A.isJacquetAction η
      (Finset.mem_filter.mp hη).2
  · obtain ⟨hs, he⟩ := twistedDistribution_eq_trace_jacquetAction R hcomm hc hw hV
      A.isJacquetAction t (hlevel t ht hn)
    refine ⟨hs, he.trans ?_⟩
    have ht' := trace_rho_mul_eq_sum_fixedJacquetCharacters N χ labels hw
      (fun a b => Subtype.ext (hcomm _ a.property _ b.property)) hδ A.isJacquetAction t
    exact (congrArg (_ * ·) ht').trans ((mul_assoc _ _ _).symm.trans
      (congrArg (· * _) (hdens t)))

open Classical in
omit [T2Space G] [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- Reindex the trace sum over the fixed points of the permutation of the grading by
base Weyl labels. -/
theorem NormComparison.sum_fixed_eq (χ : B₀.UnramifiedCharacter) (labels : Finset B.W)
    (h : ∀ w ∈ labels, σ.weyl w ∈ labels) (t : B.borel.M) :
    ∑ w ∈ Finset.univ.filter (fun w : ↥labels =>
          (⟨σ.weyl w.val, h w.val w.property⟩ : ↥labels) = w),
        (((B.borel.halfModulus * (N.pullback χ).weylCharacter w.val) t : ℂˣ) : ℂ) =
      (B.borel.halfModulus t : ℂ) * N.fixedWeightSum χ labels t := by
  unfold fixedWeightSum
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun w hw => ⟨w.val, Finset.mem_filter.mpr ⟨w.property,
    congrArg Subtype.val (Finset.mem_filter.mp hw).2⟩⟩) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ he => by
      have hval := congrArg Subtype.val he
      exact Subtype.ext hval) ?_ ?_
  · intro w _
    obtain ⟨hw, hσw⟩ := Finset.mem_filter.mp w.property
    exact ⟨⟨w.val, hw⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext hσw⟩, rfl⟩
  · intro w hw
    have hσw : w.val ∈ σ.fixedWeyl := congrArg Subtype.val (Finset.mem_filter.mp hw).2
    rw [MonoidHom.mul_apply, Units.val_mul]
    exact congrArg (fun x : ℂˣ => (B.borel.halfModulus t : ℂ) * (x : ℂ))
      (N.pullback_weylCharacter_fixed χ ⟨w.val, hσw⟩ t)

include hcomm hc hlevel hdens in
/-- A permuted grading gives the twisted trace formula with the sum over its fixed labels.
The ordinary weights need not be indexed by the same set as the permuted grading. -/
theorem NormComparison.hasFixedWeylTrace_of_grading
    {χ : B₀.UnramifiedCharacter} {labels S : Finset B.W}
    (hw : B.HasWeylWeights (N.pullback χ) V S) (hV : V.IsAdmissible)
    (hgr : σ.HasPermutedJacquetGrading (N.pullback χ) A labels) :
    N.HasFixedWeylTrace R R₀ χ A labels := by
  obtain ⟨J, h, hJ, htr⟩ := HasPermutedJacquetGrading.exists_trace σ hgr
  refine ⟨hV, fun t ht hn => ?_⟩
  obtain ⟨hs, he⟩ := twistedDistribution_eq_trace_jacquetAction R hcomm hc hw hV hJ t
    (hlevel t ht hn)
  exact ⟨hs, he.trans ((congrArg (_ * ·) ((htr t).trans (N.sum_fixed_eq χ labels h t))).trans
    ((mul_assoc _ _ _).symm.trans (congrArg (· * _) (hdens t))))⟩

end Langlands.BaseChange.Unitary.PrincipalSeries.CyclicBorelAction
