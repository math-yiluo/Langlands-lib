import Langlands.Covering.KazhdanPatterson.KPFixedCentreLinearWord
import Langlands.Covering.KazhdanPatterson.KPFixedCentreOutsideSum
import Langlands.Covering.KazhdanPatterson.KPTraceCutOperator
import Langlands.Analysis.Local.QuotientCompatibleScaling
import Langlands.Analysis.TraceClassIdealProof

/-! # Trace class under local convolution of central test products -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory QuotientIntegration BaseChange TraceFormula Function
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open scoped Classical RestrictedProduct CompactlySupported
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

/-- A local convolution may be given in different coordinates on the local group. -/
def IsKPLocalConvolution {G : Type} [Group G] [TopologicalSpace G] (f g : G → ℂ) : Prop :=
  ∃ (X : Type) (_ : Group X) (_ : TopologicalSpace X) (_ : T2Space X)
    (_ : SecondCountableTopology X) (_ : MeasurableSpace X) (_ : BorelSpace X)
    (μ : Measure X) (_ : SFinite μ) (_ : IsFiniteMeasureOnCompacts μ)
    (e : X →ₜ* G) (a : C_c(X, ℂ)), g = kpTraceInsert μ e a f

section Product
variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H] {Γ : Subgroup H} [DiscreteTopology Γ]
  {ι : Type*} {G : ι → Type} [∀ i, Group (G i)] {K : ∀ i, Subgroup (G i)}

/-- The factors have a global representative with the given central data and
trace-class cut operator. The trace is allowed to vary with the factors. -/
def HasKPProductOperatorTrace (p : (Πʳ i, [G i, K i]) →* H) (t : KPTraceCentralTest Γ)
    (dg : Measure H) [dg.IsHaarMeasure] [dg.IsMulRightInvariant] (f : ∀ i, G i → ℂ) : Prop :=
  ∃ (s : KPTraceCentralTest Γ) (z : ℂ), t.ω = s.ω ∧ t.μ = s.μ ∧
    HasKPTestProduct p s.full f ∧ kpTraceOperatorTrace Γ dg s.cut z

variable {p : (Πʳ i, [G i, K i]) →* H} {t : KPTraceCentralTest Γ}
  {dg : Measure H} [dg.IsHaarMeasure] [dg.IsMulRightInvariant] {f : ∀ i, G i → ℂ}
  [∀ i, TopologicalSpace (G i)]

/-- A single local insertion acts by a bounded operator after the cut operator. -/
theorem HasKPProductOperatorTrace.update (h : HasKPProductOperatorTrace p t dg f)
    (hp : Continuous p) (i : ι) {g : G i → ℂ} (hg : IsKPLocalConvolution (f i) g) :
    HasKPProductOperatorTrace p t dg (Function.update f i g) := by
  obtain ⟨s, z, hω, hm, hs, ν, hν, T, hT, ht, _⟩ := h
  obtain ⟨X, _, _, _, _, _, _, μ, _, _, e, a, rfl⟩ := hg
  let := leftQuotient_t2Space Γ Subgroup.isClosed_of_discreteTopology
  let := leftQuotient_locallyCompactSpace Γ
  let := hν.regular
  let j : X →* H := p.comp ((RestrictedProduct.mulSingleMonoidHom K i).comp e.toMonoidHom)
  have hj : Continuous j := (kpTestInsertion hp i).continuous.comp e.continuous
  let R := quotientRightRegular Γ ν hν.right_invariant
  have hc := continuous_quotientRightRegular_apply Γ ν hν.right_invariant
  let B := integratedIsometricAction μ (R.comp j)
    (fun x => norm_quotientRightRegular_apply Γ ν hν.right_invariant (j x))
    (fun y => ((hc y).comp hj).aestronglyMeasurable) a
    (a.continuous.integrable_of_hasCompactSupport a.hasCompactSupport)
  let u : C(X, H) := ⟨j,hj⟩
  refine ⟨s.translate μ u a, operatorTrace (B.comp T), hω, hm, ?_,
    ν, hν, B.comp T, ?_, isTraceClass_postcomp T B ht, rfl⟩
  · exact HasKPTestProduct.translateAt (W := Unit) (X := fun _ => X) (G := G) (K := K)
      (p := p) (f := f) s (fun _ => μ) (fun _ => u) (fun _ => a)
      (fun _ => i) (fun _ => e) (fun _ _ => rfl) hs ()
  · intro y
    exact (congrArg B (hT y)).trans (s.translate_action μ u a dg R hc y).symm

/-- Finite families of local convolutions preserve the trace-class property. -/
theorem HasKPProductOperatorTrace.replaceFactors {W : Type*}
    (h : HasKPProductOperatorTrace p t dg f) (hp : Continuous p) (e : W ↪ ι)
    (S : Finset W) (g : ∀ w, G (e w) → ℂ) (hg : ∀ w ∈ S, IsKPLocalConvolution (f (e w)) (g w)) :
    HasKPProductOperatorTrace p t dg (kpReplaceFactors e S f g) := by
  induction S using Finset.induction_on with
  | empty =>
    have he : kpReplaceFactors e ∅ f g = f := funext fun i =>
      kpReplaceFactors.away e ∅ f g (by simp)
    rw [he]
    exact h
  | @insert w S hw ih =>
    have he : kpReplaceFactors e (insert w S) f g =
        Function.update (kpReplaceFactors e S f g) (e w) (g w) := by
      funext i
      by_cases hi : i = e w
      · subst i
        rw [update_self, kpReplaceFactors.at_place e _ f g (Finset.mem_insert_self w S)]
      rw [update_of_ne hi]
      by_cases hs : i ∈ S.map e
      · obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hs
        rw [kpReplaceFactors.at_place e _ f g (Finset.mem_insert_of_mem hv),
          kpReplaceFactors.at_place e _ f g hv]
      rw [kpReplaceFactors.away e _ f g (by simp [hi,hs]), kpReplaceFactors.away e S f g hs]
    rw [he]
    apply (ih (fun v hv => hg v (Finset.mem_insert_of_mem hv))).update hp
    rw [kpReplaceFactors.away e S f g (by simp [hw])]
    exact hg w (Finset.mem_insert_self _ _)

/-- Recover the trace in a unitarily equivalent model of the regular action. -/
theorem kpTraceOperatorTrace.realizesCut {z : ℂ} (h : kpTraceOperatorTrace Γ dg t.cut z)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (π : Representation ℂ H E) (ν : Measure (LeftQuotient Γ)) (hν : IsCompatible Γ dg Measure.count ν)
    (U : Lp ℂ 2 ν ≃ₗᵢ[ℂ] E)
    (hU : ∀ g x, U (quotientRightRegular Γ ν hν.right_invariant g x) = π g (U x)) :
    ∃ T, t.RealizesCut dg π T ∧ IsTraceClass T ∧ operatorTrace T = z := by
  obtain ⟨ρ,hρ,A,hA,ha,hz⟩ := h
  have : IsFiniteMeasureOnCompacts (Measure.count : Measure Γ) :=
    ⟨fun _ hS => Measure.count_apply_lt_top.mpr hS.finite_of_discrete⟩
  have : (Measure.count : Measure Γ).IsOpenPosMeasure := ⟨fun _ _ hs => Measure.count_ne_zero hs⟩
  have he : ρ = ν := IsCompatible.unique Subgroup.isClosed_of_discreteTopology hρ hν
  subst ρ
  obtain ⟨T,hT⟩ := t.exists_realizesCut dg π ν hν U hU
  have hi (x : Lp ℂ 2 ν) : U (A x) = T (U x) := by
    rw [hA, hT.1]
    refine (U.toLinearIsometry.integral_comp_comm _).symm.trans ?_
    apply integral_congr_ae
    filter_upwards with g
    change U (t.cut g • quotientRightRegular Γ ν hν.right_invariant g x) = _
    rw [map_smul, hU]
  obtain ⟨ht,htr⟩ := isTraceClass_and_operatorTrace_eq_of_intertwines U A T hi ha
  exact ⟨T,hT,ht,htr.symm.trans hz⟩
end Product

set_option quotPrecheck false
namespace KPTraceCoverData
open Langlands.HarmonicAnalysis Langlands.Hecke Langlands.Hecke.HeckeAlgebra
open KTheory NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity
open Global Automorphic CompletionPadic Correspondence Unramified KPSphericalCuspidalFamily
open Langlands.ClassFieldTheory.Global.Artin
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
  CuspidalSpectralPresentation.associatedSpectrumLocalTopology
  CuspidalSpectralPresentation.associatedSpectrumLocalTopologicalGroup
  CuspidalSpectralPresentation.associatedSpectrumLocalMeasurableSpace
  CuspidalSpectralPresentation.associatedSpectrumLocalBorelSpace

variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
  (v : Global.FinitePlace K)
local notation "F" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "G" => GeneralLinear (r+1) F
local notation "σ" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "B" => (C.datum.localCocycle (.inl v)).Extension
local notation "L" => Fin (r+2) × Bool

/-- A covered Hecke word is a single convolution in the split local coordinates. -/
theorem IsTameWordOperator.convolution {T : List L → (B → ℂ) → B → ℂ}
    (hT : C.IsTameWordOperator v T) (l : List L) (f : B → ℂ) :
    letI := C.topology
    IsKPLocalConvolution f (T l f) := by
  obtain ⟨hv, ϖ, _, _, μ, hμ, rfl⟩ := hT
  let D := C.tameSplit v hv
  let := C.topology
  have := C.group
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
  have := D.locallyCompactSpace
  have := localSplit_secondCountableTopology σ D
  have := D.t2Space
  let : MeasurableSpace (σ).Extension := borel _
  have : BorelSpace (σ).Extension := ⟨rfl⟩
  have : μ.IsMulRightInvariant := ModularCharacter.isMulRightInvariant_of_modularCharacter_eq_one
    (kpCover_modularCharacter σ D (kpFinitePlace_natCast_ne_zero v)) μ
  have := HarishChandraSchwartz.isInvInvariant_of_isMulLeftInvariant_of_isMulRightInvariant μ
  let J := kpLiftOpenSubgroup σ D
  have hJ : IsCompact (J : Set (σ).Extension) := isCompact_kpLiftOpenSubgroup (C.tameSplit_normalized v hv)
  let a : SchwartzBruhat (σ).Extension := Corner.toHeckeAlgebra μ J hJ
    (kpCornerWord (kpCoverStandardTest σ μ J hJ ϖ) l)
  exact ⟨(σ).Extension, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, μ, inferInstance, inferInstance,
    { toFun := (C.traceLocalHomeomorph v D).symm
      map_one' := map_one _
      map_mul' := map_mul _
      continuous_toFun := (C.traceLocalHomeomorph v D).symm.continuous },
    ⟨⟨a, a.continuous⟩, a.hasCompactSupport⟩, rfl⟩

end KPTraceCoverData
end Langlands.KazhdanPatterson
