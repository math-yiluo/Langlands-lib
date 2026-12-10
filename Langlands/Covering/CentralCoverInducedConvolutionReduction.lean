import Langlands.Covering.CentralCoverLocalizedFiniteModel
import Langlands.Covering.CentralCoverParabolicFixedProfileFiniteness
import Langlands.Covering.CentralCoverSeparatedFiniteLevel
import Langlands.Covering.CentralCoverTwistedConvolutionCenter
import Langlands.Covering.CentralCoverEisensteinAbsoluteConvergence

/-! # Inducing convolution equations from covering parabolic finiteness -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory MeasureTheory Set Topology
open scoped Classical CategoryTheory.MonObj Pointwise

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints InfiniteAdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions

/-- The twists of every inducing automorphic function satisfy entire convolution
equations with a scalar coefficient nonzero at the prescribed parameter. -/
def CoverInducedConvolutionStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G P M U : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffine P.X.left]
    (p : P ⟶ G) [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P) (l : M ⟶ P),
    IsConnectedReductive G → IsParabolicSubgroup p →
    LeviSubgroup.IsGeometricUnipotentRadical iU → IsRationalLeviSubgroup l →
    IsIso (subgroupMultiplication l iU) →
    ∀ (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
      (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E)
      (jU : parabolicUnipotentImage F p iU →* E),
      ∀ (hπ : IsFiniteCentralCovering π), IsRationalLift π σ → IsUnipotentLift π σ _ jU →
    ∀ (K : Subgroup (AdelicGroupPoints F G)), IsMaximalCompactSubgroup F G K →
    ∀ (hK : IsIwasawaCompact p K) {N d : ℕ} (rho : MatrixRepresentation G (Fin N)),
      0 < N → IsClosedSubgroup rho →
    ∀ (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth)
      (φ : E → ℂ),
    let Kinf := K.comap (ofInfinite F G).toMonoidHom
    IsCoverAutomorphicFunctionOn hsmooth hcalc π (parabolicCoverSubgroup σ iU l jU) Kinf rho φ →
    ∀ {n : ℕ} (e : (Fin n → ℂ) →ₗ[ℂ] ComplexCharacterParameter F P) (s₀ : Fin n → ℂ),
      HasCoverConvolutionEquationAt hπ Kinf (fun s => parameterTwist hK π φ (e s)) s₀

/-- The finite-model construction derives the inducing equations from parabolic finiteness. -/
def CoverInducedConvolutionReductionStatement : Prop :=
  CoverParabolicFixedProfileFinitenessStatement.{u, v} → CoverInducedConvolutionStatement.{u, v}

set_option maxHeartbeats 900000 in
theorem coverInducedConvolution_of_parabolicFiniteness : CoverInducedConvolutionReductionStatement.{u, v} := by
  intro hFinite F _ _ G P M U _ _ _ p _ iU l hGr hp hU hl hmul
    E _ _ _ π σ jU hπ hσ hjU K hmax hK N d rho hN hρ hsmooth hcalc φ Kinf hφ n e s₀
  let := hπ.t2Space
  let := hπ.secondCountableTopology
  let : IsClosedImmersion iU.hom.hom.left := hU.1.isClosedSubgroup
  let : IsAffine U.X.left := isAffine_of_isAffineHom iU.hom.hom.left
  let : IsAffine M.X.left := hl.isConnectedReductive.affineScheme
  let Γ := parabolicCoverSubgroup σ iU l jU
  let B := infiniteSubgroupPreimage π Kinf
  let : CompactSpace B := isCompact_iff_compactSpace.mp
    (isCompact_infiniteSubgroupPreimage Kinf hπ hmax.isMaximalCompact_comap_ofInfinite.1)
  let : MeasurableSpace B := borel B
  let : BorelSpace B := ⟨rfl⟩
  let measure : Measure B := Measure.haar
  have hKi (k : B) : π k.val ∈ K := by
    obtain ⟨b, hb, he⟩ := k.property
    change ofInfinite F G b = π k.val at he
    change ofInfinite F G b ∈ K at hb
    exact he ▸ hb
  have hHeight := hK.hasSmoothHeightPairings_of_maximalCompact hsmooth hmax
  let f : C(E, ℂ) := ⟨φ, hφ.2.1.1⟩
  obtain ⟨W, hWfin, hW, hWleft, hWf⟩ := exists_finite_coverCompactProfiles Kinf f hφ.2.2.1
  let : FiniteDimensional ℂ W := hWfin
  obtain ⟨J, hJ, hAnn⟩ := hφ.2.2.2.1
  obtain ⟨L₀, hL₀, hφ₀⟩ := hφ.2.1.2.2
  obtain ⟨L, hL, hLc, hLL, hLK, hLf, hNorm⟩ := coverSeparatedFiniteLevel hπ K hmax hGr L₀ hL₀
  let Lf := L.map ((finite F G).toMonoidHom.comp π)
  let A := coverFixedProfileFunctions rho hsmooth hcalc Γ L Kinf J W
  let S := Submodule.span ℂ A
  have hfS : f ∈ S := Submodule.subset_span
    ⟨hφ.1, hφ.2.1, fun l' hl' => hφ₀ l' (hLL hl'), hAnn, hWf, hφ.2.2.2.2⟩
  let : FiniteDimensional ℂ S := hFinite F G P M U p iU l hGr hp hU hl hmul
    E π σ jU hπ hσ hjU K hmax hK rho hN hρ hsmooth hcalc L hL hLc J hJ W hWfin
  have hProfile (v : C(E, ℂ)) (hv : v ∈ S) : HasCoverCompactProfiles Kinf W v := by
    refine Submodule.span_induction (s := A) (p := fun v _ => HasCoverCompactProfiles Kinf W v)
      (fun v hv => (show v ∈ A from hv).2.2.2.2.1) (fun _ => W.zero_mem)
      (fun _ _ _ _ hv hw x => W.add_mem (hv x) (hw x))
      (fun c _ _ hv x => W.smul_mem c (hv x)) hv
  have hΓ (a : E) (ha : a ∈ Γ) : ∃ q : AdelicGroupPoints F P, π a = map F P G p q := by
    have hsub : parabolicQuotientSubgroup F p iU l ≤ (map F P G p).toMonoidHom.range := by
      apply sup_le
      · rintro _ ⟨b, rfl⟩
        exact ⟨map F U P iU b, (map_comp_apply_of_hom iU b).symm⟩
      · rintro _ ⟨b, rfl⟩
        exact ⟨map F M P l (rational F M b), (map_comp_apply_of_hom l _).symm⟩
    have ha' : π a ∈ parabolicQuotientSubgroup F p iU l := by
      rw [← map_parabolicCoverSubgroup iU l hσ hjU]
      exact ⟨a, ha, rfl⟩
    obtain ⟨b, hb⟩ := hsub ha'
    exact ⟨b, hb.symm⟩
  let R := AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iU ≫ p))
  let inc := Subgroup.inclusion (adelicPoints_range_le_parabolicUnipotentImage F p iU)
  let j := jU.comp inc
  have hj : Continuous j := hjU.continuous.comp (continuous_subtype_val.subtype_mk _)
  have hjπ (a : R) : π (j a) = a.val := hjU.lift (inc a)
  apply coverConvolutionEquationAt_of_localizedModel hK hπ hsmooth hcalc Kinf measure hKi
    e s₀ f S hfS W hW hWleft (fun v => hProfile v v.property) Lf hLf
  intro h hh hSupp s hOutput
  let D := coverTwistedConvolutionEnd hK hπ hsmooth hcalc hh (e s)
  have hStable : S ≤ S.comap D := by
    apply Submodule.span_le.2
    intro v hv
    obtain ⟨hvLeft, hvSmooth, hvRight, hvZ, _, hvGrowth⟩ := (show v ∈ A from hv)
    obtain ⟨hLeft, hSmooth, hRight, hGrowth⟩ := coverParabolicConvolution
      hK hπ hsmooth hcalc rho hN Γ L hΓ hL hLK hNorm hHeight h hh hSupp (e s) v
      hvLeft hvRight hvGrowth
    apply Submodule.subset_span
    refine ⟨hLeft, hSmooth, hRight, ?_, hOutput v, hGrowth⟩
    intro z hz x g hg
    change (plotSmoothEnvelopingAction F G hsmooth hcalc z.val g).val 1 = 0
    rw [← coverEnvelopingValue_of_slice hcalc hπ hSmooth z.val hg]
    refine coverTwistedConvolutionCenter iU l hK hπ hsmooth hcalc hGr hp hU hl hmul j hj hjπ
      h hh (e s) v hvSmooth (fun a y => hvLeft _ (Subgroup.mem_sup_left ⟨inc a, rfl⟩) y)
      hSmooth z (fun y => ?_) x
    obtain ⟨g', hg'⟩ := hvSmooth.2.1 y
    rw [coverEnvelopingValue_of_slice hcalc hπ hvSmooth z.val hg']
    exact hvZ z hz y g' hg'
  exact fun v hv => hStable hv

/-- Fixed-profile finiteness supplies the entire inducing convolution equations. -/
theorem coverInducedConvolution : CoverInducedConvolutionStatement.{u, v} :=
  coverInducedConvolution_of_parabolicFiniteness coverParabolicFixedProfileFiniteness

end Langlands.Covering.CentralCover
