import Langlands.Analysis.Meromorphic.RegularizedObservations
import Langlands.Covering.CentralCoverAutomorphicCuspidalVanishing
import Langlands.Covering.CentralCoverAutomorphicLineJets
import Langlands.Covering.CentralCoverCuspidalTestEvaluation
import Langlands.Covering.CentralCoverEisensteinStatements
import Langlands.Covering.CentralCoverSolutionComponents
import Langlands.Covering.CentralCoverTorusConstantTermDetection
import Langlands.Covering.CentralCoverTorusIntertwiningSingularities
import Langlands.Covering.CentralCoverTorusRegularCuspidalVanishing
import Langlands.Covering.CentralCoverUniformGrowthCompare
import Langlands.Global.AdelicEisensteinFamilyStandardSource
import Langlands.Global.AdelicEisensteinRegularityParabolicTransport
import Langlands.Global.AdelicEisensteinStandardizationReduction

/-! # Reduction of split-torus constant term detection to Fréchet continuation -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Filter Set Topology
open scoped CategoryTheory.MonObj Manifold

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.Analysis.Meromorphic Langlands.GroupScheme Langlands.Global AdelicGroupPoints
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions

section FrechetObservation

variable {F : Type u} [Field F] [NumberField F]
  {G P : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine P.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {K : Subgroup (AdelicGroupPoints F G)}
  {E : Type v} [Group E] [TopologicalSpace E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  {N d : ℕ} {hsmooth : SmoothOfRelativeDimension d G.X.hom}
  {hcalc : AdelicDifferentialCommutator F G hsmooth}
  {rho : MatrixRepresentation G (Fin N)} {hN : 0 < N} {hrho : IsClosedSubgroup rho}

local notation "Growth[" R "," L "]" => UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L
local notation "value[" R "," L "]" => UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L

/-- A scalar observation with continuous linear representatives in the continuation charts
agrees with its meromorphic continuation on the good set of each chart. -/
private theorem eqOn_frechetObservation
    {hK : IsIwasawaCompact p K} {regular : ℝ → ComplexCharacterParameter F P → Prop} {φ : E → ℂ}
    {Ec : ComplexCharacterParameter F P → E → ℂ}
    (hEc : IsCoverEisensteinFrechetContinuation hsmooth hcalc rho hN hrho π σ hK regular φ Ec)
    {n : ℕ} (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P) (obs : (E → ℂ) → ℂ)
    (hobs : ∀ (R : ℝ) (L : Subgroup E), IsFiniteLevelSubgroup π L →
      ∃ test : Growth[R,L] →L[ℂ] ℂ, ∀ w, test w = obs (value[R,L] w))
    {g : (Fin n → ℂ) → ℂ} {S O : Set (Fin n → ℂ)} (hg : IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) g S)
    (hO : IsOpen O) (hne : O.Nonempty) (hag : EqOn (fun s => obs (Ec (e s))) g O)
    {U : TopologicalSpace.Opens (Fin n → ℂ)} {R : ℝ} {L : Subgroup E}
    (hL : IsFiniteLevelSubgroup π L) {f : U → Growth[R,L]} {D : Set U}
    (hf : IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) f D)
    (hValue : ∀ t ∈ D, value[R,L] (f t) = Ec (e t)) :
    ∀ t ∈ D, (t : Fin n → ℂ) ∈ S → obs (value[R,L] (f t)) = g t := by
  have hLocal (s : Fin n → ℂ) : HasLocalMeromorphicData (fun _ : Unit => fun t => obs (Ec (e t))) s := by
    obtain ⟨U', hsU', R', L', hL', f', D', hf', hAgree⟩ := hEc.2 n e s
    obtain ⟨test, htest⟩ := hobs R' L' hL'
    exact hasLocalMeromorphicData_of_isMeromorphicOn hf' (fun _ : Unit => test)
      (fun t ht _ => by rw [htest, (hAgree t ht).1]) hsU'
  obtain ⟨test, hTest⟩ := hobs R L hL
  have hDo : IsOpen (Subtype.val '' D) := U.isOpen.isOpenMap_subtype_val _ hf.1
  have hHol : DifferentiableOn ℂ (fun t => obs (Ec (e t))) (Subtype.val '' D) := by
    refine (differentiableOn_extendOpens hf.1 (hf.2.2.1 test)).congr ?_
    rintro _ ⟨t, ht, rfl⟩
    rw [extendOpens_val, hTest, hValue t ht]
  have heq := eqOn_of_localMeromorphicData hLocal hg hO hne hag hDo hHol.continuousOn
  intro t ht htS
  rw [hValue t ht]
  exact heq ⟨⟨t, ht, rfl⟩, htS⟩

end FrechetObservation

section SeriesTransport

variable {F : Type u} [Field F] [NumberField F]
  {G P Q : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine P.X.left]
  [IsAffine Q.X.left] {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left]
  {p' : Q ⟶ G} [IsClosedImmersion p'.hom.hom.left] {K : Subgroup (AdelicGroupPoints F G)}
  {E : Type v} [Group E] {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}

private theorem coverEisensteinSeries_eq_of_range_eq
    (hK : IsIwasawaCompact p K) (hK' : IsIwasawaCompact p' K) (f : Q ⟶ P) (hf : f ≫ p = p')
    (hrange : SubgroupFunctor.range p' = SubgroupFunctor.range p) (φ : E → ℂ)
    (lam : ComplexCharacterParameter F P) :
    eisensteinSeries hK π σ φ lam = eisensteinSeries hK' π σ φ (parameterRestrict f lam) := by
  have hRat : parabolicRationalSubgroup F p = parabolicRationalSubgroup F p' := by
    unfold parabolicRationalSubgroup
    rw [← rationalImage_eq_map, ← rationalImage_eq_map, rationalImage_eq_of_range_eq _ _ hrange]
  have hTwist : parameterTwist hK π φ lam = parameterTwist hK' π φ (parameterRestrict f lam) := by
    funext y
    have h := congrFun (hK.parameterTwist_restrict_of_comp_eq hK' f hf (fun _ => 1) lam) (π y)
    simp only [AdelicGroupPoints.IsIwasawaCompact.parameterTwist, one_mul] at h
    exact congrArg (fun z => φ y * z) h
  let series (H : Subgroup (rationalSubgroup F G)) (tw : E → ℂ) (y : E) :=
    ∑' x : LeftCosetSpace H, tw (σ (Quotient.out x) * y)
  change series (parabolicRationalSubgroup F p) (parameterTwist hK π φ lam) =
    series (parabolicRationalSubgroup F p') (parameterTwist hK' π φ (parameterRestrict f lam))
  rw [hRat, hTwist]

end SeriesTransport

/-- Fréchet meromorphic continuation of covering Eisenstein series implies detection by the
constant term of regularized line jets from a split-torus source. -/
def CoverTorusConstantTermDetectionReduction : Prop :=
  CoverEisensteinMeromorphicContinuationStatement.{u, v} →
    CoverTorusConstantTermDetectionStatement.{u, v}

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p
  StandardParabolicFamily.closedU StandardParabolicFamily.affineU StandardParabolicFamily.affineM
  StandardParabolicFamily.finiteTypeM

set_option maxHeartbeats 14000000 in
theorem coverTorusConstantTermDetectionReduction : CoverTorusConstantTermDetectionReduction.{u, v} := by
  intro hCont F _ _ G P M U A _ _ _ _ _ p _ iU l a r _ _ _ hA hT hRed hU
    E _ _ _ π σ jU hπ hσ hjU K hK N d rho hN hrho hsmooth hcalc hKmax H χ hχ φ hφ
    Ec Dc hEc n e Ω q Gr hΩ hq hGr hReg s hs dir m b hCT
  classical
  let Ki := K.comap (ContinuousMonoidHom.toMonoidHom (ofInfinite F G))
  have hφAuto : IsCoverAutomorphicFunctionOn hsmooth hcalc π (parabolicCoverSubgroup σ iU l jU)
      Ki rho φ := ⟨hφ.1.1.1, hφ.1.1.2.1, hφ.2, hφ.1.1.2.2.1, hφ.1.1.2.2.2⟩

  let fam := StandardParabolicFamily.ofMaximalSplitTorus hRed r.data.i r.isCompatible.maximalSplit
    r.data.ν r.isCompatible.generic
  let Idx := StandardIndex F G fam.i fam.ν
  let I : Idx := ⟨r.data.J, r.isCompatible.subset_simpleRoots⟩
  let rI := fam.rootPresentation I
  let hA' := (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1
  let hT' := fam.maximalSplit.isSplitSubtorus.1
  have hiFam : fam.i = r.data.i := rfl
  have hiI : rI.data.i = r.data.i := rfl
  let wOrig : Fintype (relativeWeylGroup r.data.i) := inferInstance
  let : Fintype (relativeWeylGroup fam.i) := hiFam.symm ▸ wOrig
  let : Fintype (relativeWeylGroup rI.data.i) := hiI.symm ▸ wOrig
  let : Mono fam.i.hom.hom.left := hiFam.symm ▸ (inferInstance : Mono r.data.i.hom.hom.left)
  let : Mono (CommGroupScheme.groupHom (fam.f I)).hom.hom.left := rI.mono_groupHom_f
  have hpI := (fam.isCompatible I).parabolic.isClosedSubgroup
  have hpRange : SubgroupFunctor.range (fam.p I) = SubgroupFunctor.range p :=
    (fam.isCompatible I).parabolic_eq.trans r.isCompatible.parabolic_eq.symm
  let eP := hpI.sourceIsoOfRangeEq r.isCompatible.parabolic.isClosedSubgroup hpRange
  have heP : eP.hom ≫ p = fam.p I :=
    hpI.sourceIsoOfRangeEq_hom_comp r.isCompatible.parabolic.isClosedSubgroup hpRange
  let restrict := parameterRestrict (F := F) eP.hom
  have hTransport (R₀ : ℝ) (lam : ComplexCharacterParameter F P)
      (h : r.IsRegularParameter hA hT R₀ lam) :
      rI.IsRegularParameter hA' hT' R₀ (restrict lam) := by
    have he := eisensteinRegularityParabolicTransport F G P M (fam.P I) (fam.M I)
      r.data.T A (fam.A I) r.data.i r.data.ν r.data.J r.data.f (fam.f I) p l a
      (fam.p I) (fam.l I) (fam.a I) r.isCompatible (fam.isCompatible I) hA hA' hT hRed eP.hom
      heP R₀ lam
    exact he.mpr h
  obtain ⟨lifts⟩ := nonempty_coverStandardRadicalLifts fam hπ hσ
  let jI := lifts.representedRadicalLift I
  have hjI := lifts.isLift_representedRadicalLift I
  have hUrange : SubgroupFunctor.range (fam.iU I ≫ fam.p I) = SubgroupFunctor.range (iU ≫ p) :=
    (IsUnipotentRadical.range_comp_eq_of_iso eP heP hU.1 (fam.isUnipotentRadical I).1).symm
  have hUle : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (fam.iU I ≫ fam.p I)) ≤
      parabolicUnipotentImage F p iU := by rw [hUrange]; exact le_rfl
  let : LocallyOfFiniteType (fam.U I).X.hom :=
    (show IsClosedSubgroup (fam.iU I ≫ fam.p I) from fam.closedU I).locallyOfFiniteType
  have hLift : jI = jU.comp (Subgroup.inclusion hUle) :=
    unipotentLift_eq_of_le hπ (fam.iU I ≫ fam.p I) (fam.isUnipotentRadical I).1.isUnipotent
      hUle hjI.lift hjU.lift
  have hLrange : SubgroupFunctor.range (fam.l I ≫ fam.p I) = SubgroupFunctor.range (l ≫ p) :=
    (fam.isCompatible I).levi_eq.trans r.isCompatible.levi_eq.symm
  let eM := ((fam.isCompatible I).levi.isClosedSubgroup.comp hpI).sourceIsoOfRangeEq
    (r.isCompatible.levi.isClosedSubgroup.comp r.isCompatible.parabolic.isClosedSubgroup) hLrange
  have hSplit : IsSplitTorus (fam.M I) := IsSplitTorus.of_iso eM hχ.1
  have hIempty := standardIndex_eq_empty_of_splitLevi fam I hSplit
  have hSub : parabolicCoverSubgroup σ (fam.iU I) (fam.l I) jI ≤ parabolicCoverSubgroup σ iU l jU := by
    apply sup_le
    · rintro _ ⟨x, rfl⟩
      rw [hLift]
      exact Subgroup.mem_sup_left ⟨_, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      change x.val ∈ rationalImage F (fam.l I ≫ fam.p I) at hx
      rw [rationalImage_eq_of_range_eq _ _ hLrange] at hx
      exact Subgroup.mem_sup_right ⟨x, hx, rfl⟩
  have hφStd : IsCoverAutomorphicFunctionOn hsmooth hcalc π
      (parabolicCoverSubgroup σ (fam.iU I) (fam.l I) jI) Ki rho φ :=
    ⟨fun x hx => hφAuto.1 x (hSub hx), hφAuto.2⟩
  have hKI := hK.of_range_eq hpRange.symm
  have hKIwasawa (J : Idx) : IsIwasawaCompact (fam.p J) K := by
    apply hKI.of_range_le ((fam.le_iff_range_le I J).mp ?_)
    change I.val ⊆ J.val
    rw [hIempty]
    exact empty_subset _
  have hOther (J : Idx) (hJI : J ≠ I) : ∃ B : ℝ, ∀ lam, r.IsRegularParameter hA hT B lam →
      InCoverCuspidalAnnihilator hπ hσ fam rho J (lifts.constantTerm J (eisensteinSeries hK π σ φ lam)) := by
    obtain ⟨B, hB⟩ := coverTorusRegularCuspidalVanishing fam hπ hσ lifts I J hKI rho hN hrho
      hsmooth hcalc hSplit hJI hKmax φ hφStd
    refine ⟨B, fun lam hreg => ?_⟩
    rw [coverEisensteinSeries_eq_of_range_eq hK hKI eP.hom heP hpRange]
    exact hB (restrict lam) (hTransport B lam hreg)

  obtain ⟨E', hE⟩ := hCont F G P M U A p iU l a r hA hT hRed hU E π σ jU hπ hσ hjU K hK rho
    hN hrho hsmooth hcalc φ hKmax hφAuto
  have hE' : IsCoverEisensteinFrechetContinuation hsmooth hcalc rho hN hrho π σ hK
      (r.IsRegularParameter hA hT) φ E' := hE
  obtain ⟨U', hsU, R, L, hL, f, D, hf, hChart⟩ := hE'.2 n e s
  obtain ⟨B', hB'⟩ := hE'.1
  obtain ⟨Bc, hBc⟩ := hEc.2
  let V := UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L
  let value := UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L
  let ev := evalCLM hsmooth hcalc rho π σ hN hrho R L
  have hEval (x : E) (w : V) : ev x w = value w x :=
    evalCLM_apply hsmooth hcalc rho π σ hN hrho R L x w
  let good : Set (Fin n → ℂ) := Subtype.val '' D
  have hGoodOpen : IsOpen good := U'.isOpen.isOpenMap_subtype_val _ hf.1
  have hGoodClosure {t : Fin n → ℂ} (ht : t ∈ U') : t ∈ closure good :=
    image_closure_subset_closure_image continuous_subtype_val ⟨⟨t, ht⟩, hf.2.1 _, rfl⟩
  have hEvEq (x : E) (t : U') (ht : t ∈ D) (htc : e t ∈ Dc) :
      value (f t) x = Ec (e t) x := by
    let O : Set (Fin n → ℂ) := {z | r.IsRegularParameter hA hT (max B' Bc) (e z)}
    have hg := (hEc.1 x).2 n e
    refine eqOn_frechetObservation hE' e (fun φ => φ x)
      (fun R' L' _ => ⟨evalCLM hsmooth hcalc rho π σ hN hrho R' L' x,
        evalCLM_apply hsmooth hcalc rho π σ hN hrho R' L' x⟩) hg
      (O := O) (r.isOpen_regularParameter_inCoordinates hA hT _ e)
      (r.nonempty_regularParameter_inCoordinates hA hT _ e) ?_ hL hf
      (fun z hz => (hChart z hz).1) t ht htc
    intro z hz
    have hz' := ParabolicRootPresentation.IsRegularParameter.mono r hA hT (le_max_left B' Bc) hz
    have hzc := ParabolicRootPresentation.IsRegularParameter.mono r hA hT (le_max_right B' Bc) hz
    exact congrFun ((hB' (e z) hz').trans (hBc (e z) hzc).symm) x
  have hRegEval (t : U') (ht : t ∈ D) (htΩ : (t : Fin n → ℂ) ∈ Ω) (x : E) :
      q t * ev x (f t) = Gr t x := by
    let obs := extendOpens (B := U') (fun z => ev x (f z))
    have hObs : DifferentiableOn ℂ obs good := differentiableOn_extendOpens hf.1 (hf.2.2.1 (ev x))
    have hEq : EqOn (fun z => q z * obs z) (fun z => Gr z x) ((Ω ∩ good) ∩ e ⁻¹' Dc) := by
      rintro _ ⟨⟨hzΩ, ⟨z, hz, rfl⟩⟩, hzc⟩
      change q z * obs z = Gr z x
      rw [show obs z = ev x (f z) from extendOpens_val U' _ z, hEval, hEvEq x z hz hzc]
      exact hReg z hzΩ hzc x
    have hExtend := hEq.of_subset_closure
      (((hq.mono inter_subset_left).mul (hObs.mono inter_subset_right)).continuousOn)
      ((hGr x).continuousOn.mono inter_subset_left) inter_subset_left
      (fun z hz => (hΩ.inter hGoodOpen).inter_closure
        ⟨hz, (hEc.1 x).2 n e |>.2.1 z⟩)
    rw [← show obs t = ev x (f t) from extendOpens_val U' _ t]
    exact hExtend ⟨htΩ, ⟨t, ht, rfl⟩⟩
  have hSep (w : V) (hw : ∀ x, ev x w = 0) : w = 0 := by
    apply UniformGrowthFrechetSpace.toFun_injective hsmooth hcalc rho π σ hN hrho R L
    funext x
    exact (hEval x w).symm.trans (hw x)
  obtain ⟨W', hWsub, hWo, hsW', v, hv, hvVal, hvGood⟩ := hf.exists_regularizedObservations
    (coverUniformGrowthTaylor F G E hsmooth hcalc rho hN hrho π σ R L hπ hL) ev hSep
    hΩ hq hGr hRegEval hsU hs
  obtain ⟨ε, hε, hBallSub⟩ := Metric.isOpen_iff.mp hWo s hsW'
  let B := Metric.ball s ε
  have hBall : IsOpen B := Metric.isOpen_ball
  have hsB : s ∈ B := Metric.mem_ball_self hε
  have hBallGood : (B ∩ good).Nonempty :=
    mem_closure_iff_nhds.mp (hGoodClosure hsU) B (hBall.mem_nhds hsB)
  have hvAuto (z : Fin n → ℂ) (hz : z ∈ B ∩ good) :
      IsCoverAutomorphicFunctionOn hsmooth hcalc π σ.range Ki rho (value (v z)) := by
    rcases hz with ⟨hzB, ⟨t, ht, rfl⟩⟩
    dsimp only [value]
    rw [hvGood t ht (hBallSub hzB), UniformGrowthFrechetSpace.toFun_smul, (hChart t ht).1]
    exact (coverAutomorphicFunctionsOn hπ rho hN hsmooth hcalc σ.range Ki).smul_mem _ (hChart t ht).2
  obtain ⟨w, hwAuto, hw⟩ := coverAutomorphicLineJets σ hsmooth hcalc rho hN hrho R L Ki
    hπ hL n v B good hBall (convex_ball s ε).isPreconnected hGoodOpen hBallGood
    (fun test => (hv test).mono hBallSub) hvAuto s hsB dir m b
  let line (t : ℂ) : Fin n → ℂ := s + t • dir
  have hLine : Continuous line := continuous_const.add (continuous_id.smul continuous_const)
  have hLineB : ∀ᶠ t : ℂ in 𝓝 0, line t ∈ B := by
    apply hLine.continuousAt.eventually_mem
    exact hBall.mem_nhds (by simpa [line] using hsB)
  have hwValue : value w = fun x => ∑ i ∈ Finset.range m, b i * lineJet Gr s dir i x := by
    funext x
    rw [← hEval x w, hw (ev x)]
    have heq : (fun t => ev x (v (line t))) =ᶠ[𝓝 0] fun t => Gr (line t) x :=
      hLineB.mono fun t ht => hvVal (line t) (hBallSub ht) x
    exact Finset.sum_congr rfl fun i _ => congrArg (b i * ·) (heq.iteratedDeriv_eq i)
  have hwPair (J : Idx) : InCoverCuspidalAnnihilator hπ hσ fam rho J (lifts.constantTerm J (value w)) := by
    by_cases hJI : J = I
    · subst J
      let : IsClosedImmersion (iU ≫ p).hom.hom.left :=
        hU.1.isClosedSubgroup.comp (inferInstance : IsClosedImmersion p.hom.hom.left)
      let : IsAffine U.X.left := isAffine_of_isAffineHom (iU ≫ p).hom.hom.left
      have hCompare : coverParabolicConstantTerm iU hU jU (value w) = lifts.constantTerm I (value w) :=
        lifts.coverSubgroupConstantTerm_eq_constantTerm hπ hσ (iU ≫ p) I
          (hUrange.symm.trans (fam.range_radical_eq_standardUnipotent I)) (coverRepresentedRadicalLift iU jU)
          (isUnipotentLift_coverRepresentedRadicalLift iU jU hjU) (value w)
      have hZero : lifts.constantTerm I (value w) = 0 := by
        rw [← hCompare, hwValue]
        exact hCT
      rw [hZero]
      intro K' hK' ψ hψ hcus x
      change coverLeviTestPairing fam I hπ hσ ψ 0 x = 0
      simp [coverLeviTestPairing]
    · intro K' hK' ψ hψ hcus x
      let obs (φ : E → ℂ) := coverLeviTestPairing fam J hπ hσ ψ (lifts.constantTerm J φ) x
      change obs (value w) = 0
      have hObs (R' : ℝ) (L' : Subgroup E) (_ : IsFiniteLevelSubgroup π L') :
          ∃ T : UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R' L' →L[ℂ] ℂ,
            ∀ z, T z = obs (UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R' L' z) := by
        obtain ⟨T, hT⟩ := coverCuspidalTestEvaluation hπ hσ (lifts.isLift_representedRadicalLift J)
          rho hN hrho hsmooth hcalc (max R' 0) L' (le_max_right _ _) K' hK' ψ hψ hcus
        let weaken := UniformGrowthFrechetSpace.weakenCLM hsmooth hcalc rho π σ hN hrho
          hπ.isCoveringMap (le_max_left R' 0) (le_rfl : L' ≤ L')
        refine ⟨(T x).comp weaken, fun z => ?_⟩
        rw [ContinuousLinearMap.comp_apply, (hT x (weaken z)).2,
          lifts.coverSubgroupConstantTerm_representedRadicalLift,
          UniformGrowthFrechetSpace.toFun_weakenCLM]
      obtain ⟨T, hTest⟩ := hObs R L hL
      obtain ⟨Bother, hBother⟩ := hOther J hJI
      let O : Set (Fin n → ℂ) := {z | r.IsRegularParameter hA hT (max B' Bother) (e z)}
      have hObs0 (t : U') (ht : t ∈ D) : T (f t) = 0 := by
        rw [hTest]
        refine eqOn_frechetObservation hE' e obs hObs (isMeromorphicOn_const 0)
          (O := O) (r.isOpen_regularParameter_inCoordinates hA hT _ e)
          (r.nonempty_regularParameter_inCoordinates hA hT _ e) ?_ hL hf
          (fun z hz => (hChart z hz).1) t ht (mem_univ _)
        intro z hz
        change obs (E' (e z)) = 0
        rw [hB' (e z) (ParabolicRootPresentation.IsRegularParameter.mono r hA hT (le_max_left B' Bother) hz)]
        exact hBother (e z) (ParabolicRootPresentation.IsRegularParameter.mono r hA hT
          (le_max_right B' Bother) hz)
          K' hK' ψ hψ hcus x
      have hZeroB : EqOn (fun z => T (v z)) 0 B := by
        refine EqOn.of_subset_closure (s := B ∩ good) (fun z hz => ?_)
          ((hv T).continuousOn.mono hBallSub) continuousOn_const inter_subset_left (fun z hz => ?_)
        · rcases hz with ⟨hzB, ⟨t, ht, rfl⟩⟩
          rw [hvGood t ht (hBallSub hzB), map_smul, hObs0 t ht, smul_zero]
          rfl
        · exact hBall.inter_closure ⟨hz, hGoodClosure (hWsub (hBallSub hz)).1⟩
      have hEq0 : (fun t => T (v (line t))) =ᶠ[𝓝 0] fun _ => 0 :=
        hLineB.mono fun _ ht => hZeroB ht
      rw [← hTest w, hw T]
      change (∑ i ∈ Finset.range m, b i * iteratedDeriv i (fun t => T (v (line t))) 0) = 0
      simp only [hEq0.iteratedDeriv_eq, iteratedDeriv_const, ite_self, mul_zero, Finset.sum_const_zero]
  have hZero := coverAutomorphicCuspidalVanishing hπ hσ fam lifts rho hN hsmooth hcalc
    K hKmax hKIwasawa (value w) hwAuto hwPair
  intro x
  exact congrFun (hwValue.symm.trans hZero) x

end Langlands.Covering.CentralCover
