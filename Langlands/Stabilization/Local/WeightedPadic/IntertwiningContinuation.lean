import Langlands.Stabilization.Local.WeightedPadic.IntertwiningCone

/-! # A common domain for the rational compact operators -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Stabilization.Local.WeightedPadic.StandardChart
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral Weighted TwistPolynomial
open Langlands.AlgebraicGeometry.PointTopology
open Plancherel Aubert.General Plancherel.StandardIntertwining
open Plancherel.DynamicOppositeStandardIntertwining
open Plancherel.DynamicCommonLeviComposition Plancherel.DynamicCommonLeviCompact
open Plancherel.DynamicCommonLeviContinuation Plancherel.ActualCommonLeviTensor
open Plancherel.DynamicCommonLeviPresentationComparison Plancherel.DynamicCommonLeviStructuralComparison
open Plancherel.DynamicCommonLeviPresentationReduction Plancherel.DynamicCommonLeviPresentations
open Plancherel.UnramifiedOperatorFamily GroupScheme.MatrixRepresentation
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected
  dynamicOppositeStandardIntertwiningNonarchimedeanGroup centralizerClosedImmersion centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  equalitySubgroupMeasurable equalitySubgroupBorel equalityIntersectionMeasurable equalityIntersectionBorel
  equalityQuotientMeasurable equalityQuotientBorel

set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
set_option quotPrecheck false
universe v u

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  (L Q : SourceLevi X M) (e : HeightImage M.α ≃+ Λ)
  {χ ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ X.G}
  (s : Realizes χ χ L.L.incl L.L.levi L.L.radical)
  (t : Realizes ψ ψ Q.L.incl Q.L.levi Q.L.radical)
  (hc : Dynamic.centralizer ψ = Dynamic.centralizer χ)
  (K : OpenSubgroup (rationalPoints X.G)) (hK : IsCompact (K : Set (rationalPoints X.G)))
  (hχK : ∀ g : rationalPoints X.G, ∃ p : parabolic χ, ∃ k : K, g = p.val * k.val)
  (hψK : ∀ g : rationalPoints X.G, ∃ p : parabolic ψ, ∃ k : K, g = p.val * k.val)

local notation "G₀" => rationalPoints X.G
local notation "M₀" => rationalPoints M.G
local notation "Xχ" => unramifiedCharacters (normCharacters χ)

/-- Restriction of the common Levi parameters along the twisted height. -/
def LiftsHeight (φ : ComplexTwist Λ → Xχ) : Prop :=
  Continuous φ ∧ ∀ z m, ((parameterTransport χ (φ z)).val (leviEquiv s m) : ℂ) =
    twistValues z (e ((twistedHeight M.α).height m))

variable {T : CommGroupScheme (Spec (CommRingCat.of F))} {a : T.toGrp ⟶ M.G}
  (r : ParabolicRootPresentation L.L.incl L.L.levi a)
  (r' : ParabolicRootPresentation Q.L.incl Q.L.levi a)

omit [Module ℝ E] in
private theorem lift_compatible : LiftsHeight L e s (fun z =>
    (characterComparison χ χ r s).symm (pointLift L e r z)) := by
  refine ⟨(characterComparison χ χ r s).symm.continuous.comp
    ((parabolicLeviUnramifiedCharactersHomeomorph r).continuous.comp (continuous_lift e)), ?_⟩
  intro z m
  have he : parameterPointComparison χ χ s ((parameterHomeomorph χ).symm (leviEquiv s m)) =
      parabolicLeviPointHomeomorph r m := by
    apply Subtype.ext
    rw [parameterPointComparison_coe,ContinuousMulEquiv.apply_symm_apply,leviEquiv_val,
      parabolicLeviPointHomeomorph_apply_coe,L.L.points]
  change ((pointLift L e r z).val (parameterPointComparison χ χ s
    ((parameterHomeomorph χ).symm (leviEquiv s m))) : ℂ) = _
  rw [he, pointLift, parabolicLeviUnramifiedCharactersHomeomorph_apply,
    ContinuousMulEquiv.symm_apply_apply, lift_apply]

/-- The open set and the lifted translate can be chosen before the inducing
representation. This allows the use of a single convergence set for projections. -/
def HasCommonStart : Prop :=
  ∃ (φ : ComplexTwist Λ → Xχ) (z : ComplexTwist Λ) (Ω : Set Xχ), LiftsHeight L e s φ ∧
    (∀ b, φ (z * unitary b) ∈ Ω) ∧
    ∀ A : SmoothRep.{0,0,u} ℂ (levi χ), A.IsAdmissible → A.HasFiniteLength →
      IsUnitarizable A.representation →
      ∃ p : ContinuedPair χ X.D.reductive K hK χ rfl hχK ψ hc hψK A, p.region = Ω

include t r r' in
private theorem commonStart_aux (hL : CommonLevi L Q) :
    HasCommonStart.{v,u} L e s hc K hK hχK hψK := by
  let t' : Realizes χ ψ Q.L.incl Q.L.levi Q.L.radical := ⟨t.parabolic,t.levi.trans hc,t.radical⟩
  let g := presentationPointData F X.G X.D.reductive χ χ ψ rfl hc T M.G L.L.P Q.L.P _ _
    L.L.incl L.L.levi Q.L.incl Q.L.levi a L.L.radical Q.L.radical r s t' K hχK hψK
  let : Fintype (relativeWeylGroup r.data.i) := g.weyl
  have := X.D.reductive.smooth
  have := X.D.reductive.isSeparated
  let : Mono r.data.i.hom.hom.left := r.isCompatible.maximalSplit.isSplitSubtorus.mono
  let : Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left := by
    let := r.isCompatible.splitComponent.1.isSplitSubtorus.mono
    let := r.isCompatible.levi.isClosedSubgroup.mono
    let := r.isCompatible.parabolic.isClosedSubgroup.mono
    have : Mono (a ≫ L.L.levi ≫ L.L.incl).hom.hom.left := by
      change Mono (a.hom.hom.left ≫ L.L.levi.hom.hom.left ≫ L.L.incl.hom.hom.left)
      infer_instance
    exact mono_of_mono_fac (congrArg (fun z => z.hom.hom.left) r.isCompatible.factor_comp)
  let B := weylInducedCharacterForm r.isCompatible.splitComponent.1.isSplitSubtorus.1
    r.isCompatible.maximalSplit.isSplitSubtorus.1 r.data.f r.data.i
  let o := oppositeData X.D.reductive
    (CommGroupScheme.groupHom (-r'.splitComponentCocharacter) ≫ a ≫ Q.L.levi ≫ Q.L.incl)
  let C := parabolicPointUnramifiedIntertwiningRegion r B L.L.radical o.q o.v
  obtain ⟨N,ρ,hρ,hdecay⟩ := parabolicCharacterDecayInput_of_statements relativeRootSystem
    centralSplitTorusCharacter F X.G X.D.reductive T M.G L.L.P Q.L.P o.Q _ _ o.V
    L.L.incl L.L.levi Q.L.incl Q.L.levi a L.L.radical Q.L.radical o.q o.v r r'
    hL.1 L.L.unipotent Q.L.unipotent o.represented o.radical g.decomposition g.radical_closed K hK
    g.factorization
  let : Nonempty (Fin (N+1)) := ⟨0⟩
  have hcone := parabolicOppositeConeDecay_of_characterDecay r L.L.unipotent rfl rfl
    g.decomposition g.radical_closed K hK ρ hρ C hdecay
  have hsq := parabolicSquaredModulusInput_of_statements relativeRootSystem centralSplitTorusCharacter
    F X.G X.D.reductive T M.G L.L.P Q.L.P _ _ L.L.incl L.L.levi Q.L.incl Q.L.levi a L.L.radical
    Q.L.radical r r' hL.1 L.L.unipotent Q.L.unipotent g.decomposition g.radical_closed
    g.decomposition' g.radical_closed'
  let qν := presentationQuotientMeasure χ χ s K ψ t' hK
  let μU := presentationRadicalHaar χ K ψ t' hK
  let μI := presentationIntersectionHaar χ χ s K ψ t' hK
  have hμ := presentationQuotientMeasure_isCompatible χ χ s K ψ t' hK
  have hne : ∀ R, (C R).Nonempty := parabolicPointUnramifiedIntertwiningRegion_nonempty
    r r' hL.1 L.L.unipotent o.represented o.radical B (weylInducedCharacterForm_nondegenerate _ _ _ _)
  obtain ⟨z,S,ho,hz,hdom⟩ := cone_start L Q e r r' hL g.decomposition g.radical_closed
    g.decomposition' g.radical_closed' g.parabolic_closed K hK g.factorization
    g.projection_continuous qν μU μI hμ hsq ρ hρ C hne hcone
  let cc := characterComparison χ χ r s
  let Ω := cc ⁻¹' S
  have hΩo : IsOpen Ω := ho.preimage cc.continuous
  have hφ : ∀ b, cc.symm (pointLift L e r (z * unitary b)) ∈ Ω := by
    intro b
    show cc (cc.symm _) ∈ S
    rw [cc.apply_symm_apply]
    exact hz b
  have hΩne : Ω.Nonempty := ⟨_,hφ 0⟩
  refine ⟨_,z,Ω,lift_compatible L e s r,hφ,fun A hadm hfin hunit => ?_⟩
  let π := presentationRepresentation χ χ s A
  have hadm' : π.IsAdmissible := representationOfEq_isAdmissible' (leviPoints_eq χ χ s) A hadm
  have hfin' : π.HasFiniteLength := representationOfEq_hasFiniteLength' (leviPoints_eq χ χ s) A hfin
  have hunit' : IsUnitarizable π.representation :=
    hunit.comp (subgroupHomeomorphOfEq (leviPoints_eq χ χ s)).toMonoidHom
  obtain ⟨hfullS,hbound⟩ := hdom π hadm' hunit'
  have hδ := parabolicRadical_isUnimodular F X.G X.D.reductive T M.G L.L.P _ L.L.incl L.L.levi a
    L.L.radical r L.L.unipotent g.radical_closed
  have hδ' := parabolicRadical_isUnimodular F X.G X.D.reductive T M.G Q.L.P _ Q.L.incl Q.L.levi a
    Q.L.radical r' Q.L.unipotent g.radical_closed'
  obtain ⟨_,_,_,hfull,hrat,_⟩ := parabolicLevi_intertwiningConclusion_of_dominated.{0,u,u}
    r r' hL.1 L.L.unipotent Q.L.unipotent rfl rfl rfl g.decomposition g.radical_closed hδ K
    g.parabolic_closed hK g.factorization g.projection_continuous g.decomposition' g.radical_closed'
    hδ' g.parabolic_closed' g.factorization' g.projection_continuous' qν μU μI hμ hsq π hadm' hfin' S
    ⟨⟨_, hz 0⟩,ho,hfullS,compactIntegralLocallyDominatedOn_saturation g.decomposition g.radical_closed
      hδ K g.parabolic_closed hK g.factorization (parabolicLeviRationalNormCharacters r)
      (continuous_parabolicLeviRationalNormCharacters r) g.projection_continuous π _ qν ho (hbound hδ)⟩
  have hSD := subset_unramifiedTwistOrbitSaturation (parabolicLeviRationalNormCharacters r) π S
  have hΩ : Ω ⊆ pairFullDomainRegion χ K hK χ rfl ψ A := fun w hw =>
    mem_pairFullDomainRegion χ χ ψ rfl r s t' g.decomposition g.radical_closed K hK A w
      (hfull ⟨cc w,hSD hw⟩)
  let δ := commonSquaredModulus χ χ ψ rfl hc s t' g.decomposition g.radical_closed
    g.decomposition' g.radical_closed' hsq
  have h1 := (isRationalOperatorOn_comparison_iff χ χ r s S _).mpr (hrat.restrict hSD)
  have h2 := (h1.precomp (compactPictureComparison χ χ rfl s g.decomposition K A).toLinearEquiv.symm.toLinearMap).postcomp
    (targetPictureComparison χ χ ψ hc s t' g.decomposition' K A).toLinearEquiv.toLinearMap
  have hop := operatorSquare X.D.reductive χ χ ψ rfl hc r s t' g.decomposition g.radical_closed
    g.decomposition' g.radical_closed' g.parabolic_closed g.parabolic_closed' K hK g.factorization
    g.factorization' g.projection_continuous g.projection_continuous' hχK hψK A hδ hδ' hsq
  have hJ : IsRationalOperatorOn Ω
      (restrictedCompactFamily χ X.D.reductive K hK χ rfl hχK ψ hc hψK δ A Ω hΩ) := by
    convert h2 using 1
    funext w
    exact (hop w.val (hΩ w.property) (hfull ⟨cc w.val,hSD w.property⟩)).symm
  exact ⟨⟨δ,Ω,hΩo,hΩne,hΩ,pairContinuation χ X.D.reductive K hK χ rfl hχK ψ hc hψK δ A Ω hΩ
      hΩo hΩne subset_rfl hJ⟩,rfl⟩

include t in
theorem commonStart (hL : CommonLevi L Q) : HasCommonStart.{v,u} L e s hc K hK hχK hψK := by
  obtain ⟨T,a,ha⟩ := (splitComponentStatement F M.G M.D.reductive).1
  obtain ⟨r⟩ := parabolicRootPresentationExistence F X.G X.D.reductive L.L.P M.G T
    L.L.incl L.L.levi a L.L.parabolic L.L.rational ha
  obtain ⟨r'⟩ := parabolicRootPresentationExistence F X.G X.D.reductive Q.L.P M.G T
    Q.L.incl Q.L.levi a Q.L.parabolic Q.L.rational ha
  exact commonStart_aux L Q e s t hc K hK hχK hψK r r' hL

end Langlands.Stabilization.Local.WeightedPadic.StandardChart
