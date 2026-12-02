import Langlands.Representation.Plancherel.ActualCommonLeviUnitaryThreshold
import Langlands.Representation.Plancherel.ParabolicLeviModerateGrowth
import Langlands.Representation.Plancherel.RationalModerateGrowthUniformization
import Langlands.Representation.Plancherel.RationalCoefficientModerateGrowthProof
import Langlands.Representation.Plancherel.IntertwiningCone
import Langlands.Representation.Plancherel.RationalRealParameterExtension
import Langlands.Representation.Plancherel.ParabolicIntertwiningTopology
import Langlands.Representation.Plancherel.AmbientCharacterIntertwiningCone
import Langlands.Representation.Plancherel.SplitTorusPositiveCharacter
import Langlands.Representation.Plancherel.ParabolicRootCone
import Langlands.Representation.Plancherel.RationalRestrictionSurjectivity
import Langlands.GroupScheme.Rational.ParabolicRootPresentationExistenceReduction
import Langlands.GroupScheme.Rational.GenericMinimalParabolicProof
import Langlands.GroupScheme.Rational.RelativeRootNegationProof
import Langlands.GroupScheme.Rational.MaximalSplitGeneratedCell

/-! # Common convergence domains of the three integrals of a triple `(ψ₀, ψ₁, ψ₀⁻¹)` -/

noncomputable section

set_option maxRecDepth 4096
set_option quotPrecheck false

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure Topology
open scoped CategoryTheory.MonObj NNReal TensorProduct
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Plancherel.DynamicCommonLeviPresentations

open DynamicOppositeStandardIntertwining

attribute [local instance]
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsAffine
  DynamicOppositeStandardIntertwining.centralizerClosedImmersion
  DynamicOppositeStandardIntertwining.centralizerAffine

variable {F : Type u} [Field F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (χ ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)

/-- **A presentation on a prescribed maximal split torus.** Let `r₀` be a compatible root
presentation on the common Levi model `l₀ ≫ p₀ = Z_G(χ)` with split component `a`, maximal split
torus `i₀ : T₀ → G` and factorization `f₀ : T → T₀` of `a`. For a cocharacter `ψ` with
`Z_G(ψ) = Z_G(χ)`, the parabolic `P_G(ψ)` has a complete presentation on the same `T₀`, `i₀`,
`f₀`: `ψ = ξ ∘ i₀` for the image `ξ` in `T₀` of the factorization of `ψ` through `a`, and a
generic refinement of `ξ` with its simple-root face realizes `P_G(ψ)` and `Z_G(ψ)` as standard
subgroups. -/
def parabolicDataOnTorus (hG : IsConnectedReductive G)
    (hψ : Dynamic.centralizer ψ = Dynamic.centralizer χ)
    {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {a : T.toGrp ⟶ parameterScheme χ} (ha : IsSplitComponent a)
    {P₀ : GroupScheme (Spec (CommRingCat.of F))} {p₀ : P₀ ⟶ G}
    {l₀ : parameterScheme χ ⟶ P₀} (r₀ : ParabolicRootPresentation p₀ l₀ a)
    (h₀ : l₀ ≫ p₀ = Dynamic.Affine.centralizerHom χ) :
    ParabolicData χ ψ T a := by
  have hZ : (Dynamic.centralizer ψ).IsRepresentedBy
      (Dynamic.Affine.centralizerHom χ) := by
    rw [hψ]
    exact Dynamic.Affine.isRepresentedBy_centralizerHom χ
  let d := fixedLeviParabolicModel hG ψ hZ
  let U := Dynamic.Affine.unipotentScheme ψ
  let hU := Dynamic.Affine.isRepresentedBy_unipotentHom ψ
  let n := Dynamic.unipotentToParabolic d.parabolic_rep hU
  have hn : n ≫ d.p = Dynamic.Affine.unipotentHom ψ :=
    Dynamic.unipotentToParabolic_comp d.parabolic_rep hU
  have hUn : (Dynamic.unipotent ψ).IsRepresentedBy (n ≫ d.p) := by
    rw [hn]
    exact hU
  letI : IsAffineHom d.P.X.hom := d.levi.isAffineHom
  have hrad : LeviSubgroup.IsGeometricUnipotentRadical n :=
    (dynamicGeometricUnipotentRadical F G hG ψ d.P U d.p n
      d.parabolic_rep hUn).leviSubgroup
  have hψT := ha.exists_cocharacter_factor_of_dynamicCentralizer ψ hZ
  let ψT := Classical.choose hψT
  let ξ := RealTorusSpace.cocharacterMapInt r₀.data.f ψT
  have hξ : CommGroupScheme.groupHom ξ ≫ r₀.data.i = ψ := by
    change (CommGroupScheme.groupHom ψT ≫ CommGroupScheme.groupHom r₀.data.f) ≫ r₀.data.i = ψ
    rw [Category.assoc, r₀.isCompatible.factor_comp, h₀]
    exact Classical.choose_spec hψT
  have hi := r₀.isCompatible.maximalSplit
  have hstd := exists_generic_standardFace_realizing relativeRootNegation hG r₀.data.i hi ξ
  let ν := Classical.choose hstd
  have hν := Classical.choose_spec hstd
  have hP : SubgroupFunctor.range d.p =
      Dynamic.parabolic (CommGroupScheme.groupHom ξ ≫ r₀.data.i) := by
    rw [hξ]
    exact d.parabolic_rep.2
  have hM : SubgroupFunctor.range (d.l ≫ d.p) =
      Dynamic.centralizer (CommGroupScheme.groupHom ξ ≫ r₀.data.i) := by
    rw [hξ, d.comp, hψ]
    exact (Dynamic.Affine.isRepresentedBy_centralizerHom χ).2
  exact
    { P := d.P
      U := U
      p := d.p
      l := d.l
      n := n
      r :=
        { data := ⟨r₀.data.T, r₀.data.i, ν, simpleRootFace r₀.data.i ν ξ, r₀.data.f⟩
          isCompatible :=
            { parabolic := d.parabolic
              levi := d.levi
              splitComponent := ha
              maximalSplit := hi
              generic := hν.1
              subset_simpleRoots := simpleRootFace_subset r₀.data.i ν ξ
              parabolic_eq := hP.trans hν.2.2.2.1.symm
              levi_eq := hM.trans hν.2.2.2.2.symm
              factor_comp := by rw [r₀.isCompatible.factor_comp, h₀, d.comp]
              minimal := genericMinimalParabolic F G hG r₀.data.T r₀.data.i hi ν hν.1
              minimal_le := hν.2.1.trans hP.ge
              realization := ⟨ξ, hν.2.2.1, hP, hM⟩ } }
      levi_comp := d.comp
      radical := hrad
      realizes :=
        { parabolic := d.parabolic_rep.2
          levi := by rw [d.comp]; exact
            (Dynamic.Affine.isRepresentedBy_centralizerHom χ).2
          radical := hUn.2 } }

/-- **Root signs of a presentation.** For a presentation of `P_G(ψ)` with Levi `Z_G(χ)` on the
split component `a`, and a split-component cocharacter `ψ_T` with
`ψ_T ≫ a ≫ Z_G(χ) = ψ`, the presentation's split-component cocharacter and `ψ_T` have positive
pairing with the same relative roots. -/
theorem pos_iff_of_parabolicData (hG : IsConnectedReductive G)
    {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {a : T.toGrp ⟶ parameterScheme χ} (ha : IsSplitComponent a)
    (d : ParabolicData χ ψ T a) (ψT : cocharacterLattice T)
    (hψT : CommGroupScheme.groupHom ψT ≫ a ≫ Dynamic.Affine.centralizerHom χ = ψ)
    (α : characterLattice T) (hα : α ∈ relativeRoots (a ≫ d.l ≫ d.p)) :
    0 < latticePairing T α d.r.splitComponentCocharacter ↔ 0 < latticePairing T α ψT := by
  have := hG.smooth
  have hTs : IsSplitTorus T.toGrp := ha.1.1.1
  have h1 := d.r.subgroupRelativeRoots_radical d.radical
  rw [d.realizes.radical] at h1
  have h2 := RelativeRoot.subgroupRelativeRoots_dynamicUnipotent (a ≫ d.l ≫ d.p) hTs ψT
  rw [d.levi_comp, hψT, ← d.levi_comp, h1] at h2
  have h3 := Set.ext_iff.mp h2 α
  simp only [positiveRelativeRoots, Set.mem_ofPred_eq] at h3
  exact ⟨fun h => (h3.mp ⟨hα, h⟩).2, fun h => (h3.mpr ⟨hα, h⟩).2⟩

/-- **Negative root signs of a presentation**, by negation of the root. -/
theorem neg_iff_of_parabolicData [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {a : T.toGrp ⟶ parameterScheme χ} (ha : IsSplitComponent a)
    (d : ParabolicData χ ψ T a) (ψT : cocharacterLattice T)
    (hψT : CommGroupScheme.groupHom ψT ≫ a ≫ Dynamic.Affine.centralizerHom χ = ψ)
    (α : characterLattice T) (hα : α ∈ relativeRoots (a ≫ d.l ≫ d.p)) :
    latticePairing T α d.r.splitComponentCocharacter < 0 ↔ latticePairing T α ψT < 0 := by
  let : Mono d.r.data.i.hom.hom.left := d.r.isCompatible.maximalSplit.isSplitSubtorus.mono
  have hneg := parabolic_neg_mem_relativeRoots d.r
    (relativeRootSystem F G hG d.r.data.T d.r.data.i d.r.isCompatible.maximalSplit) ha.1.1.1
    d.r.isCompatible.maximalSplit.isSplitSubtorus.1 hα
  have h := pos_iff_of_parabolicData χ ψ hG ha d ψT hψT (-α) hneg
  simp only [map_neg, LinearMap.neg_apply, Left.neg_pos_iff] at h
  exact h

end Langlands.Plancherel.DynamicCommonLeviPresentations

namespace Langlands.Plancherel.ActualCommonLeviV3

open Aubert.General Induction DynamicOppositeStandardIntertwining
open DynamicCommonLeviComposition DynamicCommonLeviCompact DynamicCommonLeviContinuation
open ActualCommonLeviTensor ActualCommonLeviCompactTensor UnramifiedOperatorFamily
open CompactInduction

attribute [local instance]
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningT2Space
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsTopologicalGroup
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningT2Space2
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningLocallyCompactSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningNonarchimedeanGroup
  DynamicOppositeStandardIntertwining.centralizerClosedImmersion
  DynamicOppositeStandardIntertwining.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicCommonLeviContinuation.radicalMeasurable
  DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable
  DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable
  DynamicCommonLeviContinuation.quotientBorel
  ambientMeasurable ambientBorel leviMeasurable leviBorel
  leviLocallyCompact parabolicLocallyCompact

open StandardIntertwining DynamicCommonLeviPresentationComparison DynamicCommonLeviStructuralComparison
open DynamicCommonLeviPresentationReduction DynamicCommonLeviPresentations
open Langlands.GroupScheme.MatrixRepresentation

attribute [local instance]
  equalitySubgroupMeasurable equalitySubgroupBorel equalityIntersectionMeasurable equalityIntersectionBorel
  equalityQuotientMeasurable equalityQuotientBorel

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (hG : IsConnectedReductive G)
  (K : OpenSubgroup (RationalPoint F G.X)) (hK : IsCompact (K : Set (RationalPoint F G.X)))
  (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (hψ : Dynamic.centralizer ψ = Dynamic.centralizer χ)
  (hψK : ∀ g : RationalPoint F G.X, ∃ p : parabolic ψ, ∃ k : K,
    g = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))
  (ψ' : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (hψ' : Dynamic.centralizer ψ' = Dynamic.centralizer χ)
  (A : SmoothRep.{0, u, uV} ℂ (levi χ))

include hG hψ' hψK in
/-- **Explicit convergence threshold for admissible inducing data of finite length.** For
compatible root presentations of the source and target parabolics on one Levi model and one
split component, and an admissible inducing representation of finite length, there is a real
threshold `R` such that every parameter whose presentation character lies in the strict
full-root region of threshold `R` is in `pairFullDomainRegion`. -/
theorem exists_threshold_mem_pairFullDomainRegion_of_finiteLength
    {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {M P P' Q U U' V : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    {p : P ⟶ G} {l : M ⟶ P} {p' : P' ⟶ G} {l' : M ⟶ P'} {a : T.toGrp ⟶ M}
    {n : U ⟶ P} {n' : U' ⟶ P'} {q : Q ⟶ G} {v : V ⟶ Q}
    (r : ParabolicRootPresentation p l a) (r' : ParabolicRootPresentation p' l' a)
    (hLevi : l ≫ p = l' ≫ p')
    (hn : LeviSubgroup.IsGeometricUnipotentRadical n) (hn' : LeviSubgroup.IsGeometricUnipotentRadical n')
    (hQ : (Dynamic.parabolic
      (CommGroupScheme.groupHom (-r'.splitComponentCocharacter) ≫ a ≫ l' ≫ p')).IsRepresentedBy q)
    (hv : LeviSubgroup.IsGeometricUnipotentRadical v)
    (s : Realizes χ ψ p l n) (s' : Realizes χ ψ' p' l' n')
    [Fintype (relativeWeylGroup r.data.i)]
    (hadm : A.IsAdmissible) (hfin : A.HasFiniteLength) :
    haveI : Mono r.data.i.hom.hom.left := r.isCompatible.maximalSplit.isSplitSubtorus.mono
    haveI : Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left := by
      let := r.isCompatible.splitComponent.1.isSplitSubtorus.mono
      let := r.isCompatible.levi.isClosedSubgroup.mono
      let := r.isCompatible.parabolic.isClosedSubgroup.mono
      have : Mono (a ≫ l ≫ p).hom.hom.left := by
        change Mono (a.hom.hom.left ≫ l.hom.hom.left ≫ p.hom.hom.left)
        infer_instance
      exact mono_of_mono_fac (congrArg (fun z => z.hom.hom.left) r.isCompatible.factor_comp)
    ∃ R : ℝ, ∀ z : unramifiedCharacters (normCharacters χ),
      characterComparison χ ψ r s z ∈ parabolicPointUnramifiedIntertwiningRegion r
          (weylInducedCharacterForm r.isCompatible.splitComponent.1.isSplitSubtorus.1
            r.isCompatible.maximalSplit.isSplitSubtorus.1 r.data.f r.data.i) n q v R →
        z ∈ pairFullDomainRegion χ K hK ψ hψ ψ' A := by
  let g := presentationPointData F G hG χ ψ ψ hψ hψ T M P P U U
    p l p l a n n r s s K hψK hψK
  have h' : IsSemidirectDecomposition ((SubgroupFunctor.range p').carrier (Over.mk (𝟙 _)))
      (parabolicLeviPointSubgroup p l) ((SubgroupFunctor.range (n' ≫ p')).carrier (Over.mk (𝟙 _))) := by
    rw [parabolicPoints_eq χ ψ' s', leviPoints_eq χ ψ s, radicalPoints_eq χ ψ' s']
    exact commonDecomposition χ ψ' hψ'
  have hU' : IsClosed (((SubgroupFunctor.range (n' ≫ p')).carrier (Over.mk (𝟙 _))) :
      Set (rationalPoints G)) := by
    rw [radicalPoints_eq χ ψ' s']
    exact radical_isClosed ψ'
  have := hG.smooth
  have := hG.isSeparated
  let : Mono r.data.i.hom.hom.left := r.isCompatible.maximalSplit.isSplitSubtorus.mono
  let : Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left := by
    let := r.isCompatible.splitComponent.1.isSplitSubtorus.mono
    let := r.isCompatible.levi.isClosedSubgroup.mono
    let := r.isCompatible.parabolic.isClosedSubgroup.mono
    have : Mono (a ≫ l ≫ p).hom.hom.left := by
      change Mono (a.hom.hom.left ≫ l.hom.hom.left ≫ p.hom.hom.left)
      infer_instance
    exact mono_of_mono_fac (congrArg (fun z => z.hom.hom.left) r.isCompatible.factor_comp)
  let B := weylInducedCharacterForm r.isCompatible.splitComponent.1.isSplitSubtorus.1
    r.isCompatible.maximalSplit.isSplitSubtorus.1 r.data.f r.data.i
  let C := parabolicPointUnramifiedIntertwiningRegion r B n q v
  let π := presentationRepresentation χ ψ s A
  have hadm' : π.IsAdmissible := representationOfEq_isAdmissible' (leviPoints_eq χ ψ s) A hadm
  have hfin' : π.HasFiniteLength :=
    representationOfEq_hasFiniteLength' (leviPoints_eq χ ψ s) A hfin
  let : LocallyCompactSpace (parabolicLeviPointSubgroup p l) :=
    (isClosed_parabolicLeviPointSubgroup r).locallyCompactSpace
  obtain ⟨N, ρ, hρ, hdecay⟩ := parabolicCharacterDecayInput_of_statements relativeRootSystem
    centralSplitTorusCharacter F G hG T M P P' Q U U' V p l p' l' a n n' q v r r'
    hLevi hn hn' hQ hv g.decomposition g.radical_closed K hK g.factorization
  let : Nonempty (Fin (N + 1)) := ⟨0⟩
  have hcone := parabolicOppositeConeDecay_of_characterDecay r hn rfl rfl
    g.decomposition g.radical_closed K hK ρ hρ C hdecay
  have hsq := parabolicSquaredModulusInput_of_statements relativeRootSystem centralSplitTorusCharacter
    F G hG T M P P' U U' p l p' l' a n n' r r' hLevi hn hn'
    g.decomposition g.radical_closed h' hU'
  let pairMeasure := presentationQuotientMeasure χ ψ s K ψ' s' hK
  let μU := presentationRadicalHaar χ K ψ' s' hK
  let μI := presentationIntersectionHaar χ ψ s K ψ' s' hK
  have hμ := presentationQuotientMeasure_isCompatible χ ψ s K ψ' s' hK
  have hgrowth : HasCommonCoefficientGrowth π
      (fun m => rationalMatrixNorm F ρ (m : rationalPoints G)) :=
    parabolicLevi_exists_coefficientGrowth r
      (rationalFiniteLengthModerateGrowth_of_coefficientGrowth rationalCoefficientModerateGrowth)
      ρ hρ π hadm' hfin'
  obtain ⟨R, hfullC, -⟩ := exists_region_convergence_domination_of_coneDecay
    r r' hLevi hn hn' rfl rfl rfl g.decomposition g.radical_closed h' hU'
    g.parabolic_closed K hK g.factorization g.projection_continuous pairMeasure μU μI hμ hsq ρ hρ C hcone
    π hadm' hgrowth
  refine ⟨R, fun z hz => ?_⟩
  exact mem_pairFullDomainRegion χ ψ ψ' hψ r s s' g.decomposition g.radical_closed K hK A z
    (hfullC ⟨characterComparison χ ψ r s z, hz⟩)

include hG hψ' hψK in
/-- **The finite-length threshold on the Levi parameters themselves.** For presentations sharing
the actual centralizer scheme of `χ` and one split component, and an admissible inducing
representation of finite length, the threshold of
`exists_threshold_mem_pairFullDomainRegion_of_finiteLength` reads directly on the unramified
parameters of the centralizer scheme. -/
theorem exists_threshold_mem_pairFullDomainRegion_of_data_finiteLength
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {a : T.toGrp ⟶ parameterScheme χ}
    (d₁ : ParabolicData χ ψ T a) (d₂ : ParabolicData χ ψ' T a)
    (o : OppositeData (CommGroupScheme.groupHom (-d₂.r.splitComponentCocharacter) ≫ a ≫
      d₂.l ≫ d₂.p))
    [Fintype (relativeWeylGroup d₁.r.data.i)]
    (hadm : A.IsAdmissible) (hfin : A.HasFiniteLength) :
    haveI : Mono d₁.r.data.i.hom.hom.left := d₁.r.isCompatible.maximalSplit.isSplitSubtorus.mono
    haveI : Mono (CommGroupScheme.groupHom d₁.r.data.f).hom.hom.left := by
      let := d₁.r.isCompatible.splitComponent.1.isSplitSubtorus.mono
      let := d₁.r.isCompatible.levi.isClosedSubgroup.mono
      let := d₁.r.isCompatible.parabolic.isClosedSubgroup.mono
      have : Mono (a ≫ d₁.l ≫ d₁.p).hom.hom.left := by
        change Mono (a.hom.hom.left ≫ d₁.l.hom.hom.left ≫ d₁.p.hom.hom.left)
        infer_instance
      exact mono_of_mono_fac (congrArg (fun z => z.hom.hom.left) d₁.r.isCompatible.factor_comp)
    ∃ R : ℝ, ∀ z : unramifiedCharacters (normCharacters χ),
      z ∈ parabolicUnramifiedIntertwiningRegion d₁.r
          (weylInducedCharacterForm d₁.r.isCompatible.splitComponent.1.isSplitSubtorus.1
            d₁.r.isCompatible.maximalSplit.isSplitSubtorus.1 d₁.r.data.f d₁.r.data.i)
          d₁.n o.q o.v R →
        z ∈ pairFullDomainRegion χ K hK ψ hψ ψ' A := by
  let : LocallyOfFiniteType (parameterScheme χ).X.hom := parameterScheme_locallyOfFiniteType χ
  obtain ⟨R, hR⟩ := exists_threshold_mem_pairFullDomainRegion_of_finiteLength χ hG K hK ψ hψ hψK
    ψ' hψ' A d₁.r d₂.r (d₁.levi_comp.trans d₂.levi_comp.symm) d₁.radical d₂.radical o.represented
    o.radical d₁.realizes d₂.realizes hadm hfin
  refine ⟨R, fun z hz => hR z ?_⟩
  let : Mono d₁.r.data.i.hom.hom.left := d₁.r.isCompatible.maximalSplit.isSplitSubtorus.mono
  let : Mono (CommGroupScheme.groupHom d₁.r.data.f).hom.hom.left := by
    let := d₁.r.isCompatible.splitComponent.1.isSplitSubtorus.mono
    let := d₁.r.isCompatible.levi.isClosedSubgroup.mono
    let := d₁.r.isCompatible.parabolic.isClosedSubgroup.mono
    have : Mono (a ≫ d₁.l ≫ d₁.p).hom.hom.left := by
      change Mono (a.hom.hom.left ≫ d₁.l.hom.hom.left ≫ d₁.p.hom.hom.left)
      infer_instance
    exact mono_of_mono_fac (congrArg (fun z => z.hom.hom.left) d₁.r.isCompatible.factor_comp)
  change (parabolicLeviUnramifiedCharactersHomeomorph d₁.r).symm
    (characterComparison χ ψ d₁.r d₁.realizes z) ∈ parabolicUnramifiedIntertwiningRegion d₁.r
      (weylInducedCharacterForm d₁.r.isCompatible.splitComponent.1.isSplitSubtorus.1
        d₁.r.isCompatible.maximalSplit.isSplitSubtorus.1 d₁.r.data.f d₁.r.data.i) d₁.n o.q o.v R
  rw [characterComparison_parabolicData, ContinuousMulEquiv.symm_apply_apply]
  exact hz

include hG in
/-- **A common open convergence domain for a triple `(ψ₀, ψ₁, ψ₀⁻¹)`.** Let `ψ₀`, `ψ₁` and
`ψ₂ = ψ₀⁻¹` have the centralizer of `χ`, let `G(F) = P_G(ψ₀)(F) K = P_G(ψ₁)(F) K`, and let `A`
be admissible of finite length. Then a nonempty open set of unramified parameters of `Z_G(χ)`
lies in the full domains of the three standard integrals `J_{P(ψ₁)|P(ψ₀)}`,
`J_{P(ψ₂)|P(ψ₁)}` and `J_{P(ψ₂)|P(ψ₀)}`. The cocharacter `ψ₂` is any cocharacter equal to the
inverse of `ψ₀`, so that both `(ψ₀, ψ₁, ψ₀⁻¹)` and `(ψ⁻¹, ψ₁, ψ)` are covered literally. -/
theorem exists_isOpen_subset_tripleFullDomainRegion
    (ψ₀ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (h₀ : Dynamic.centralizer ψ₀ = Dynamic.centralizer χ)
    (ψ₁ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (h₁ : Dynamic.centralizer ψ₁ = Dynamic.centralizer χ)
    (ψ₂ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (h₂ : Dynamic.centralizer ψ₂ = Dynamic.centralizer χ)
    (hinv : Dynamic.inverseCocharacter ψ₀ = ψ₂)
    (h₀K : ∀ g : RationalPoint F G.X, ∃ p : parabolic ψ₀, ∃ k : K,
      g = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))
    (h₁K : ∀ g : RationalPoint F G.X, ∃ p : parabolic ψ₁, ∃ k : K,
      g = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))
    (hadm : A.IsAdmissible) (hfin : A.HasFiniteLength) :
    ∃ D : Set (unramifiedCharacters (normCharacters χ)), IsOpen D ∧ D.Nonempty ∧
      D ⊆ pairFullDomainRegion χ K hK ψ₀ h₀ ψ₁ A ∧
      D ⊆ pairFullDomainRegion χ K hK ψ₁ h₁ ψ₂ A ∧
      D ⊆ pairFullDomainRegion χ K hK ψ₀ h₀ ψ₂ A := by
  subst hinv
  have := hG.smooth
  let : LocallyOfFiniteType (parameterScheme χ).X.hom := parameterScheme_locallyOfFiniteType χ
  obtain ⟨T, a, ha⟩ := (splitComponentStatement F (parameterScheme χ)
    (parameterScheme_isConnectedReductive χ hG)).1
  let d₀ := parabolicData χ ψ₀ hG h₀ T a ha
  let d₁ := parabolicDataOnTorus χ ψ₁ hG h₁ ha d₀.r d₀.levi_comp
  let d₂ := parabolicData χ (Dynamic.inverseCocharacter ψ₀) hG h₂ T a ha
  let o₁ := oppositeData hG
    (CommGroupScheme.groupHom (-d₁.r.splitComponentCocharacter) ≫ a ≫ d₁.l ≫ d₁.p)
  let o₂ := oppositeData hG
    (CommGroupScheme.groupHom (-d₂.r.splitComponentCocharacter) ≫ a ≫ d₂.l ≫ d₂.p)
  have : Finite (relativeWeylGroup d₀.r.data.i) :=
    hG.finite_relativeWeylGroup d₀.r.data.i d₀.r.isCompatible.maximalSplit
  let : Fintype (relativeWeylGroup d₀.r.data.i) := Fintype.ofFinite _
  have : Finite (relativeWeylGroup d₁.r.data.i) :=
    hG.finite_relativeWeylGroup d₁.r.data.i d₁.r.isCompatible.maximalSplit
  let : Fintype (relativeWeylGroup d₁.r.data.i) := Fintype.ofFinite _
  obtain ⟨R₁, hR₁⟩ := exists_threshold_mem_pairFullDomainRegion_of_data_finiteLength χ hG K hK
    ψ₀ h₀ h₀K ψ₁ h₁ A d₀ d₁ o₁ hadm hfin
  obtain ⟨R₂, hR₂⟩ := exists_threshold_mem_pairFullDomainRegion_of_data_finiteLength χ hG K hK
    ψ₁ h₁ h₁K (Dynamic.inverseCocharacter ψ₀) h₂ A d₁ d₂ o₂ hadm hfin
  obtain ⟨R₃, hR₃⟩ := exists_threshold_mem_pairFullDomainRegion_of_data_finiteLength χ hG K hK
    ψ₀ h₀ h₀K (Dynamic.inverseCocharacter ψ₀) h₂ A d₀ d₂ o₂ hadm hfin
  let : Mono d₀.r.data.i.hom.hom.left := d₀.r.isCompatible.maximalSplit.isSplitSubtorus.mono
  let : Mono (CommGroupScheme.groupHom d₀.r.data.f).hom.hom.left := by
    let := d₀.r.isCompatible.splitComponent.1.isSplitSubtorus.mono
    let := d₀.r.isCompatible.levi.isClosedSubgroup.mono
    let := d₀.r.isCompatible.parabolic.isClosedSubgroup.mono
    have : Mono (a ≫ d₀.l ≫ d₀.p).hom.hom.left := by
      change Mono (a.hom.hom.left ≫ d₀.l.hom.hom.left ≫ d₀.p.hom.hom.left)
      infer_instance
    exact mono_of_mono_fac (congrArg (fun z => z.hom.hom.left) d₀.r.isCompatible.factor_comp)
  let : Mono d₁.r.data.i.hom.hom.left := d₁.r.isCompatible.maximalSplit.isSplitSubtorus.mono
  let : Mono (CommGroupScheme.groupHom d₁.r.data.f).hom.hom.left := by
    let := d₁.r.isCompatible.splitComponent.1.isSplitSubtorus.mono
    let := d₁.r.isCompatible.levi.isClosedSubgroup.mono
    let := d₁.r.isCompatible.parabolic.isClosedSubgroup.mono
    have : Mono (a ≫ d₁.l ≫ d₁.p).hom.hom.left := by
      change Mono (a.hom.hom.left ≫ d₁.l.hom.hom.left ≫ d₁.p.hom.hom.left)
      infer_instance
    exact mono_of_mono_fac (congrArg (fun z => z.hom.hom.left) d₁.r.isCompatible.factor_comp)
  let B₀ := weylInducedCharacterForm d₀.r.isCompatible.splitComponent.1.isSplitSubtorus.1
    d₀.r.isCompatible.maximalSplit.isSplitSubtorus.1 d₀.r.data.f d₀.r.data.i
  let B₁ := weylInducedCharacterForm d₁.r.isCompatible.splitComponent.1.isSplitSubtorus.1
    d₁.r.isCompatible.maximalSplit.isSplitSubtorus.1 d₁.r.data.f d₁.r.data.i
  let D₁ := parabolicUnramifiedIntertwiningRegion d₀.r B₀ d₀.n o₁.q o₁.v R₁
  let D₂ := parabolicUnramifiedIntertwiningRegion d₁.r B₁ d₁.n o₂.q o₂.v R₂
  let D₃ := parabolicUnramifiedIntertwiningRegion d₀.r B₀ d₀.n o₂.q o₂.v R₃
  have hA : IsSplitTorus T.toGrp := ha.1.1.1
  have hZ : (Dynamic.centralizer ψ₀).IsRepresentedBy (Dynamic.Affine.centralizerHom χ) := by
    rw [h₀]
    exact Dynamic.Affine.isRepresentedBy_centralizerHom χ
  obtain ⟨ψ₀T, hψ₀T⟩ := ha.exists_cocharacter_factor_of_dynamicCentralizer ψ₀ hZ
  have hψ₂T : CommGroupScheme.groupHom (-ψ₀T) ≫ a ≫ Dynamic.Affine.centralizerHom χ =
      Dynamic.inverseCocharacter ψ₀ := by
    rw [← MaximalSplitSubgroup.groupHom_neg_comp (a ≫ Dynamic.Affine.centralizerHom χ) ψ₀T,
      hψ₀T]
    rfl
  have hroot : ∀ {ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}
      (d : ParabolicData χ ψ T a) (α : characterLattice T),
      α ∈ relativeRoots (a ≫ d.l ≫ d.p) → α ∈ relativeRoots (a ≫ d₀.l ≫ d₀.p) := by
    intro ψ d α hα
    rw [d₀.levi_comp, ← d.levi_comp]
    exact hα
  let roots : Set (characterLattice T) :=
    {α | α ∈ relativeRoots (a ≫ d₀.l ≫ d₀.p) ∧ 0 < latticePairing T α ψ₀T}
  obtain ⟨x, hx⟩ := rootThresholdRegion_nonempty_of_positivePairing hA B₀
    (weylInducedCharacterForm_nondegenerate _ _ _ _) roots ψ₀T (fun α hα => hα.2)
    (max R₁ (max R₂ R₃))
  have hneg₂ : ∀ α ∈ relativeRoots (a ≫ d₂.l ≫ d₂.p),
      latticePairing T α d₂.r.splitComponentCocharacter < 0 → α ∈ roots := by
    intro α hα h
    refine ⟨hroot d₂ α hα, ?_⟩
    have h' := (neg_iff_of_parabolicData χ _ hG ha d₂ (-ψ₀T) hψ₂T α hα).mp h
    simp only [map_neg, Left.neg_neg_iff] at h'
    exact h'
  obtain ⟨psi, hpsi⟩ := exists_positiveImageCharacter_extension_of_injective hA a
    (rationalValuationImageMap_injective a (parameterScheme_isConnectedReductive χ hG) ha) x
  let w := rationalCanonicalImageUnramifiedContinuousEquiv (parameterScheme χ)
    (rationalImagePositiveCharacter (parameterScheme χ) psi)
  have hre : SplitTorus.normalizedRealPart hA (w.val.toMonoidHom.comp (rationalPoints.map a)) =
      x := by
    change SplitTorus.normalizedRealPart hA
      ((rationalImageCharacterPullback (parameterScheme χ)
        (rationalImagePositiveCharacter (parameterScheme χ) psi)).comp (rationalPoints.map a)) = x
    rw [hpsi, SplitTorus.normalizedRealPart_positiveCharacter]
  have hw₁ : w ∈ D₁ := by
    rw [mem_parabolicUnramifiedIntertwiningRegion d₀.r d₁.r (d₀.levi_comp.trans d₁.levi_comp.symm)
      d₀.radical o₁.represented o₁.radical]
    intro α hα h1 _
    rw [hre]
    exact lt_of_le_of_lt (le_max_left _ _)
      (hx α ⟨hα, (pos_iff_of_parabolicData χ ψ₀ hG ha d₀ ψ₀T hψ₀T α hα).mp h1⟩)
  have hw₂ : w ∈ D₂ := by
    rw [mem_parabolicUnramifiedIntertwiningRegion d₁.r d₂.r (d₁.levi_comp.trans d₂.levi_comp.symm)
      d₁.radical o₂.represented o₂.radical]
    intro α hα _ h2
    rw [hre]
    have hα₂ : α ∈ relativeRoots (a ≫ d₂.l ≫ d₂.p) := by
      rw [d₂.levi_comp, ← d₁.levi_comp]
      exact hα
    exact lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) (hx α (hneg₂ α hα₂ h2))
  have hw₃ : w ∈ D₃ := by
    rw [mem_parabolicUnramifiedIntertwiningRegion d₀.r d₂.r (d₀.levi_comp.trans d₂.levi_comp.symm)
      d₀.radical o₂.represented o₂.radical]
    intro α hα _ h2
    rw [hre]
    have hα₂ : α ∈ relativeRoots (a ≫ d₂.l ≫ d₂.p) := by
      rw [d₂.levi_comp, ← d₀.levi_comp]
      exact hα
    exact lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) (hx α (hneg₂ α hα₂ h2))
  refine ⟨D₁ ∩ D₂ ∩ D₃, ?_, ⟨w, ⟨hw₁, hw₂⟩, hw₃⟩, fun z hz => hR₁ z hz.1.1,
    fun z hz => hR₂ z hz.1.2, fun z hz => hR₃ z hz.2⟩
  exact ((isOpen_parabolicUnramifiedIntertwiningRegion d₀.r B₀ d₀.n o₁.q o₁.v R₁).inter
    (isOpen_parabolicUnramifiedIntertwiningRegion d₁.r B₁ d₁.n o₂.q o₂.v R₂)).inter
    (isOpen_parabolicUnramifiedIntertwiningRegion d₀.r B₀ d₀.n o₂.q o₂.v R₃)

end Langlands.Plancherel.ActualCommonLeviV3

