import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardFourierAnalyticAt
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardConstantTermEstimate
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalConstantTermEstimateProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalXiUpperBoundProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSpecialPacketCompact
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionSpecialCompact
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalLaurentHeight
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalLeviMeasure
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.ConstantTermFourierConvergence
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.StandardLeviCentralSubgroupCoefficientBound
import Langlands.BruhatTits.SpecialCompact.SemistandardParabolicSplitting
import Langlands.BruhatTits.SpecialCompact.StandardLeviBasisInheritance

/-! # Analytic inputs for semistandard Fourier evaluation -/

noncomputable section

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj NNReal Pointwise
open Langlands.Aubert.General Langlands.BruhatTits.SpecialCompact
open Langlands.GroupScheme Langlands.Haar Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz.RationalSemistandard

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} {i : S.toGrp ⟶ G}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

local instance analyticSubgroupSecondCountable (L : Subgroup (rationalPoints G)) :
    SecondCountableTopology L :=
  TopologicalSpace.Subtype.secondCountableTopology (L : Set (rationalPoints G))

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [LocallyOfFiniteType G.X.hom] in
private theorem hasParabolicFactorization_changeChamber
    (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    {ν ξ : cocharacterLattice S} (hν : IsGenericCocharacter i ν) (hξ : IsGenericCocharacter i ξ)
    {K : Subgroup (rationalPoints G)} (hW : HasWeylRepresentatives i K)
    (hfac : HasParabolicFactorization i ν K) : HasParabolicFactorization i ξ K := by
  intro J hJ
  obtain ⟨⟨ζ, hζ⟩, hcompare⟩ := standardCocharacter F G hG S i hi ξ hξ J hJ
  obtain ⟨_, hL, hU⟩ := hcompare ζ hζ
  let dec := isSemidirectDecomposition_standard hG hi hξ hJ
  ext x
  constructor
  · intro hx
    let y : standardParabolicPoints i ξ J := ⟨x, hx.2⟩
    let m := dec.projection y
    let u : standardUnipotentPoints i ξ J := ⟨(m : rationalPoints G)⁻¹ * x,
      dec.projection_inv_mul_mem y⟩
    have hmul : (m : rationalPoints G) * (u : rationalPoints G) = x := mul_inv_cancel_left _ _
    have hm : (m : rationalPoints G) ∈
        (Dynamic.centralizer (CommGroupScheme.groupHom ζ ≫ i)).carrier (Over.mk (𝟙 _)) :=
      hL ▸ m.property
    have hu : (u : rationalPoints G) ∈
        (Dynamic.unipotent (CommGroupScheme.groupHom ζ ≫ i)).carrier (Over.mk (𝟙 _)) :=
      hU ▸ u.property
    have hK := (mul_mem_iff_of_weylRepresentatives hG hi hν hW hfac ζ hm hu).mp
      (hmul ▸ hx.1)
    exact Set.mem_mul.mpr ⟨m, ⟨hK.1, m.property⟩, u, ⟨hK.2, u.property⟩, hmul⟩
  · rintro ⟨m, hm, u, hu, rfl⟩
    exact ⟨K.mul_mem hm.1 hu.1,
      (standardParabolicPoints i ξ J).mul_mem (dec.levi_le hm.2) (dec.unipotent_le hu.2)⟩

variable {ν : cocharacterLattice S} {K : OpenSubgroup (rationalPoints G)}
  (hK : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup)
  {N : ℕ} [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N))
  {p : SemistandardSpectralIndex i} (m : LeviModel p) (d : CompactData p)
  (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p))
  (C : Subgroup (levi p)) [C.Normal] (hC : C ≤ Subgroup.center (levi p))
  [MeasurableSpace (levi p ⧸ C)]
  (μC : Measure (levi p ⧸ C)) [μC.IsHaarMeasure]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Apply the standard-parabolic estimates at a chamber presenting this
triple. All evaluation measures use the original compact, with the ambient
spherical weight unchanged by the change of minimal parabolic. -/
theorem fourierAnalyticAt [BorelSpace (levi p ⧸ C)] :
    FourierAnalyticAtStatement hK hPK ρ m d π C hC μC := by
  classical
  intro hG hi hν hspecial hρ hd hsq
  obtain ⟨ξ, hξ, J, hJ, hp⟩ := exists_standard_presentation hG hi p
  let : Fintype (RationalPointFamily.SimpleRoot i ξ) :=
    (hi.isSplitSubtorus.1.finite_simpleRelativeRoots i ξ).fintype
  let I : Finset (RationalPointFamily.SimpleRoot i ξ) :=
    Finset.univ.filter (fun α => (α : characterLattice S) ∈ J)
  have hI : RationalPointFamily.rootSet i ξ I = J := by
    ext α
    constructor
    · rintro ⟨β, hβ, rfl⟩
      exact (Finset.mem_filter.mp hβ).2
    · intro hα
      exact ⟨⟨α, hJ hα⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα⟩, rfl⟩
  have hJI := RationalPointFamily.rootSet_subset i ξ I
  have hp' : p = SemistandardSpectralIndex.ofStandard hG hi ξ hξ _ hJI := by
    exact hp.trans (SemistandardSpectralIndex.ext
      (congrArg (standardParabolic i ξ) hI.symm)
      (congrArg (standardLevi i ξ) hI.symm)
      (congrArg (standardUnipotent i ξ) hI.symm))
  clear hp
  subst p
  let JI := RationalPointFamily.rootSet i ξ I
  let p := SemistandardSpectralIndex.ofStandard hG hi ξ hξ JI hJI
  change Subgroup (standardLeviPoints i ξ JI) at C
  have hKξ := IsIwasawaPair.rationalChangeMinimal hG hi hν hξ hPK
  have hfac := hasParabolicFactorization_changeChamber hG hi hν hξ
    hspecial.2.2.1 hspecial.2.2.2
  let hMK := standardLeviIwasawaFactorsAt_of_factorization hG hi hξ K.toSubgroup hKξ hfac JI hJI
  obtain ⟨K0, hK0, _, _, hbasis, hcover, hLeviCover⟩ := hasSpecialPacketCompact hi ξ hG hξ
  have hLcover := hLeviCover JI hJI
  have hLbasis := SimultaneousStandardBasisAt.leviScheme i ξ JI hG hi hξ hJI hbasis
  have hLcoverScheme := finiteCartanCovering_leviScheme i ξ JI hG hi hξ hJI hLcover
  let : LocallyCompactSpace (standardLeviPoints i ξ JI) :=
    (isClosed_levi_of_model m).locallyCompactSpace
  let : LocallyCompactSpace (levi (SemistandardSpectralIndex.ofStandard hG hi ξ hξ JI hJI)) :=
    (isClosed_levi_of_model m).locallyCompactSpace
  let : LocallyCompactSpace (standardUnipotentPoints i ξ JI) :=
    (isClosed_radical p).locallyCompactSpace
  let μG := RationalDynamicSource.ambientHaar K hK
  let μL : Measure (standardLeviPoints i ξ JI) :=
    subgroupCompactOpenHaar K hK (levi p) (isClosed_levi_of_model m)
  let μU : Measure (standardUnipotentPoints i ξ JI) :=
    subgroupCompactOpenHaar K hK (radical p) (isClosed_radical p)
  let : μG.IsHaarMeasure := inferInstanceAs (RationalDynamicSource.ambientHaar K hK).IsHaarMeasure
  let : μL.IsHaarMeasure := subgroupCompactOpenHaar_isHaarMeasure _ _ _ _
  let : μU.IsHaarMeasure := subgroupCompactOpenHaar_isHaarMeasure _ _ _ _
  let ΞL := rationalLeviXi hK hMK
  let σL := fun x : levi p => rationalHeight (F := F) ρ (x : rationalPoints G)
  have hE := rationalConstantTermEstimate.constantTermEstimate hG hi hξ hJI K0.isOpen hK0
    hbasis hcover hLcover K.isOpen hK hKξ hMK hρ μU
  rw [funext (rationalXi_changeMinimal hG hi hν hξ K.isOpen hK hPK hKξ)] at hE
  have hweights : L2Weights μL ΞL σL := rationalLeviL2Weights_of_upperBound
    hG hi hξ hJI K.isOpen hK ρ hρ hMK (isOpen_leviSchemeCompact K0.isOpen)
    (isCompact_leviSchemeCompact hK0) hLbasis hLcoverScheme μL rationalXiUpperBound
  have htempered (A : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p))
      (hA : IsSquareIntegrableModCentralSubgroup C hC A.obj.representation μC) :
      HasTemperedCoefficients ΞL σL A.obj.representation := by
    have hbound := hasXiBoundedCoefficients_standardLeviCentralSubgroupSquareIntegrable
      hG hi hξ I A C hC μC hA hK hMK (isCompact_leviSchemeCompact hK0) hLbasis hLcoverScheme
    intro v ell
    obtain ⟨c, _, hc⟩ := hbound v ell
    exact ⟨c, 0, fun x => by simpa only [Real.rpow_zero, mul_one] using hc x⟩
  have horbit (A : UnitaryOrbitRepresentative m.normCharacters π) :
      HasTemperedCoefficients ΞL σL A.val.obj.representation :=
    htempered A.val (unitaryOrbitRepresentative_isDiscreteSeries _ _ _ _ _ hsq A)
  let presentation := CocharacterPresentation.ofCoverage hG semistandardSpectralDynamicCoverage hi p
  have hUnim := radical_isUnimodular hG presentation
  let : μG.IsMulRightInvariant := Haar.isMulRightInvariant_of_modularCharacter_eq_one
    (ambient_modularCharacter hG) μG
  let : μL.IsMulRightInvariant := Haar.isMulRightInvariant_of_modularCharacter_eq_one
    (levi_modularCharacter m) μL
  let : μU.IsMulRightInvariant := Haar.isMulRightInvariant_of_modularCharacter_eq_one (fun u => by
    rw [modularCharacter_eq_innerConjugation]
    exact congrArg (fun a : ℝ≥0ˣ => (a : ℝ≥0)) (hUnim u)) μU
  let : SigmaFinite μG := inferInstanceAs (SigmaFinite (RationalDynamicSource.ambientHaar K hK))
  let : SFinite μU := inferInstance
  let : SFinite μL := inferInstance
  have hmassG : μG (d.compact : Set (rationalPoints G)) = 1 := by
    rw [hd]
    exact RationalDynamicSource.ambientHaar_self K hK
  have hmassL : μL {x : levi p | (x : rationalPoints G) ∈ d.compact} = 1 := by
    rw [hd]
    exact subgroupCompactOpenHaar_mass _ _ _ _
  have hmassU : μU {x : radical p | (x : rationalPoints G) ∈ d.compact} = 1 := by
    rw [hd]
    exact subgroupCompactOpenHaar_mass _ _ _ _
  have hsplit (x : levi p) (u : radical p) :
      (x : rationalPoints G) * (u : rationalPoints G) ∈ d.compact ↔
        (x : rationalPoints G) ∈ d.compact ∧ (u : rationalPoints G) ∈ d.compact := by
    rw [hd]
    have hx : (x : rationalPoints G) ∈ (Dynamic.centralizer presentation.hom).carrier
        (Over.mk (𝟙 (Spec (CommRingCat.of F)))) := presentation.levi_eq ▸ x.property
    have hu : (u : rationalPoints G) ∈ (Dynamic.unipotent presentation.hom).carrier
        (Over.mk (𝟙 (Spec (CommRingCat.of F)))) := presentation.radical_eq ▸ u.property
    exact mul_mem_iff_of_weylRepresentatives hG hi hν hspecial.2.2.1 hspecial.2.2.2
      presentation.cocharacter hx hu
  refine ⟨ΞL, {
    ambient_inv := Langlands.isInvInvariant_of_isMulRightInvariant μG
    ambient_sigmaFinite := inferInstance
    ambient_compact_volume := hmassG
    radical_unimodular := hUnim
    levi_left := inferInstance
    levi_right := inferInstance
    levi_inv := Langlands.isInvInvariant_of_isMulRightInvariant μL
    levi_sfinite := inferInstance
    levi_weights := hweights
    levi_tempered := htempered π hsq
    orbit_tempered := horbit
    levi_xi_inv := rationalLeviXi_inv hG hi hξ hJI K.isOpen hK hMK
    levi_height_inv := fun x => rationalHeight_inv ρ (x : rationalPoints G)
    radical_left := inferInstance
    radical_right := inferInstance
    radical_sfinite := inferInstance
    constant_term := constantTermData_restrictCharacter _ (isClosed_levi_of_model m) μU
    conjugation_modulus := isConjModulus_restrictCharacter _ μU
    constant_term_estimate := hE
    levi_translations := rationalLeviTranslationWeights hG hi hξ hJI K.isOpen hK hMK ρ
    compact_factorization := hsplit
    levi_compact_volume := hmassL
    radical_compact_volume := hmassU
    laurent_height := ?_
    double_integrability := ?_
  }⟩
  · obtain ⟨Cn, _, hCn⟩ := m.exists_laurentExponent_height_bound ρ hρ
    exact ⟨Cn, hCn⟩
  · intro f A ψ
    exact rationalSemistandardFourierDoubleIntegrability hG hi hK hPK ρ p d A.val.obj
      hmassG hmassL hmassU hsplit hE hweights (horbit A) f ψ

end Langlands.HarishChandraSchwartz.RationalSemistandard
