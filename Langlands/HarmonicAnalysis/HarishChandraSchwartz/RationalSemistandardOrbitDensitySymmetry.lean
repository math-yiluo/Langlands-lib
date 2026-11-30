import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardGlobalForm
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardDynamicNormalization
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalLowerPacketDensityExistenceProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionSpecialCompact
import Langlands.Representation.Plancherel.DynamicCommonLeviIrreducibility
import Langlands.Representation.Plancherel.PlancherelWeightSymmetry
import Langlands.Representation.Plancherel.DiscreteSeriesOrbitSymmetry
import Langlands.Representation.Plancherel.SemidirectSourceHaarNormalization
import Langlands.Representation.Aubert.General.ContragredientTransport
import Langlands.Representation.Unitary.CentralSubgroupForm
import Langlands.BruhatTits.SpecialCompact.SemistandardParabolicSplitting
import Langlands.GroupScheme.Dynamic.SignedParabolicComparison
import Langlands.GroupScheme.Rational.RelativeTitsNondegeneracy

/-! # The density of a semistandard orbit under the contragredient and ambient twists -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Plancherel Langlands.Aubert.General

namespace Langlands.Plancherel

/-! ### Twists of pullbacks -/

section PullbackTwist

variable {H : Type u} [Group H] [TopologicalSpace H] {M : Type u} [Group M] [TopologicalSpace M]

/-- If `B ⊗ ψ ≅ C` and `τ = ψ ∘ e`, then `(B ∘ e) ⊗ τ ≅ C ∘ e`. -/
def twistEquivPullback (e : H ≃ₜ* M) {B C : SmoothRep.{0, u, uV} ℂ M}
    {ψ : M →* ℂˣ} (hψ : IsOpen (ψ.ker : Set M)) {τ : H →* ℂˣ} (hτ : IsOpen (τ.ker : Set H))
    (hτψ : ∀ h, τ h = ψ (e h)) (a : (B.twist ψ hψ).representation.Equiv C.representation) :
    ((SmoothRep.pullback e B).twist τ hτ).representation.Equiv
      (SmoothRep.pullback e C).representation :=
  Representation.Equiv.mk a.toLinearEquiv (fun h => by
    have ha := a.isIntertwining' (e h)
    change a.toLinearMap.comp ((ψ (e h) : ℂ) • B.representation (e h)) =
      (C.representation (e h)).comp a.toLinearMap at ha
    change a.toLinearMap.comp ((τ h : ℂ) • B.representation (e h)) =
      (C.representation (e h)).comp a.toLinearMap
    rw [hτψ]
    exact ha)

end PullbackTwist

end Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz.RationalSemistandard

open DynamicOppositeCanonicalScalar RationalDynamicSource RationalPlancherelDensity
open SourceDensity ActualConjugateLeviCoherence

attribute [local instance]
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsAffine
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsTopologicalGroup
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarLocallyCompactSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicOppositeCanonicalScalar.centralizerClosedImmersion
  DynamicOppositeCanonicalScalar.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup2
  rationalWeightsIsAffine rationalWeightsTopology rationalWeightsTopologicalGroup
  rationalWeightsT2Field rationalWeightsLocallyCompact rationalWeightsMeasurableSpace
  rationalWeightsBorelSpace rationalInducedSecondCountable rationalInducedT2
  rationalInducedNonarchimedean
  LeviNormalization.normal LeviNormalization.quotientMeasurable
  LeviNormalization.quotientBorel LeviNormalization.quotientHaar LeviNormalization.quotientInversion

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G}

local instance orbitDensityDynamicLeviLocallyCompact
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    LocallyCompactSpace (DynamicOppositeStandardIntertwining.levi χ) :=
  (DynamicOppositeStandardIntertwining.levi_isClosed χ).locallyCompactSpace

local instance orbitDensityDynamicLeviSecondCountable
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    SecondCountableTopology (DynamicOppositeStandardIntertwining.levi χ) :=
  TopologicalSpace.Subtype.secondCountableTopology
    (DynamicOppositeStandardIntertwining.levi χ : Set (RationalPoint F G.X))

/-! ### Compact splitting at a special vertex -/

section CompactSplit

open BruhatTits.SpecialCompact

variable (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) {ν : cocharacterLattice S}
  (hν : IsGenericCocharacter i ν) {K : OpenSubgroup (rationalPoints G)}
  (hK : WeakExpansion.IsSpecialVertexCompact ν hi K) (ξ : cocharacterLattice S)

omit [LocallyOfFiniteType G.X.hom] in
include hG hν hK in
/-- A special-vertex compact is stable under the Levi projection of the dynamic parabolic of
every cocharacter of the maximal split torus. -/
theorem specialVertexCompact_parabolic_split
    (p : DynamicOppositeStandardIntertwining.parabolic (CommGroupScheme.groupHom ξ ≫ i))
    (hp : (p : rationalPoints G) ∈ K) :
    ((DynamicOppositeStandardIntertwining.decomposition
      (CommGroupScheme.groupHom ξ ≫ i)).projection p : rationalPoints G) ∈ K := by
  have : Mono i.hom.hom.left := hi.isSplitSubtorus.mono
  obtain ⟨C, D, _, _, x, _, hc, he⟩ := hK
  have hh : SpecialCompactProperties F i ν (K : Subgroup (rationalPoints G)) := he ▸ hc
  exact (semidirect_compact_split_iff (DynamicOppositeStandardIntertwining.decomposition
    (CommGroupScheme.groupHom ξ ≫ i)) K.toSubgroup).mp
    (fun m u => mul_mem_iff_of_weylRepresentatives hG hi hν hh.2.2.1 hh.2.2.2 ξ m.2 u.2) p hp

omit [LocallyOfFiniteType G.X.hom] in
include hG hν hK in
/-- A special-vertex compact is stable under the Levi projection of the opposite dynamic
parabolic of every cocharacter of the maximal split torus. -/
theorem specialVertexCompact_oppositeParabolic_split
    (p : DynamicOppositeStandardIntertwining.oppositeParabolic (CommGroupScheme.groupHom ξ ≫ i))
    (hp : (p : rationalPoints G) ∈ K) :
    ((DynamicOppositeStandardIntertwining.oppositeDecomposition
      (CommGroupScheme.groupHom ξ ≫ i)).projection p : rationalPoints G) ∈ K := by
  have : Mono i.hom.hom.left := hi.isSplitSubtorus.mono
  obtain ⟨C, D, _, _, x, _, hc, he⟩ := hK
  have hh : SpecialCompactProperties F i ν (K : Subgroup (rationalPoints G)) := he ▸ hc
  refine (semidirect_compact_split_iff (DynamicOppositeStandardIntertwining.oppositeDecomposition
    (CommGroupScheme.groupHom ξ ≫ i)) K.toSubgroup).mp (fun m u => ?_) p hp
  have hm : (m : rationalPoints G) ∈
      (Dynamic.centralizer (CommGroupScheme.groupHom (-ξ) ≫ i)).carrier
        (Over.mk (𝟙 (Spec (CommRingCat.of F)))) := by
    rw [Dynamic.centralizer_groupHom_neg]
    exact m.2
  have hu : (u : rationalPoints G) ∈
      (Dynamic.unipotent (CommGroupScheme.groupHom (-ξ) ≫ i)).carrier
        (Over.mk (𝟙 (Spec (CommRingCat.of F)))) := by
    rw [groupHom_neg_comp_eq_oppositeCocharacter]
    exact u.2
  exact mul_mem_iff_of_weylRepresentatives hG hi hν hh.2.2.1 hh.2.2.2 (-ξ) hm hu

end CompactSplit

namespace SourceForm

variable {t : SemistandardSpectralIndex i} (hG : IsConnectedReductive G)
  (model : LeviModel t) (r : CocharacterPresentation hG t)
  {A : CommGroupScheme (Spec (CommRingCat.of F))} (a : A.toGrp ⟶ model.scheme)
  (ha : IsSplitComponent a)
  [(model.splitCenter a).Normal] [MeasurableSpace (levi t ⧸ model.splitCenter a)]
  [BorelSpace (levi t ⧸ model.splitCenter a)]
  (mu : Measure (levi t ⧸ model.splitCenter a)) [mu.IsHaarMeasure]
  (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi t))
  (hsq : IsSquareIntegrableModCentralSubgroup (model.splitCenter a)
    (model.splitCenter_le_center a ha) π.obj.representation mu)
  (q : OrbitPacketData r π)

local instance orbitDensityModelAffineHom : IsAffineHom model.scheme.X.hom :=
  model.reductive.isAffineHom
local instance orbitDensityModelAffine : IsAffine model.scheme.X.left :=
  isAffine_of_isAffineHom model.scheme.X.hom
local instance orbitDensityModelSmooth : Smooth model.scheme.X.hom := model.reductive.smooth
local instance orbitDensityModelFiniteType : LocallyOfFiniteType model.scheme.X.hom :=
  inferInstance
local instance orbitDensityModelTopology : TopologicalSpace (rationalPoints model.scheme) :=
  rationalPointTopology F model.scheme.X

set_option hygiene false in
local notation "χ" => CommGroupScheme.groupHom r.cocharacter ≫ i
set_option hygiene false in
local notation "MS" => DynamicOppositeStandardIntertwining.parameterScheme
  (CommGroupScheme.groupHom r.cocharacter ≫ i)
set_option hygiene false in
local notation "UMI" => unitaryUnramifiedCharacters model.normCharacters
set_option hygiene false in
local notation "CM" => model.splitCenter a
set_option hygiene false in
local notation "hCM" => model.splitCenter_le_center a ha
set_option hygiene false in
local notation "e" => r.literalLeviHomeomorph

/-! ### Ambient twists -/

/-- The restriction of an ambient unitary unramified character to the literal Levi. -/
def ambientCharacterRestrict (χ0 : rationalUnitaryUnramifiedCharacters G) : UMI :=
  unitaryUnramifiedCharactersHomeomorph model.pointHomeomorph
    (fun ψ => (rationalNormCharacters model.scheme ψ).toMul)
    (rationalUnitaryUnramifiedCharacterRestrict model.inclusion χ0)

omit [LocallyOfFiniteType G.X.hom] in
/-- The restricted character is the ambient character on the points of the Levi. -/
theorem ambientCharacterRestrict_apply (χ0 : rationalUnitaryUnramifiedCharacters G)
    (x : levi t) :
    (ambientCharacterRestrict model χ0).val x = χ0.val (x : rationalPoints G) := by
  change χ0.val (rationalContinuousPointsMap model.inclusion (model.pointHomeomorph.symm x)) = _
  congr 1
  change (model.pointHomeomorph (model.pointHomeomorph.symm x) : rationalPoints G) = _
  rw [ContinuousMulEquiv.apply_symm_apply]

omit [BorelSpace (levi t ⧸ model.splitCenter a)] in
/-- **Ambient twist.** Translation of the orbit by the restriction of an ambient unitary
unramified character fixes the density. -/
theorem orbitDensity_ambient (χ0 : rationalUnitaryUnramifiedCharacters G) (z : UMI) :
    orbitDensity hG model r π CM hCM mu hsq q
        (discreteSeriesOrbitMap CM hCM mu model.normCharacters (discreteSeriesClass CM hCM mu π hsq)
          (z * ambientCharacterRestrict model χ0)) =
      orbitDensity hG model r π CM hCM mu hsq q
        (discreteSeriesOrbitMap CM hCM mu model.normCharacters (discreteSeriesClass CM hCM mu π hsq)
          z) := by
  rw [orbitDensity, orbitPlancherelWeight_orbitMap, orbitPlancherelWeight_orbitMap, map_mul,
    mul_comm]
  have hτ : unitaryToUnramified MS (characterRestrict model r (ambientCharacterRestrict model χ0)) =
      DynamicOppositeAmbientTwist.restrictedAmbientParameter χ (unitaryToUnramified G χ0) := by
    apply (DynamicOppositeStandardIntertwining.parameterTransport χ).injective
    apply Subtype.ext
    apply ContinuousMonoidHom.ext
    intro m
    rw [DynamicOppositeAmbientTwist.restrictedAmbientParameter_eval]
    change (characterRestrict model r (ambientCharacterRestrict model χ0)).val
      ((DynamicOppositeStandardIntertwining.parameterHomeomorph χ).symm m) = _
    rw [SourceDensity.characterRestrict_apply, ContinuousMulEquiv.apply_symm_apply,
      ambientCharacterRestrict_apply]
    rfl
  exact plancherelWeight_ambient i r.cocharacter q.reflection q.centralCharacters hG q.compact
    q.isCompact q.factorization q.oppositeFactorization (unitaryToUnramified G χ0) _ hτ
    q.forward q.reverse q.forwardOpen q.forwardNonempty q.forwardContained q.reverseOpen
    q.reverseNonempty q.reverseContained q.irreducibleNonempty q.irreducible q.inverseRegular _

/-! ### The contragredient -/

variable [mu.IsInvInvariant]

/-- **Contragredient.** Let `π'` be a discrete series in the orbit of the smooth contragredient
of `π`, with `π' ⊗ s ≅ π^∨`. If the two packet data use one compact, stable under the Levi
projections of the dynamic parabolic and of its opposite, the density at `π' ⊗ z⁻¹ s` equals
the density at `π ⊗ z`. -/
theorem orbitDensity_contragredient (hcof : CompactOpenCofinal (levi t))
    (hKsplit : ∀ p : DynamicOppositeStandardIntertwining.parabolic χ,
      (p : rationalPoints G) ∈ q.compact →
        ((DynamicOppositeStandardIntertwining.decomposition χ).projection p : rationalPoints G) ∈
          q.compact)
    (hOppKsplit : ∀ p : DynamicOppositeStandardIntertwining.oppositeParabolic χ,
      (p : rationalPoints G) ∈ q.compact →
        ((DynamicOppositeStandardIntertwining.oppositeDecomposition χ).projection p :
          rationalPoints G) ∈ q.compact)
    (π' : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi t))
    (hsq' : IsSquareIntegrableModCentralSubgroup CM hCM π'.obj.representation mu)
    (q' : OrbitPacketData r π') (hcomp : q'.compact = q.compact) (s : UMI)
    (hs : s • discreteSeriesClass CM hCM mu π' hsq' =
      DiscreteSeriesClass.contragredient CM hCM mu hcof (discreteSeriesClass CM hCM mu π hsq))
    (z : UMI) :
    orbitDensity hG model r π' CM hCM mu hsq' q'
        (discreteSeriesOrbitMap CM hCM mu model.normCharacters
          (discreteSeriesClass CM hCM mu π' hsq') (z⁻¹ * s)) =
      orbitDensity hG model r π CM hCM mu hsq q
        (discreteSeriesOrbitMap CM hCM mu model.normCharacters (discreteSeriesClass CM hCM mu π hsq)
          z) := by
  -- `π' ⊗ s ≅ π^∨` on the literal Levi
  have hclass : (Quotient.mk _ (IrreducibleAdmissibleRep.twist s.val.toMonoidHom
      (unramifiedCharacter_isOpen_ker model.normCharacters ⟨s.val, s.property.1⟩) π') :
      SmoothDualClass.{0, u, uV} (k := ℂ) (G := levi t)) =
      Quotient.mk _ (IrreducibleAdmissibleRep.contragredient hcof π) :=
    congrArg Subtype.val hs
  obtain ⟨e0⟩ := Quotient.exact hclass
  let a0 := SmoothRep.equivOfIso
    ((irreducibleAdmissibleProperty (k := ℂ) (G := levi t)).ι.mapIso e0)
  -- transport to the dynamic Levi
  let τ := DynamicOppositeStandardIntertwining.parameterTransport χ
    (unitaryToUnramified MS (characterRestrict model r s))
  have hτ : ∀ h, τ.val.toMonoidHom h = s.val.toMonoidHom (e h) := by
    intro h
    change (characterRestrict model r s).val
      ((DynamicOppositeStandardIntertwining.parameterHomeomorph χ).symm h) = _
    rw [SourceDensity.characterRestrict_apply, ContinuousMulEquiv.apply_symm_apply]
    rfl
  let a1 := twistEquivPullback e (B := π'.obj) (C := π.obj.contragredient)
    (unramifiedCharacter_isOpen_ker model.normCharacters ⟨s.val, s.property.1⟩)
    (unramifiedCharacter_isOpen_ker (DynamicOppositeStandardIntertwining.leviNormCharacters χ) τ)
    hτ a0
  let eqv := a1.trans (SmoothRep.equivOfIso (contragredientPullbackIso e π.obj).symm)
  -- unitarity, square integrability and continuation data on the dynamic Levi
  let L := r.leviNormalization model a ha mu π hsq
  have hsqA := L.squareIntegrable
  have hA : (SmoothRep.pullback e π.obj).IsAdmissible := hsqA.1
  have hcofχ : CompactOpenCofinal (DynamicOppositeStandardIntertwining.levi χ) :=
    compactOpenCofinal_of_nonarchimedean _
  let : MeasurableSpace (DynamicOppositeStandardIntertwining.levi χ ⧸
      Subgroup.center (DynamicOppositeStandardIntertwining.levi χ)) := borel _
  have : BorelSpace (DynamicOppositeStandardIntertwining.levi χ ⧸
      Subgroup.center (DynamicOppositeStandardIntertwining.levi χ)) := ⟨rfl⟩
  let b : InvariantPositiveForm (SmoothRep.pullback e π.obj).representation :=
    squareIntegrableCentralSubgroupForm L.center L.central hcofχ
      (DynamicOppositeHermitianAdjunctionProof.levi_modularCharacter_eq_one χ hG) L.irreducible
      L.quotientMeasure hsqA
  have hsqc := HarishChandraSchwartz.IsSquareIntegrableModCentralSubgroup.smoothContragredient
    L.center L.central L.quotientMeasure hcofχ hsqA
  have hirrc : (SmoothRep.pullback e π.obj).contragredient.IsIrreducible :=
    (SmoothRep.isIrreducible_contragredient_iff hcofχ _ hA).mpr L.irreducible
  obtain ⟨⟨⟨pc⟩, DFc, hDFc, hneFc, hsubFc⟩, ⟨⟨qc⟩, DRc, hDRc, hneRc, hsubRc⟩⟩ :=
    actualOppositeFullDomainContinuation_of_isHaarMeasure χ hG q.compact q.isCompact
      q.factorization q.oppositeFactorization _ hirrc L.center L.central L.quotientMeasure hsqc
  obtain ⟨Dc, hDc, hnec, hic⟩ := DynamicCommonLeviIrreducibility.hasOpenIrreducibilityLocus
    χ χ rfl _ hG hirrc L.center L.central L.quotientMeasure hsqc
  -- one compact on both sides
  obtain ⟨hRefl', hCST', K', hK', hPK', hOppK', p', q'', DF', hDF', hneF', hsubF', DR', hDR',
    hneR', hsubR', D', hD', hne', hi', hreg'⟩ := q'
  change K' = q.compact at hcomp
  subst hcomp
  rw [orbitDensity, orbitDensity, orbitPlancherelWeight_orbitMap, orbitPlancherelWeight_orbitMap,
    map_mul, mul_comm]
  have key := plancherelWeight_contragredient_twist i r.cocharacter q.reflection
    q.centralCharacters hG q.compact q.isCompact q.factorization q.oppositeFactorization
    hKsplit hOppKsplit hA b q.forward q.reverse q.forwardOpen q.forwardNonempty
    q.forwardContained q.reverseOpen q.reverseNonempty q.reverseContained q.irreducibleOpen
    q.irreducibleNonempty q.irreducible q.inverseRegular pc qc hDFc hneFc hsubFc hDRc hneRc
    hsubRc hDc hnec hic (characterRestrict model r s) eqv p' q'' hneF' hsubF' hneR' hsubR'
    hD' hne' hi' hreg' (characterRestrict model r z⁻¹)
  rw [map_inv, inv_inv] at key
  exact key

end SourceForm

end Langlands.HarishChandraSchwartz.RationalSemistandard
