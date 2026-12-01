import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionRegularOrdinaryLength
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionLowerInducedRegularProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionFullPiece
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.StandardWeakJacquetComparison
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.CentralSubgroupSquareIntegrabilityTransfer
import Langlands.Representation.Exponents.TemperedGeometricLengthBound
import Langlands.Representation.Exponents.TemperedInductionUnitaryReciprocityReduction
import Langlands.Representation.Classification.InverseTransposeAnalyticProof
import Langlands.Representation.Classification.FiniteLengthProof
import Langlands.GroupScheme.Rational.TitsStandardParabolic

/-! # The length of the unitary weight part of the ordinary Jacquet module at a regular point -/

noncomputable section

set_option maxRecDepth 8000

universe u uV w

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel Langlands.BruhatTits.SpecialCompact

namespace Langlands.HarishChandraSchwartz.WeakExpansion

open DynamicOppositeStandardIntertwining RationalPointFamily RepresentedParabolic Langlands.Jacquet

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {i : T.toGrp ⟶ G} {ν : cocharacterLattice T}

attribute [local instance] targetsAmbientAffine targetsLeviAffineHom targetsLeviAffine
  targetsLeviFiniteType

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

variable (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (I I' : Finset (SimpleRoot i ν))

set_option hygiene false in
local notation "𝐌" => {x : rationalPoints G //
  @Membership.mem (rationalPoints G) (Subgroup (rationalPoints G)) _
    (standardLeviPoints i ν (rootSet i ν I)) x}
set_option hygiene false in
local notation "νM" => leviRationalNormCharacters i ν I
set_option hygiene false in
local notation "pₛ" => Standard.parabolicHom i ν (rootSet i ν I)
set_option hygiene false in
local notation "lₛ" => Standard.leviToParabolic i ν (rootSet i ν I)
set_option hygiene false in
local notation "rₛ" => Standard.unipotentToParabolic i ν (rootSet i ν I)
set_option hygiene false in
local notation "pₛ'" => Standard.parabolicHom i ν (rootSet i ν I')
set_option hygiene false in
local notation "lₛ'" => Standard.leviToParabolic i ν (rootSet i ν I')
set_option hygiene false in
local notation "rₛ'" => Standard.unipotentToParabolic i ν (rootSet i ν I')
set_option hygiene false in
local notation "geom" =>
  standard_representatives_geometric_of_standardCocharacter i ν standardCocharacter hG hi hν I
set_option hygiene false in
local notation "geom'" =>
  standard_representatives_geometric_of_standardCocharacter i ν standardCocharacter hG hi hν I'
set_option hygiene false in
local notation "eM" => leviRationalPointHomeomorph i ν I
set_option hygiene false in
local notation "decomp" => isSemidirectDecomposition_standard hG hi hν (rootSet_subset i ν I)
set_option hygiene false in
local notation "closedU" => isClosed_standardUnipotentPoints i ν (rootSet i ν I)

section Comparison

variable {A : CommGroupScheme (Spec (CommRingCat.of F))} {qA : A.toGrp ⟶ T.toGrp}
  (hA : IsCompatibleStandardSplitComponent i ν (rootSet i ν I') A qA)

set_option linter.overlappingInstances false in
set_option maxHeartbeats 1600000 in
/-- The module length of the unitary weight part of the ordinary normalized standard Jacquet
module of `ρ`, over the group algebra of `M_{I'}(F)`, is the length of the represented unitary
Jacquet module `(r^G_{P_{I'}} ρ)_0` of the Levi scheme. -/
theorem length_unitaryWeightPart_standardOrdinaryJacquetObject
    (ρ : SmoothRep.{0, u, w} ℂ (rationalPoints G)) :
    letI : WeaklyLocallyCompactSpace (standardLeviPoints i ν (rootSet i ν I')) :=
      standardLeviPoints_weaklyLocallyCompact I'
    Module.length (MonoidAlgebra ℂ (standardLeviPoints i ν (rootSet i ν I')))
        (unitaryWeightPart (standardComponentHom hA)
          (fun a => Subgroup.mem_center_iff.mpr fun m =>
            (standardComponentHom_commute hA a m).symm)
          (standardOrdinaryJacquetObject (i := i) (ν := ν) (J := rootSet i ν I')
            ρ).representation).toRepresentation.asModule =
      repLength (leviUnitaryJacquetModule pₛ' lₛ' rₛ' geom'.1 geom'.2.1 geom'.2.2.1 geom'.2.2.2
        (isSplitComponent_standardComponentSchemeHom hA) ρ).representation := by
  obtain ⟨E⟩ := standardWeakJacquetComparison.{u, w} hG hi hν I' hA ρ
  rw [← repLength_congr E]
  exact Langlands.FiniteLengthAssembly.length_comp_surjective _ _
    (leviRationalPointHomeomorph i ν I').surjective

end Comparison

set_option linter.overlappingInstances false in
set_option maxHeartbeats 1600000 in
/-- Normalized induction from the standard Levi points `M_I(F) ⊆ G(F)` agrees with the
represented normalized induction from the points of the Levi scheme `M_I`, after pulling the
inducing representation back along the identification of these two groups. -/
theorem nonempty_normalizedInduction_equiv_leviInduction
    (τ : SmoothRep.{0, u, w} ℂ 𝐌) :
    Nonempty (((normalizedInductionFunctor decomp closedU).obj τ).representation.Equiv
      ((leviInductionFunctor pₛ lₛ rₛ geom.1 geom.2.2.1 geom.2.1 geom.2.2.2).obj
        (SmoothRep.pullback eM τ)).representation) := by
  let hp := geom.1
  let hl := geom.2.1
  let hr := geom.2.2.1
  let hmul := geom.2.2.2
  have eP : pointImage pₛ = standardParabolicPoints i ν (rootSet i ν I) :=
    congrArg (fun S : SubgroupFunctor G => S.carrier (Over.mk (𝟙 _)))
      (Standard.isRepresentedBy_parabolicHom i ν (rootSet i ν I)).2
  have eMpts : pointImage (lₛ ≫ pₛ) = standardLeviPoints i ν (rootSet i ν I) := by
    rw [Standard.leviToParabolic_comp]
    exact congrArg (fun S : SubgroupFunctor G => S.carrier (Over.mk (𝟙 _)))
      (Standard.isRepresentedBy_leviHom i ν (rootSet i ν I)).2
  have eU : pointImage (rₛ ≫ pₛ) = standardUnipotentPoints i ν (rootSet i ν I) :=
    standard_unipotent_pointImage i ν I
  let c := subgroupCongrContinuous eMpts
  let e := leviPointsEquiv pₛ lₛ hp hl
  have he : ∀ m, c (e m) = eM m := by
    intro m
    apply Subtype.ext
    change rationalPoints.map (lₛ ≫ pₛ) m =
      rationalPoints.map (Standard.leviHom i ν (rootSet i ν I)) m
    rw [Standard.leviToParabolic_comp]
  have he' : ∀ m, eM (e.symm m) = c m := fun m => by
    rw [← he, e.apply_symm_apply]
  let hrep := isSemidirectDecomposition_pointImage pₛ lₛ rₛ hp.isClosedSubgroup hr hmul
  let hUrep := isClosed_pointImage_comp pₛ rₛ hp.isClosedSubgroup hr.1.isClosedSubgroup
  let eSrc : (SmoothRep.pullback e.symm (SmoothRep.pullback eM τ)).representation.Equiv
      (SmoothRep.pullback (subgroupCongrContinuous eMpts.symm).symm τ).representation := by
    refine Representation.Equiv.mk (LinearEquiv.refl ℂ τ) ?_
    intro m
    ext y
    change τ.representation (eM (e.symm m)) y = τ.representation (c m) y
    rw [he']
  exact ⟨(normalizedInductionSubgroupCongrEquiv decomp closedU hrep hUrep eP.symm eMpts.symm
    eU.symm τ).trans (normalizedInductionEquivOfEquiv hrep hUrep eSrc).symm⟩

section SquareIntegrable

variable {Tc : CommGroupScheme (Spec (CommRingCat.of F))}
  (sc : Tc.toGrp ⟶ Standard.leviScheme i ν (rootSet i ν I)) (hs : IsSplitComponent sc)

set_option hygiene false in
local notation "CM" => rationalLeviSplitCenter I sc
set_option hygiene false in
local notation "hCM" => rationalLeviSplitCenter_le_center I sc hs

variable [(CM).Normal]
  (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := 𝐌))
  [MeasurableSpace (𝐌 ⧸ CM)] [BorelSpace (𝐌 ⧸ CM)]
  (mu : Measure (𝐌 ⧸ CM)) [mu.IsHaarMeasure]

set_option hygiene false in
local notation "twistRep" χ => unitaryOrbitTwistRepresentative νM π χ

include hG in
set_option linter.overlappingInstances false in
set_option maxHeartbeats 1600000 in
/-- If `π` is square integrable modulo the split centre `A_M(F)` of `M_I(F)`, then for every
unitary unramified character `χ` the twist `π ⊗ χ`, pulled back to the points of the Levi
scheme, is square integrable modulo the full centre for some Haar measure on the central
quotient. -/
theorem exists_haar_isSquareIntegrableModCenter_pullback_twist
    (hsq : IsSquareIntegrableModCentralSubgroup CM hCM π.obj.representation mu)
    (χ : unitaryUnramifiedCharacters νM)
    [MeasurableSpace (rationalPoints (Standard.leviScheme i ν (rootSet i ν I)) ⧸
      Subgroup.center (rationalPoints (Standard.leviScheme i ν (rootSet i ν I))))]
    [BorelSpace (rationalPoints (Standard.leviScheme i ν (rootSet i ν I)) ⧸
      Subgroup.center (rationalPoints (Standard.leviScheme i ν (rootSet i ν I))))] :
    ∃ (haarM : Measure (rationalPoints (Standard.leviScheme i ν (rootSet i ν I)) ⧸
        Subgroup.center (rationalPoints (Standard.leviScheme i ν (rootSet i ν I)))))
      (_ : haarM.IsHaarMeasure),
      IsSquareIntegrableModCenter
        (SmoothRep.pullback eM (twistRep χ).val.obj).representation haarM := by
  let τ := (twistRep χ).val
  have hirr : τ.obj.representation.IsIrreducible := τ.property.1
  have hsqτ : IsSquareIntegrableModCentralSubgroup CM hCM τ.obj.representation mu :=
    isSquareIntegrableModCentralSubgroup_unitaryTwist CM hCM
      (unitaryUnramifiedInclusion νM χ).val.toMonoidHom (unramifiedCharacter_isOpen_ker _ _)
      (fun g => χ.property.2 g) mu hsq
  have : LocallyCompactSpace 𝐌 :=
    (isClosed_standardLeviPoints i ν (rootSet i ν I)).locallyCompactSpace
  have hsc : SecondCountableTopology (rationalPoints G) :=
    RationalPointFamily.reductiveRationalPoint_secondCountable F G hG
  have : SecondCountableTopology 𝐌 := @TopologicalSpace.Subtype.secondCountableTopology _ _
    (standardLeviPoints i ν (rootSet i ν I) : Set (rationalPoints G)) hsc
  let : MeasurableSpace (𝐌 ⧸ Subgroup.center 𝐌) := borel _
  have : BorelSpace (𝐌 ⧸ Subgroup.center 𝐌) := ⟨rfl⟩
  have hcof : CompactOpenCofinal 𝐌 := Langlands.Aubert.General.compactOpenCofinal_of_nonarchimedean 𝐌
  let μZ := centralSubgroupFullQuotientMeasure CM hCM mu
  have : μZ.IsHaarMeasure :=
    centralSubgroupFullQuotientMeasure_isHaar CM hCM hcof _ hirr mu hsqτ
  have hZ : IsSquareIntegrableModCenter τ.obj.representation μZ :=
    isSquareIntegrableModCenter_fullQuotientMeasure CM hCM hcof _ hirr mu hsqτ
  let f := centralQuotientCongr eM
  refine ⟨μZ.map f.symm, inferInstance, ?_⟩
  apply isSquareIntegrableModCenter_comp_continuousMulEquiv τ.obj.representation eM
  have hmap : (μZ.map f.symm).map f = μZ := by
    rw [Measure.map_map (g := (f : _ → _)) (f := (f.symm : _ → _)) f.continuous.measurable
      f.symm.continuous.measurable]
    have hid : (f : _ → _) ∘ (f.symm : _ → _) = id := funext fun x => f.apply_symm_apply x
    rw [hid, Measure.map_id]
  have key : ∀ (μ' : Measure (𝐌 ⧸ Subgroup.center 𝐌)) [μ'.IsHaarMeasure], μ' = μZ →
      IsSquareIntegrableModCenter τ.obj.representation μ' := by
    rintro μ' _ rfl
    exact hZ
  exact key _ hmap

end SquareIntegrable

section Counting

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [LocallyOfFiniteType G.X.hom] in
include hG hi in
/-- Distinct double cosets `P_I(F) z Q(F)` whose geometric-lemma pieces are full give distinct
Weyl indices: a normalizer element `n` with `n⁻¹ ∈ P_I(F) z Q(F)` determines the double coset,
and two such elements with the same class modulo `W^{M_{I'}}` differ by a point of
`M_{I'}(F) ⊆ Q(F)`. -/
theorem card_le_card_weylIndex_of_doubleCoset {Idx : Type*} [Fintype Idx] (z : Idx → rationalPoints G)
    (hz : Function.Injective fun k => DoubleCoset.mk (pointImage pₛ) (pointImage pₛ') (z k))
    (n : Idx → normalizerPoints i)
    (hn : ∀ k, conjugatedLevi i ν (rootSet i ν I) (n k) ≤ standardLevi i ν (rootSet i ν I'))
    (hab : ∀ k, ∃ a ∈ pointImage pₛ, ∃ b ∈ pointImage pₛ',
      ((n k : rationalPoints G))⁻¹ = a * z k * b) :
    Fintype.card Idx ≤ Nat.card (WeylIndex i ν (rootSet i ν I) (rootSet i ν I')) := by
  have := finite_weylIndex i ν (rootSet i ν I) (rootSet i ν I') hG hi
  let f : Idx → WeylIndex i ν (rootSet i ν I) (rootSet i ν I') := fun k =>
    weylIndexMk i ν _ _ ⟨QuotientGroup.mk (n k), n k, rfl, hn k⟩
  have hPpts' : pointImage pₛ' = standardParabolicPoints i ν (rootSet i ν I') :=
    congrArg (fun S : SubgroupFunctor G => S.carrier (Over.mk (𝟙 _)))
      (Standard.isRepresentedBy_parabolicHom i ν (rootSet i ν I')).2
  have hf : Function.Injective f := by
    intro k₁ k₂ h
    rw [weylIndexMk_eq_iff] at h
    have hw : ((n k₂ * (n k₁)⁻¹ : normalizerPoints i) : rationalPoints G) ∈ pointImage pₛ' := by
      rw [hPpts']
      apply coe_mem_standardParabolicPoints_of_mk_mem i ν (rootSet i ν I')
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
      exact h
    apply hz
    obtain ⟨a₁, ha₁, b₁, hb₁, e₁⟩ := hab k₁
    obtain ⟨a₂, ha₂, b₂, hb₂, e₂⟩ := hab k₂
    rw [Subgroup.coe_mul, Subgroup.coe_inv] at hw
    change DoubleCoset.mk _ _ (z k₁) = DoubleCoset.mk _ _ (z k₂)
    rw [DoubleCoset.eq]
    refine ⟨a₂⁻¹ * a₁, mul_mem (inv_mem ha₂) ha₁,
      b₁ * ((n k₂ : rationalPoints G) * ((n k₁ : rationalPoints G))⁻¹)⁻¹ * b₂⁻¹,
      mul_mem (mul_mem hb₁ (inv_mem hw)) (inv_mem hb₂), ?_⟩
    have hz₂ : z k₂ = a₂⁻¹ * ((n k₂ : rationalPoints G))⁻¹ * b₂⁻¹ := by
      rw [e₂]
      group
    have hz₁ : a₁ * z k₁ * b₁ = ((n k₁ : rationalPoints G))⁻¹ := e₁.symm
    rw [hz₂]
    calc a₂⁻¹ * ((n k₂ : rationalPoints G))⁻¹ * b₂⁻¹
        = a₂⁻¹ * ((n k₁ : rationalPoints G)⁻¹ * (n k₁ : rationalPoints G) *
            ((n k₂ : rationalPoints G))⁻¹) * b₂⁻¹ := by group
      _ = a₂⁻¹ * ((a₁ * z k₁ * b₁) * (n k₁ : rationalPoints G) *
            ((n k₂ : rationalPoints G))⁻¹) * b₂⁻¹ := by rw [hz₁]
      _ = a₂⁻¹ * a₁ * z k₁ *
            (b₁ * ((n k₂ : rationalPoints G) * ((n k₁ : rationalPoints G))⁻¹)⁻¹ * b₂⁻¹) := by
          group
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective f hf

end Counting

section Main

variable {ζ' : cocharacterLattice T} (hζ' : IsStandardCocharacter i ν (rootSet i ν I') ζ')

variable {Tc : CommGroupScheme (Spec (CommRingCat.of F))}
  (sc : Tc.toGrp ⟶ Standard.leviScheme i ν (rootSet i ν I)) (hs : IsSplitComponent sc)

set_option hygiene false in
local notation "CM" => rationalLeviSplitCenter I sc
set_option hygiene false in
local notation "hCM" => rationalLeviSplitCenter_le_center I sc hs

variable [(CM).Normal]
  (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := 𝐌))
  [MeasurableSpace (𝐌 ⧸ CM)] [BorelSpace (𝐌 ⧸ CM)]
  (mu : Measure (𝐌 ⧸ CM)) [mu.IsHaarMeasure]
  {A : CommGroupScheme (Spec (CommRingCat.of F))} {qA : A.toGrp ⟶ T.toGrp}
  (hA : IsCompatibleStandardSplitComponent i ν (rootSet i ν I') A qA)

set_option hygiene false in
local notation "twistRep" χ => unitaryOrbitTwistRepresentative νM π χ
set_option hygiene false in
local notation "induced" χ =>
  (normalizedInductionFunctor decomp closedU).obj (twistRep χ).val.obj

set_option linter.overlappingInstances false in
omit [BorelSpace (𝐌 ⧸ CM)] in
set_option maxHeartbeats 3000000 in
/-- **Reduction of the ordinary length bound to the lower induced representations**
(Waldspurger V.1.1, proof, with III.3.2 and III.3.3). If, for a standard cocharacter of `P_I`,
the lower induced representations at regular unitary twists are irreducible, then the unitary
weight part of the ordinary normalized Jacquet module of `I_P^G(π ⊗ χ)` has length at most the
number of Weyl indices. -/
theorem weakJacquetRegularOrdinaryLength_of_lowerInducedRegular [BorelSpace (𝐌 ⧸ CM)]
    (hLIR : ∀ {ζ : cocharacterLattice T} (hζ : IsStandardCocharacter i ν (rootSet i ν I) ζ),
      LowerInducedRegularStatement hG hi hν I I' hζ sc hs π mu) :
    WeakJacquetRegularOrdinaryLengthStatement hG hi hν I I' hζ' sc hs π mu hA := by
  intro hsq χ hχ K₀ B hB hmem hρ D j hj
  classical
  have := hi.isSplitSubtorus.mono
  obtain ⟨ζ, hζ⟩ :=
    (standardCocharacter F G hG T i hi ν hν (rootSet i ν I) (rootSet_subset i ν I)).1
  -- The represented unitary Jacquet module of the induced representation.
  have h₁ := length_unitaryWeightPart_standardOrdinaryJacquetObject hG hi hν I' hA (induced χ)
  let ρM := SmoothRep.pullback eM (twistRep χ).val.obj
  obtain ⟨Eind⟩ := nonempty_normalizedInduction_equiv_leviInduction hG hi hν I
    (twistRep χ).val.obj
  have h₂ := repLength_congr (leviUnitaryJacquetModuleEquivOfEquiv pₛ' lₛ' rₛ' geom'.1 geom'.2.1
    geom'.2.2.1 geom'.2.2.2 (isSplitComponent_standardComponentSchemeHom hA) _ _ Eind)
  -- The tempered geometric lemma bound.
  let : MeasurableSpace (rationalPoints (Standard.leviScheme i ν (rootSet i ν I)) ⧸
      Subgroup.center (rationalPoints (Standard.leviScheme i ν (rootSet i ν I)))) := borel _
  have : BorelSpace (rationalPoints (Standard.leviScheme i ν (rootSet i ν I)) ⧸
      Subgroup.center (rationalPoints (Standard.leviScheme i ν (rootSet i ν I)))) := ⟨rfl⟩
  obtain ⟨haarM, _, hsqM⟩ :=
    exists_haar_isSquareIntegrableModCenter_pullback_twist hG I sc hs π mu hsq χ
  obtain ⟨m, c, z, hz, Dg, hle⟩ := repLength_leviUnitaryJacquetModule_le_sum_fullPieces F G hG
    _ _ _ _ _ _ pₛ lₛ rₛ geom.1 geom.2.1 geom.2.2.1 geom.2.2.2 pₛ' lₛ' rₛ'
    geom'.1 geom'.2.1 geom'.2.2.1 geom'.2.2.2 A
    (standardComponentSchemeHom (i := i) (ν := ν) (J := rootSet i ν I') qA)
    (isSplitComponent_standardComponentSchemeHom hA) haarM ρM hsqM
  -- Each full piece is an irreducible lower induced representation.
  have hpiece : ∀ k ∈ Finset.univ.filter (fun k => IsIso (Dg k).p'),
      repLength ((Dg k).pieceFunctor.obj ρM).ρ = 1 := by
    intro k hk
    have : IsIso (Dg k).p' := (Finset.mem_filter.mp hk).2
    obtain ⟨n, hn, -, ⟨E⟩⟩ :=
      exists_lowerInducedRepresentation_equiv_fullPiece hG hi hν I I' hζ π χ (Dg k)
    rw [repLength_congr E]
    exact repLength_eq_one_iff.mpr ((hLIR hζ hsq χ hχ).1 n hn).2
  -- Counting the full pieces by Weyl indices.
  have hex : ∀ k : {k : Fin m // IsIso (Dg k).p'}, ∃ (n : normalizerPoints i)
      (_ : conjugatedLevi i ν (rootSet i ν I) n ≤ standardLevi i ν (rootSet i ν I')),
      ∃ a ∈ pointImage pₛ, ∃ b ∈ pointImage pₛ',
        ((n : rationalPoints G))⁻¹ = a * z k * b := by
    intro k
    have := k.2
    obtain ⟨n, hn, hab, -⟩ :=
      exists_lowerInducedRepresentation_equiv_fullPiece hG hi hν I I' hζ π χ (Dg k)
    exact ⟨n, hn, hab⟩
  choose n hn hab using hex
  have hcard := card_le_card_weylIndex_of_doubleCoset hG hi I I'
    (Idx := {k : Fin m // IsIso (Dg k).p'}) (fun k => z k.1)
    (fun k₁ k₂ h => Subtype.ext (c.injective (by
      change DoubleCoset.mk _ _ (z k₁.1) = DoubleCoset.mk _ _ (z k₂.1) at h
      rw [← hz k₁.1, ← hz k₂.1]
      exact h))) n hn hab
  refine (le_of_eq h₁).trans ?_
  rw [h₂]
  refine hle.trans ?_
  rw [Finset.sum_congr rfl hpiece, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [Fintype.card_subtype] at hcard
  exact_mod_cast hcard

set_option linter.overlappingInstances false in
omit [BorelSpace (𝐌 ⧸ CM)] in
/-- **The length of the unitary weight part of the ordinary Jacquet module at a regular point**
(Waldspurger V.1.1, proof, with Lemmas III.3.2 and III.3.3): `WeakJacquetRegularOrdinaryLengthStatement`
holds. -/
theorem weakJacquetRegularOrdinaryLength [BorelSpace (𝐌 ⧸ CM)] :
    WeakJacquetRegularOrdinaryLengthStatement hG hi hν I I' hζ' sc hs π mu hA :=
  weakJacquetRegularOrdinaryLength_of_lowerInducedRegular hG hi hν I I' hζ' sc hs π mu hA
    fun hζ => lowerInducedRegular hG hi hν I I' hζ sc hs π mu

end Main

end Langlands.HarishChandraSchwartz.WeakExpansion
