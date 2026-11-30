import Langlands.Representation.CuspidalSupport.CompactOpenInertialFinitenessStatement
import Langlands.Representation.CuspidalSupport.RationalCuspidalInertiaFinitenessReduction
import Langlands.Representation.CuspidalSupport.RationalNormKernelUniformSupportProof
import Langlands.Representation.CuspidalSupport.RationalNormKernelTwistEquivalenceProof
import Langlands.Representation.CompactCoefficient.UniformSupportFinitenessProof
import Langlands.Representation.CuspidalSupport.BernsteinSupportComparison
import Langlands.Representation.CuspidalSupport.BernsteinRepresentedCuspidality
import Langlands.Representation.Jacquet.BernsteinFixedVectorVisibility
import Langlands.Representation.Jacquet.IrreducibleFixedVectorGeneration
import Langlands.Representation.Aubert.General.InductionCompactVisibility
import Langlands.Representation.Category.FixedVectorConstituent
import Langlands.Representation.CuspidalSupport.BernsteinSupportInvarianceReduction
import Langlands.Representation.Exponents.LeviSupercuspidalInductionAssociationProof

/-! # Compact open subgroups meet finitely many Bernstein components (Renard VI.10.6)

`compactOpenInertialFiniteness` proves `CompactOpenInertialFinitenessStatement`.
The finiteness conjunct uses uniform coefficient support on the norm kernels of
standard Levis. The union conjunct uses the invariance of the irreducible
constituents of normalized induction under untwisted association of cuspidal data,
which `bernsteinAssociatedSupportInvariance_of_represented` derives from the
represented VI.5.4 theorem `leviSupercuspidalInductionAssociation`.
-/

noncomputable section

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Aubert.General.RationalPointFamily
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.SmoothRep

universe uG uW

/-- Nonzero fixed vectors, as a nontrivial fixed space or as an explicit vector. -/
theorem nontrivial_fixedVectors_iff_exists_ne_zero
    {H : Type uG} [Group H] [TopologicalSpace H] (A : SmoothRep.{0, uG, uW} ℂ H)
    (K : Subgroup H) :
    Nontrivial (fixedVectors A.representation K) ↔
      ∃ x : A, x ≠ 0 ∧ ∀ k ∈ K, A.representation k x = x := by
  constructor
  · intro hA
    obtain ⟨w, hw⟩ := exists_ne (0 : fixedVectors A.representation K)
    exact ⟨w.val, fun h => hw (Subtype.ext h), fun k hk => w.property ⟨k, hk⟩⟩
  · rintro ⟨x, hx0, hx⟩
    have hmem : x ∈ fixedVectors A.representation K := fun k => hx k k.property
    refine ⟨⟨⟨x, hmem⟩, 0, fun h => hx0 ?_⟩⟩
    have h' := congrArg Subtype.val h
    exact h'

end Langlands.SmoothRep

namespace Langlands.CuspidalSupport

universe uF uV

open MeasureTheory Plancherel

section Local

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)

local instance compactOpenFinitenessAmbientAffine : IsAffine G.X.left :=
  isAffine_of_isAffineHom G.X.hom
local instance compactOpenFinitenessFieldT2 : T2Space F :=
  Langlands.HarmonicAnalysis.GeneralLocalField.t2Space F
local instance compactOpenFinitenessAmbientTopology : TopologicalSpace (rationalPoints G) :=
  pointTopology
local instance compactOpenFinitenessLeviClosedImmersion (I : Finset (SimpleRoot i ν)) :
    IsClosedImmersion (Standard.leviHom i ν (rootSet i ν I)).hom.hom.left :=
  Standard.isClosedSubgroup_leviHom i ν (rootSet i ν I)
local instance compactOpenFinitenessLeviAffine (I : Finset (SimpleRoot i ν)) :
    IsAffine (bernsteinLeviScheme i ν I).X.left :=
  isAffine_of_isAffineHom (Standard.leviHom i ν (rootSet i ν I)).hom.hom.left
local instance compactOpenFinitenessLeviFiniteType (I : Finset (SimpleRoot i ν)) :
    LocallyOfFiniteType (bernsteinLeviScheme i ν I).X.hom := by
  rw [← (Standard.leviHom i ν (rootSet i ν I)).hom.hom.w]
  infer_instance
local instance compactOpenFinitenessLeviTopology (I : Finset (SimpleRoot i ν)) :
    TopologicalSpace (rationalPoints (bernsteinLeviScheme i ν I)) :=
  rationalPointTopology F (bernsteinLeviScheme i ν I).X

variable [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]
  (family : BernsteinStandardFamily i ν)

local instance compactOpenFinitenessLeviLocalCompact (I : Finset (SimpleRoot i ν)) :
    LocallyCompactSpace (rationalPoints (bernsteinLeviScheme i ν I)) := by
  have := (isClosed_levi i ν I).locallyCompactSpace
  exact (leviRationalPointHomeomorph i ν I).toHomeomorph.isClosedEmbedding.locallyCompactSpace

local instance compactOpenFinitenessLeviNonarchimedean (I : Finset (SimpleRoot i ν)) :
    NonarchimedeanGroup (rationalPoints (bernsteinLeviScheme i ν I)) := by
  let e := leviRationalPointHomeomorph i ν I
  have : IsTopologicalGroup (rationalPoints (bernsteinLeviScheme i ν I)) :=
    Topology.IsInducing.isTopologicalGroup e.toMulEquiv e.toHomeomorph.isInducing
  exact NonarchimedeanGroup.nonarchimedean_of_emb e.symm.toMulEquiv.toMonoidHom
    e.symm.toHomeomorph.isOpenEmbedding

omit [LocallyOfFiniteType G.X.hom] in
/-- Lemma III.2.2 in detection form, on the represented Levi scheme: for a fixed standard
Levi and a compact open `K`, finitely many compact open subgroups of the Levi's rational
points detect every nonzero `K`-fixed vector of normalized induction. -/
theorem exists_leviFixedVectorDetection (I : Finset (SimpleRoot i ν))
    (K : OpenSubgroup (rationalPoints G)) :
    ∃ (t : Finset (rationalPoints G))
      (L : t → OpenSubgroup (rationalPoints (bernsteinLeviScheme i ν I))),
      (∀ x, IsCompact (L x : Set (rationalPoints (bernsteinLeviScheme i ν I)))) ∧
      ∀ ρ : SmoothRep.{0, uF, uV} ℂ (rationalPoints (bernsteinLeviScheme i ν I)),
        Nontrivial (fixedVectors (rationalStandardInduction i ν family I ρ).representation
          K.toSubgroup) →
        ∃ x, Nontrivial (fixedVectors ρ.representation (L x).toSubgroup) := by
  have := family.maximalSplitTorus.isSplitSubtorus.mono
  have : CompactSpace (Induction.LeftQuotient (parabolic i ν I)) :=
    compactSpace_leftQuotient_parabolic i ν BruhatTits.dynamicParabolicQuotientCompact
      standardCocharacter family.connectedReductive family.maximalSplitTorus
      family.genericCocharacter I
  obtain ⟨t, L, hLc, hL⟩ := finiteInductionFixedVectorVisibility.{uF, uV}
    (family.decomposition I) (family.closedUnipotent I) (family.closedLevi I) K
  let e := leviRationalPointHomeomorph i ν I
  refine ⟨t, fun x => (L x).comap e.toMulEquiv.toMonoidHom e.continuous, ?_, ?_⟩
  · intro x
    exact (e.toHomeomorph.isCompact_preimage (s := (L x : Set (levi i ν I)))).mpr (hLc x)
  · intro ρ hρ
    obtain ⟨x, hx⟩ := hL (bernsteinLiteralLeviRep i ν I ρ) hρ
    refine ⟨x, ?_⟩
    obtain ⟨v, hv⟩ := exists_ne
      (0 : fixedVectors (bernsteinLiteralLeviRep i ν I ρ).representation (L x).toSubgroup)
    have hmem : v.val ∈ fixedVectors ρ.representation
        ((L x).comap e.toMulEquiv.toMonoidHom e.continuous).toSubgroup := by
      intro k
      have hk := v.property ⟨e k, k.property⟩
      change ρ.representation (e.symm (e k)) v.val = v.val at hk
      rw [e.symm_apply_apply] at hk
      exact hk
    refine ⟨⟨⟨v.val, hmem⟩, 0, fun h => hv ?_⟩⟩
    have h' := congrArg Subtype.val h
    exact Subtype.ext h'

/-- Same standard Levi and equal Levi inertia classes give inertially related data. -/
theorem isBernsteinInertiaRelated_of_leviInertiaClass_eq
    (a b : BernsteinCuspidalDatum.{uF, uV} i ν family)
    (h : (⟨a.roots, rationalIrreducibleInertiaClass _ a.representation a.irreducible⟩ :
        Σ I : Finset (SimpleRoot i ν),
          RationalIrreducibleInertiaClass.{uF, uV} (bernsteinLeviScheme i ν I)) =
      ⟨b.roots, rationalIrreducibleInertiaClass _ b.representation b.irreducible⟩) :
    IsBernsteinInertiaRelated i ν family a b := by
  obtain ⟨I, ρ, hρ, hc⟩ := a
  obtain ⟨J, σ, hσ, hd⟩ := b
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.mp h
  have h' := (rationalIrreducibleInertiaClass_eq_iff _ ρ σ hρ hσ).mp (eq_of_heq h)
  exact ⟨RationalLeviConjugacy.refl _, h'.trans
    (IsRationalInertiaRelated.of_iso (rationalIsoPullbackReflIso σ).symm)⟩

/-- Remark VI.3.4 on one actual standard Levi: only finitely many inertia classes
of irreducible literal-cuspidal actions of the Levi have nonzero fixed vectors
for a compact open subgroup of the Levi. -/
theorem leviCuspidalInertia_fixedVectors_finite
    (hRemark : RationalCuspidalInertiaFinitenessStatement.{uF, uV})
    (I : Finset (SimpleRoot i ν))
    (K : OpenSubgroup (rationalPoints (bernsteinLeviScheme i ν I)))
    (hK : IsCompact (K : Set (rationalPoints (bernsteinLeviScheme i ν I)))) :
    {c : RationalIrreducibleInertiaClass.{uF, uV} (bernsteinLeviScheme i ν I) |
      ∃ (ρ : SmoothRep.{0, uF, uV} ℂ (rationalPoints (bernsteinLeviScheme i ν I)))
        (hρ : ρ.IsIrreducible),
        Langlands.Aubert.General.IsLeviCuspidal (parabolic i ν) (levi i ν) (unipotent i ν)
          family.closedUnipotent I (family.closedLevi I) (family.leviDecomposition I)
          (bernsteinLiteralLeviRep i ν I ρ) ∧
        rationalIrreducibleInertiaClass _ ρ hρ = c ∧
        Nontrivial (fixedVectors ρ.representation K.toSubgroup)}.Finite := by
  classical
  have := family.maximalSplitTorus.isSplitSubtorus.mono
  let hgeom := bernsteinStandardRepresentativesGeometric i ν family I
  let hL := hgeom.2.1.isConnectedReductive
  let j := standardLeviTorusFactor i ν (rootSet i ν I)
    (Standard.isRepresentedBy_leviHom i ν (rootSet i ν I))
  have hj : IsMaximalSplitTorus j :=
    family.maximalSplitTorus.isMaximalSplitTorus_standardLeviTorusFactor
      i ν (rootSet i ν I) (Standard.isRepresentedBy_leviHom i ν (rootSet i ν I))
      (Standard.isClosedSubgroup_leviHom i ν (rootSet i ν I))
  have hjmono := hj.isSplitSubtorus.mono
  have hνj : IsGenericCocharacter j ν :=
    (standardLeviStandardFamilies dynamicLie standardCocharacter F G
      family.connectedReductive T i family.maximalSplitTorus ν
      family.genericCocharacter (rootSet i ν I) (rootSet_subset i ν I)
      (bernsteinLeviScheme i ν I) hL (Standard.leviHom i ν (rootSet i ν I))
      (Standard.isRepresentedBy_leviHom i ν (rootSet i ν I))
      (Standard.isClosedSubgroup_leviHom i ν (rootSet i ν I))).2.1
  have hRoots := relativeRootSystem F (bernsteinLeviScheme i ν I) hL T j hj
  let := simpleRelativeRootFintype j hRoots hj.isSplitSubtorus.1 ν
  let hOwn := isSemidirectDecomposition_of_standardCocharacterStatement
    j ν standardCocharacter hL hj hνj
  have hUL (J : Finset (SimpleRoot j ν)) :
      IsClosed (unipotent j ν J : Set (rationalPoints (bernsteinLeviScheme i ν I))) :=
    isClosed_unipotent j ν J
  have : T2Space (rationalPoints (bernsteinLeviScheme i ν I)) :=
    rationalPoint_t2Space F (bernsteinLeviScheme i ν I)
  refine (hRemark F (bernsteinLeviScheme i ν I) hL T j hj ν hνj standardCocharacter
    hRoots hUL K hK).subset ?_
  rintro c ⟨ρ, hρ, hc, rfl, hfix⟩
  refine ⟨ρ, hρ, ?_, rfl, hfix⟩
  have hc' := (rationalLeviCuspidalityTransport dynamicLie standardCocharacter
    F G family.connectedReductive T i family.maximalSplitTorus ν
    family.genericCocharacter I hL family.closedUnipotent hUL
    (family.closedLevi I) (family.leviDecomposition I) hOwn
    (bernsteinLiteralLeviRep i ν I ρ)).mpr hc
  exact hc'.of_iso (SmoothRep.pullbackSymmIso (leviRationalPointHomeomorph i ν I).symm ρ).symm

/-- The finiteness conjunct of Renard VI.10.6. Compact fixed-vector detection
reduces it to fixed-level finiteness on the norm kernels of standard Levis. -/
theorem bernsteinInertialSupport_fixedVectors_finite
    (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G))) :
    {s : BernsteinInertialClass.{uF, max uF uV} i ν family |
      ∃ π : SmoothRep.{0, uF, max uF uV} ℂ (rationalPoints G),
        IsBernsteinInertialSupport i ν family s π ∧
          Nontrivial (fixedVectors π.representation K.toSubgroup)}.Finite := by
  classical
  have hRemark : RationalCuspidalInertiaFinitenessStatement.{uF, max uF uV} := by
    refine rationalCuspidalInertiaFiniteness_of_jointBasis ?_
      rationalNormKernelTwistEquivalence BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence
    intro k _ _ _ _ H hH S j hj
    have := hH.isAffineHom
    have := hH.smooth
    have := hj.isSplitSubtorus.mono
    have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
    let : TopologicalSpace (rationalPoints H) := rationalPointTopology k H.X
    have := rationalPoint_isTopologicalGroup k H
    intro _ _ _ νH hνH hStandard hRoots hU L hL
    let N := rationalCommonNormKernel H
    have : LocallyCompactSpace N := (isOpen_rationalCommonNormKernel H).locallyCompactSpace
    let : MeasurableSpace N := borel N
    have : BorelSpace N := ⟨rfl⟩
    exact CompactCoefficientClass.fixedStratum_finite_of_uniformSupport (Measure.haar : Measure N)
      L hL (rationalNormKernelUniformSupport k H hH S j hj νH hνH hStandard hRoots hU L hL)
  have := family.finiteSimpleRoots
  let := Fintype.ofFinite (SimpleRoot i ν)
  choose t L hLc hL using fun I : Finset (SimpleRoot i ν) =>
    exists_leviFixedVectorDetection.{uF, max uF uV} i ν family I K
  let key : BernsteinCuspidalDatum.{uF, max uF uV} i ν family →
      Σ I : Finset (SimpleRoot i ν),
        RationalIrreducibleInertiaClass.{uF, max uF uV} (bernsteinLeviScheme i ν I) :=
    fun a => ⟨a.roots, rationalIrreducibleInertiaClass _ a.representation a.irreducible⟩
  let C : ∀ I, t I → Set (RationalIrreducibleInertiaClass.{uF, max uF uV}
      (bernsteinLeviScheme i ν I)) := fun I x =>
    {c | ∃ (ρ : SmoothRep.{0, uF, max uF uV} ℂ (rationalPoints (bernsteinLeviScheme i ν I)))
        (hρ : ρ.IsIrreducible),
        Langlands.Aubert.General.IsLeviCuspidal (parabolic i ν) (levi i ν) (unipotent i ν)
          family.closedUnipotent I (family.closedLevi I) (family.leviDecomposition I)
          (bernsteinLiteralLeviRep i ν I ρ) ∧
        rationalIrreducibleInertiaClass _ ρ hρ = c ∧
        Nontrivial (fixedVectors ρ.representation (L I x).toSubgroup)}
  have hC : ∀ I x, (C I x).Finite := fun I x =>
    leviCuspidalInertia_fixedVectors_finite.{uF, max uF uV} i ν family hRemark I
      (L I x) (hLc I x)
  let W := ⋃ I, ⋃ x : t I, Sigma.mk I '' C I x
  have hW : W.Finite :=
    Set.finite_iUnion fun I => Set.finite_iUnion fun x => (hC I x).image _
  refine (hW.biUnion (t := fun p =>
    {s | ∃ a, key a = p ∧ bernsteinInertialClass i ν family a = s}) ?_).subset ?_
  · intro p _
    apply Set.Subsingleton.finite
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact (bernsteinInertialClass_eq_iff i ν family a b).mpr
      (isBernsteinInertiaRelated_of_leviInertiaClass_eq i ν family a b (ha.trans hb.symm))
  · rintro s ⟨π, ⟨a, rfl, hsupp⟩, hfix⟩
    have hind := SmoothRep.nontrivial_fixedVectors_of_isSubquotient K hK hsupp.2 hfix
    obtain ⟨x, hx⟩ := hL a.roots a.representation hind
    refine Set.mem_biUnion (x := key a) ?_ ⟨a, rfl, rfl⟩
    exact Set.mem_iUnion.mpr ⟨a.roots, Set.mem_iUnion.mpr ⟨x,
      ⟨_, ⟨a.representation, a.irreducible, a.cuspidal, rfl, hx⟩, rfl⟩⟩⟩

/-- The union conjunct of Renard VI.10.6: a nonzero fixed vector in a constituent
of one induction gives one in a constituent of every inertially related induction. -/
theorem bernsteinCuspidalSupport_fixedVectors_of_inertiaRelated
    (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
    (a b : BernsteinCuspidalDatum.{uF, max uF uV} i ν family)
    (hab : IsBernsteinInertiaRelated i ν family a b)
    (π : SmoothRep.{0, uF, max uF uV} ℂ (rationalPoints G))
    (hπ : IsBernsteinCuspidalSupport i ν family a π)
    (hfix : Nontrivial (fixedVectors π.representation K.toSubgroup)) :
    ∃ τ : SmoothRep.{0, uF, max uF uV} ℂ (rationalPoints G),
      IsBernsteinCuspidalSupport i ν family b τ ∧
        Nontrivial (fixedVectors τ.representation K.toSubgroup) := by
  have hAssoc : BernsteinAssociatedSupportInvarianceStatement.{uF, uV} i ν family :=
    bernsteinAssociatedSupportInvariance_of_represented i ν family
      RepresentedParabolic.leviSupercuspidalInductionAssociation
  obtain ⟨c, h⟩ := hab
  let d := Jacquet.bernsteinInertiaRepresentativeOnSourceLevi i ν family a b c h
  have hd : AreBernsteinCuspidalDataAssociated i ν family d b :=
    Jacquet.bernsteinInertiaRepresentativeOnSourceLevi_associated i ν family a b c h
  have hind : Nontrivial (fixedVectors (rationalStandardInduction i ν family a.roots
      a.representation).representation K.toSubgroup) :=
    SmoothRep.nontrivial_fixedVectors_of_isSubquotient K hK hπ.2 hfix
  have hind' : Nontrivial (fixedVectors (rationalStandardInduction i ν family a.roots
      (rationalIsoPullback (H := bernsteinLeviScheme i ν a.roots)
        (K := bernsteinLeviScheme i ν b.roots) c.iso b.representation)).representation
      K.toSubgroup) :=
    (nontrivial_inductionFixedVectors_iff_of_rationalInertiaRelated i ν family a.roots
      K hK h).mp hind
  obtain ⟨τ, hτ, hτd, hτfix⟩ :=
    SmoothRep.hasFixedVectorConstituent_of_nontrivial _ K.toSubgroup hind'
  have hτsupp : IsBernsteinCuspidalSupport i ν family d τ := by
    simpa only [IsBernsteinCuspidalSupport, bernsteinInduction,
      Jacquet.bernsteinInertiaRepresentativeOnSourceLevi,
      BernsteinCuspidalDatum.replaceInertia, rationalStandardInduction, d] using
      (And.intro hτ hτd)
  exact ⟨τ, (hAssoc d b hd τ).mp hτsupp, hτfix⟩

end Local

/-- Renard VI.10.6, Theorem, "more precisely" part: for a compact open subgroup `K`,
finitely many inertial classes support an irreducible representation with a nonzero
`K`-fixed vector, and the cuspidal supports of such representations form a union of
inertial classes. -/
theorem compactOpenInertialFiniteness :
    CompactOpenInertialFinitenessStatement.{uF, uV} := by
  intro F _ _ _ _ G _ _ T i ν _ _ family K hK
  let : TopologicalSpace (rationalPoints G) := pointTopology
  refine ⟨(bernsteinInertialSupport_fixedVectors_finite i ν family K hK).subset ?_, ?_⟩
  · rintro s ⟨π, hπ, hfix⟩
    exact ⟨π, hπ, (SmoothRep.nontrivial_fixedVectors_iff_exists_ne_zero _ _).mpr hfix⟩
  · rintro a b hab ⟨π, hπ, hfix⟩
    obtain ⟨τ, hτ, hτfix⟩ := bernsteinCuspidalSupport_fixedVectors_of_inertiaRelated i ν
      family K hK a b hab π hπ
      ((SmoothRep.nontrivial_fixedVectors_iff_exists_ne_zero _ _).mpr hfix)
    exact ⟨τ, hτ, (SmoothRep.nontrivial_fixedVectors_iff_exists_ne_zero _ _).mp hτfix⟩

end Langlands.CuspidalSupport
