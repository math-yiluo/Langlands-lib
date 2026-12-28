import Langlands.Representation.LanglandsClassification.LanglandsTripletOppositePieceSeparation
import Langlands.Representation.LanglandsClassification.OppositeLeviParabolic
import Langlands.Representation.Families.InducedTwistExclusionGenericity
import Langlands.Representation.Intertwining.PQIdentitySupportProof

/-! # Opposite pieces for the entire tempered induction -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Support
open GroupScheme RealTorusSpace Aubert.General Aubert.General.RepresentedParabolic
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [T2Space k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  [Smooth G.X.hom] [LocallyOfFiniteType G.X.hom]

local instance pointSpace : TopologicalSpace (rationalPoints G) := RationalPointFamily.pointTopology

variable [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]
  {P M N : GroupScheme (Spec (CommRingCat.of k))}
  {p : P ⟶ G} {l : M ⟶ P} {r : N ⟶ P}
  {hp : IsParabolicSubgroup p} {hr : LeviSubgroup.IsGeometricUnipotentRadical r}
  {hl : IsRationalLeviSubgroup l} {hmul : IsIso (subgroupMultiplication l r)}
  (O : OppositeLeviParabolicData p l) {z : rationalPoints G}
  (D : GeometricLemmaIntersectionDatum p l r hp hr hl hmul
    O.inclusion O.levi O.unipotent O.isParabolic O.isRadical O.isLevi O.multiplication z)

/-- Change representatives in the identity orbit through the very same
support quotient. The representative supplied by the geometric lemma
need not itself be one. -/
def atIdentity (hG : IsConnectedReductive G)
    (hf : Finite (parabolicDoubleCosets p O.inclusion))
    (hz : DoubleCoset.mk (pointImage p) (pointImage O.inclusion) z =
      identityParabolicDoubleCoset p O.inclusion)
    (W : letI := leviPointTopology l hl; SmoothRep.{0,u,v} ℂ (rationalPoints M)) :
    letI := leviPointTopology l hl
    (D.pieceFunctor.obj W).ρ.Equiv W.representation := by
  let := leviPointTopology l hl
  apply Classical.choice
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have := Langlands.AlgebraicGeometry.PointTopology.rationalPoint_t2Space k G
  have := RationalPointFamily.reductiveRationalPoint_secondCountable k G hG
  have : SigmaCompactSpace (rationalPoints G) := sigmaCompactSpace_of_locallyCompact_secondCountable
  obtain ⟨n, ⟨s⟩⟩ := Geometric.closedSubgroupOrbitOrdering (rationalPoints G)
    (pointImage p) (pointImage O.inclusion) (isClosed_pointImage p hp.isClosedSubgroup)
      (isClosed_pointImage O.inclusion O.isParabolic.isClosedSubgroup) hf
  obtain ⟨compare, f, -⟩ := pqSupportGraded.{u,v} k G hG P M N O.parabolic O.radical
    p l r hp hl hr hmul O.inclusion O.levi O.unipotent O.isParabolic O.isLevi O.isRadical
    O.multiplication O.levi_comp.symm
  have e := compare _ s.isBruhatRefinement_bruhatLinearOrder (identityParabolicDoubleCoset p O.inclusion)
  exact ⟨(Representation.equivOfIso (((e.2.2 z hz D).some.symm ≪≫ e.2.1.some).app W)).trans (f W)⟩

variable {A : CommGroupScheme (Spec (CommRingCat.of k))} {a : A.toGrp ⟶ M}
  (pres : ParabolicRootPresentation p l a)

private local instance : Mono pres.data.i.hom.hom.left :=
  pres.isCompatible.maximalSplit.isSplitSubtorus.mono

/-- The source cone displacement and opposite tempered cone exclude all
characters of the inducing real part, including when the tempered module
before twisting has more than one irreducible constituent. -/
theorem away (hG : IsConnectedReductive G) (R : RelativeRootReflectionData pres.data.i)
    (hz : DoubleCoset.mk (pointImage p) (pointImage O.inclusion) z ≠
      identityParabolicDoubleCoset p O.inclusion) :
    haveI := hl.isConnectedReductive.isAffineHom
    letI := leviPointTopology l hl
    haveI := leviPoints_locallyCompactSpace p l hp hl
    haveI := leviPoints_nonarchimedeanGroup p l hp hl
    ∀ (σ : SmoothRep.{0,u,v} ℂ (rationalPoints M)) (ψ : leviUnramifiedCharacters l hl),
    IsNormalizedExponentTempered hl.isConnectedReductive σ →
    leviUnramifiedRealPart l hl a pres.isCompatible.splitComponent ψ ∈
      restrictedCorootChamber pres.data.i pres.data.ν pres.data.J pres.data.f R →
    let τ := σ.twist ψ.val.toMonoidHom (Plancherel.unramifiedCharacter_isOpen_ker _ ψ)
    ∀ χ θ : rationalPoints A.toGrp →* ℂˣ,
      Plancherel.SplitTorus.normalizedRealPart
        pres.isCompatible.splitComponent.isCentralSplitTorus.1.1 χ =
        leviUnramifiedRealPart l hl a pres.isCompatible.splitComponent ψ →
      IsGeneralizedEigencharacter ((D.pieceFunctor.obj τ).ρ.comp (rationalPoints.map a)) θ →
      ∃ t, ‖(θ t : ℂ)‖ ≠ ‖(χ t : ℂ)‖ := by
  have := hl.isConnectedReductive.isAffineHom
  let := leviPointTopology l hl
  have := leviPoints_locallyCompactSpace p l hp hl
  have := leviPoints_nonarchimedeanGroup p l hp hl
  intro σ ψ hσ hψ τ χ θ hχ hθ
  let ha := pres.isCompatible.splitComponent
  obtain ⟨opp⟩ := parabolicRootPresentationExistence k G hG O.parabolic M A O.inclusion O.levi a
    O.isParabolic O.isLevi ha
  have hpoints : (SubgroupFunctor.range p).carrier (Over.mk (𝟙 _)) ⊓
      (SubgroupFunctor.range O.inclusion).carrier (Over.mk (𝟙 _)) =
      (SubgroupFunctor.range (l ≫ p)).carrier (Over.mk (𝟙 _)) := by
    simpa only [pointImage_eq_range_carrier] using O.intersection
  obtain ⟨A',a',g,ha',hg⟩ := D.exists_isSplitComponent_factor ha
  let := leviPointTopology D.l' D.hl'
  have hadm : τ.IsAdmissible := (SmoothRep.isAdmissible_twist_iff ψ.val.toMonoidHom
    (Plancherel.unramifiedCharacter_isOpen_ker _ ψ) σ).mpr hσ.isAdmissible
  have hJ := arbitraryParabolicJacquetAdmissibility k M hl.isConnectedReductive D.P' D.M' D.N'
    D.p' D.l' D.r' D.hp' D.hl' D.hr' D.hmul' τ hadm
  have hJ' : ((leviJacquetFunctor D.p' D.l' D.r' D.hp' D.hr' D.hl' D.hmul').obj τ).IsAdmissible :=
    isAdmissible_comp_continuousMulEquiv _ (leviPointsEquiv D.p' D.l' D.hp' D.hl') hJ
  have hd := D.unramifiedPieceDisplacement_mem_nonnegCone_and_ne_zero pres O.levi_comp
    hG R ψ hψ a' (Additive.ofMul g) hg hz
  have hQ : D.temperedPieceRealPartOffset ha a' (Additive.ofMul g) ψ θ ∈ opp.nonnegCone :=
    D.normalizedRealPart_sub_unramifiedPieceRealPart_mem_nonnegCone ha ha' (Additive.ofMul g) hg
      opp (relativeRootNegation k G hG opp.data.T opp.data.i opp.isCompatible.maximalSplit)
      σ ψ hσ hJ' θ hθ
  have hP := pres.neg_mem_nonnegCone_of_opposite opp hG O.levi_comp hpoints hQ
  have hne := pres.add_ne_zero_of_mem_nonnegCone hP hd.1 hd.2
  by_contra! h
  have he := (normalizedRealPart_eq_of_norm_eq ha.isCentralSplitTorus.1.1 θ χ h).trans hχ
  apply hne
  dsimp only [GeometricLemmaIntersectionDatum.temperedPieceRealPartOffset,
    GeometricLemmaIntersectionDatum.unramifiedPieceDisplacement]
  rw [he]
  abel

end Langlands.Endoscopy.CoTempered.MainDiagram.Support
