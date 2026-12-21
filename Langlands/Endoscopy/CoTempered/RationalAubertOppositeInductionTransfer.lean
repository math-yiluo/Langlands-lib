import Langlands.Endoscopy.CoTempered.RationalAubertAction
import Langlands.Endoscopy.CoTempered.AubertInductionTransfer
import Langlands.Representation.Aubert.General.RationalAubertOppositeInduction
import Langlands.Representation.Aubert.General.OperatorTransport

/-! # Aubert duality and opposite parabolic induction in a rational realization -/

noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
universe u v

namespace Langlands.Endoscopy.CoTempered
open GroupScheme Langlands.Endoscopy.Classification Aubert.General
  Aubert.General.RationalPointFamily
open scoped CategoryTheory.MonObj

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : Type u} [Group G] [TopologicalSpace G]

namespace RationalRealization

/-- A parabolic subgroup `P = M ⋉ U` of the concrete group `G` together with an opposite
parabolic `P̄ = M ⋉ Ū` with the same Levi factor, matched by the chart equivalence with
the standard parabolic `P_K = M_K ⋉ U_K` of a set `K` of simple roots and with the
opposite parabolic and unipotent subgroup of a standard cocharacter `ζ` of `K`. -/
structure OppositeParabolicData (D : RationalRealization F G) where
  K : Finset D.chart.Roots
  ζ : cocharacterLattice D.chart.T
  standard : IsStandardCocharacter D.chart.i D.chart.ν (rootSet D.chart.i D.chart.ν K) ζ
  P : Subgroup G
  M : Subgroup G
  U : Subgroup G
  oppositeP : Subgroup G
  oppositeU : Subgroup G
  decomp : IsSemidirectDecomposition P M U
  closed : IsClosed (U : Set G)
  oppositeDecomp : IsSemidirectDecomposition oppositeP M oppositeU
  oppositeClosed : IsClosed (oppositeU : Set G)
  pointP : ∀ y, y ∈ parabolic D.chart.i D.chart.ν K ↔ D.equiv y ∈ P
  pointM : ∀ y, y ∈ levi D.chart.i D.chart.ν K ↔ D.equiv y ∈ M
  pointU : ∀ y, y ∈ unipotent D.chart.i D.chart.ν K ↔ D.equiv y ∈ U
  pointOppositeP : ∀ y, y ∈ oppositeParabolic D.chart.i ζ ↔ D.equiv y ∈ oppositeP
  pointOppositeU : ∀ y, y ∈ oppositeUnipotent D.chart.i ζ ↔ D.equiv y ∈ oppositeU

namespace OppositeParabolicData

variable {D : RationalRealization F G} (R : OppositeParabolicData D)

/-- The chart identification of the standard Levi subgroup `M_K` with `M`. -/
abbrev leviEquiv : levi D.chart.i D.chart.ν R.K ≃ₜ* R.M :=
  GroupTransport.subgroupEquiv D.equiv R.pointM

/-- The simple roots of the standard Levi scheme `M_K` with respect to the same torus and
cocharacter. -/
abbrev LeviRoots :=
  aubertRoots (aubertLeviScheme_isConnectedReductive D.chart.reductive D.chart.i D.chart.ν
    D.chart.maximal D.chart.generic R.K) (leviAubertTorus D.chart.reductive D.chart.i D.chart.ν R.K)
    D.chart.ν

theorem mem_P_iff (x : G) :
    x ∈ R.P ↔ D.equiv.symm x ∈ parabolic D.chart.i D.chart.ν R.K := by
  rw [R.pointP, D.equiv.apply_symm_apply]

theorem mem_M_iff (x : G) :
    x ∈ R.M ↔ D.equiv.symm x ∈ levi D.chart.i D.chart.ν R.K := by
  rw [R.pointM, D.equiv.apply_symm_apply]

theorem mem_U_iff (x : G) :
    x ∈ R.U ↔ D.equiv.symm x ∈ unipotent D.chart.i D.chart.ν R.K := by
  rw [R.pointU, D.equiv.apply_symm_apply]

theorem mem_oppositeP_iff (x : G) :
    x ∈ R.oppositeP ↔ D.equiv.symm x ∈ oppositeParabolic D.chart.i R.ζ := by
  rw [R.pointOppositeP, D.equiv.apply_symm_apply]

theorem mem_oppositeU_iff (x : G) :
    x ∈ R.oppositeU ↔ D.equiv.symm x ∈ oppositeUnipotent D.chart.i R.ζ := by
  rw [R.pointOppositeU, D.equiv.apply_symm_apply]

section Functors

variable [LinearOrder R.LeviRoots]

/-- The connected Aubert functor of the Levi factor `M`: pull back to the standard Levi
`M_K` of the chart, apply the Aubert functor of `M_K`, and pull back along the inverse. -/
def leviAubertFunctor :
    SmoothRep.{0,u,max (u+1) v} ℂ R.M ⥤ SmoothRep.{0,u,max (u+1) v} ℂ R.M :=
  SmoothRep.pullbackFunctor R.leviEquiv ⋙
    rationalLeviAubertFunctor.{u,v} D.chart.reductive D.chart.i D.chart.ν D.chart.maximal
      D.chart.generic R.K ⋙
    SmoothRep.pullbackFunctor R.leviEquiv.symm

theorem leviAubertFunctor_preservesFiniteLength :
    SmoothRep.PreservesFiniteLength R.leviAubertFunctor.{u,v} := by
  intro X hX
  exact SmoothRep.pullbackFunctor_preservesFiniteLength R.leviEquiv.symm _
    (rationalLeviAubertFunctor_preservesFiniteLength.{u,v} D.chart.reductive D.chart.i D.chart.ν
      D.chart.maximal D.chart.generic R.K _
      (SmoothRep.pullbackFunctor_preservesFiniteLength R.leviEquiv X hX))

end Functors

section Induction

variable [LocallyCompactSpace G] [NonarchimedeanGroup G]

/-- Normalized parabolic induction from `P = M ⋉ U` to `G`. -/
abbrev inductionFunctor :
    SmoothRep.{0,u,max (u+1) v} ℂ R.M ⥤ SmoothRep.{0,u,max (u+1) v} ℂ G :=
  normalizedInductionFunctor.{u, max (u+1) v} R.decomp R.closed

/-- Normalized parabolic induction from the opposite parabolic `P̄ = M ⋉ Ū` to `G`. -/
abbrev oppositeInductionFunctor :
    SmoothRep.{0,u,max (u+1) v} ℂ R.M ⥤ SmoothRep.{0,u,max (u+1) v} ℂ G :=
  normalizedInductionFunctor.{u, max (u+1) v} R.oppositeDecomp R.oppositeClosed

/-- Induction from `P` matches induction from the standard parabolic `P_K` across the
chart. -/
def inductionChartIso :
    canonicalStandardInductionFunctor.{u, max (u+1) v} D.chart.reductive D.chart.i D.chart.ν
        D.chart.maximal D.chart.generic R.K ⋙ SmoothRep.pullbackFunctor D.equiv.symm ≅
      SmoothRep.pullbackFunctor R.leviEquiv.symm ⋙ R.inductionFunctor.{u,v} :=
  GroupTransport.inductionIso
    (isSemidirectDecomposition_of_standardCocharacterStatement D.chart.i D.chart.ν
      standardCocharacter D.chart.reductive D.chart.maximal D.chart.generic R.K)
    R.decomp D.equiv.symm R.mem_P_iff R.mem_M_iff R.mem_U_iff
    (canonicalStandardUnipotent_isClosed D.chart.reductive D.chart.i D.chart.ν D.chart.maximal
      D.chart.generic R.K) R.closed

/-- Induction from `P̄` matches induction from the opposite parabolic of `ζ` across the
chart. -/
def oppositeInductionChartIso :
    canonicalOppositeInductionFunctor.{u, max (u+1) v} D.chart.reductive D.chart.i D.chart.ν
        D.chart.maximal D.chart.generic R.K R.ζ R.standard ⋙
          SmoothRep.pullbackFunctor D.equiv.symm ≅
      SmoothRep.pullbackFunctor R.leviEquiv.symm ⋙ R.oppositeInductionFunctor.{u,v} :=
  GroupTransport.inductionIso
    (opposite_isSemidirectDecomposition D.chart.i D.chart.ν standardCocharacter
      D.chart.reductive D.chart.maximal D.chart.generic R.K R.ζ R.standard)
    R.oppositeDecomp D.equiv.symm R.mem_oppositeP_iff R.mem_M_iff R.mem_oppositeU_iff
    (isClosed_oppositeUnipotent_localField D.chart.i R.ζ) R.oppositeClosed

theorem induction_preservesFiniteLength :
    SmoothRep.PreservesFiniteLength R.inductionFunctor.{u,v} :=
  GroupTransport.inductionPreservesFiniteLength_transport
    (isSemidirectDecomposition_of_standardCocharacterStatement D.chart.i D.chart.ν
      standardCocharacter D.chart.reductive D.chart.maximal D.chart.generic R.K)
    R.decomp D.equiv.symm R.mem_P_iff R.mem_M_iff R.mem_U_iff
    (canonicalStandardUnipotent_isClosed D.chart.reductive D.chart.i D.chart.ν D.chart.maximal
      D.chart.generic R.K) R.closed
    (canonicalStandardInduction_preservesFiniteLength D.chart.reductive D.chart.i D.chart.ν
      D.chart.maximal D.chart.generic R.K)

theorem oppositeInduction_preservesFiniteLength :
    SmoothRep.PreservesFiniteLength R.oppositeInductionFunctor.{u,v} :=
  GroupTransport.inductionPreservesFiniteLength_transport
    (opposite_isSemidirectDecomposition D.chart.i D.chart.ν standardCocharacter
      D.chart.reductive D.chart.maximal D.chart.generic R.K R.ζ R.standard)
    R.oppositeDecomp D.equiv.symm R.mem_oppositeP_iff R.mem_M_iff R.mem_oppositeU_iff
    (isClosed_oppositeUnipotent_localField D.chart.i R.ζ) R.oppositeClosed
    (canonicalOppositeInduction_preservesFiniteLength D.chart.reductive D.chart.i D.chart.ν
      D.chart.maximal D.chart.generic R.K R.ζ R.standard)

variable [LinearOrder R.LeviRoots]

/-- The chart form of Theorem B.2.3(5), at the standard parabolic `P_K` and the opposite
parabolic of `ζ`. -/
def chartOppositeInductionIso (h : RationalAubertOppositeInductionStatement.{u,v}) :
    (SmoothRep.finiteLengthProperty.{u, max (u+1) v} (levi D.chart.i D.chart.ν R.K)).ι ⋙
        canonicalStandardInductionFunctor.{u, max (u+1) v} D.chart.reductive D.chart.i D.chart.ν
          D.chart.maximal D.chart.generic R.K ⋙ D.chart.aubertFunctor.{u,v} ≅
      (SmoothRep.finiteLengthProperty.{u, max (u+1) v} (levi D.chart.i D.chart.ν R.K)).ι ⋙
        rationalLeviAubertFunctor.{u,v} D.chart.reductive D.chart.i D.chart.ν D.chart.maximal
          D.chart.generic R.K ⋙
        canonicalOppositeInductionFunctor.{u, max (u+1) v} D.chart.reductive D.chart.i D.chart.ν
          D.chart.maximal D.chart.generic R.K R.ζ R.standard :=
  (h F D.chart.G D.chart.reductive D.chart.T D.chart.i D.chart.ν D.chart.maximal
    D.chart.generic R.K R.ζ R.standard).some

/-- The chart form transported to `G` on the representations of `M` whose pullback to
`M_K` has finite length. -/
def transportedOppositeInductionIso (h : RationalAubertOppositeInductionStatement.{u,v}) :=
  transportInductionIso (SmoothRep.pullbackEquivalence.{u, u, max (u+1) v} D.equiv).symm
    (SmoothRep.pullbackEquivalence.{u, u, max (u+1) v} R.leviEquiv).symm
    (SmoothRep.finiteLengthProperty.{u, max (u+1) v} (levi D.chart.i D.chart.ν R.K))
    R.inductionChartIso R.oppositeInductionChartIso (R.chartOppositeInductionIso h)

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] [LinearOrder R.LeviRoots] in
/-- A finite-length representation of `M` pulls back to a finite-length representation of
`M_K`. -/
abbrev toTransported :
    (SmoothRep.finiteLengthProperty.{u, max (u+1) v} R.M).FullSubcategory ⥤
      (transportProperty (SmoothRep.pullbackEquivalence.{u, u, max (u+1) v} R.leviEquiv).symm
        (SmoothRep.finiteLengthProperty.{u, max (u+1) v}
          (levi D.chart.i D.chart.ν R.K))).FullSubcategory :=
  (transportProperty (SmoothRep.pullbackEquivalence.{u, u, max (u+1) v} R.leviEquiv).symm
      (SmoothRep.finiteLengthProperty.{u, max (u+1) v} (levi D.chart.i D.chart.ν R.K))).lift
    (SmoothRep.finiteLengthProperty.{u, max (u+1) v} R.M).ι
    (fun X => SmoothRep.pullbackFunctor_preservesFiniteLength R.leviEquiv X.obj X.property)

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] [LinearOrder R.LeviRoots] in
theorem toTransported_comp_ι :
    R.toTransported.{u,v} ⋙
        (transportProperty (SmoothRep.pullbackEquivalence.{u, u, max (u+1) v} R.leviEquiv).symm
          (SmoothRep.finiteLengthProperty.{u, max (u+1) v}
            (levi D.chart.i D.chart.ν R.K))).ι =
      (SmoothRep.finiteLengthProperty.{u, max (u+1) v} R.M).ι :=
  rfl

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
theorem aubertFunctor_eq_transport :
    D.aubertFunctor.{u,v} =
      (SmoothRep.pullbackEquivalence.{u, u, max (u+1) v} D.equiv).symm.inverse ⋙
        D.chart.aubertFunctor.{u,v} ⋙
        (SmoothRep.pullbackEquivalence.{u, u, max (u+1) v} D.equiv).symm.functor :=
  rfl

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
theorem leviAubertFunctor_eq_transport :
    R.leviAubertFunctor.{u,v} =
      (SmoothRep.pullbackEquivalence.{u, u, max (u+1) v} R.leviEquiv).symm.inverse ⋙
        rationalLeviAubertFunctor.{u,v} D.chart.reductive D.chart.i D.chart.ν D.chart.maximal
          D.chart.generic R.K ⋙
        (SmoothRep.pullbackEquivalence.{u, u, max (u+1) v} R.leviEquiv).symm.functor :=
  rfl

/-- Theorem B.2.3(5) in a rational realization: for a finite-length representation `σ`
of `M`, the Aubert dual of the normalized induction of `σ` from `P` is naturally
isomorphic to the normalized induction from `P̄` of the Aubert dual of `σ`, given the
chart statement `RationalAubertOppositeInductionStatement`. -/
def oppositeInductionIso (h : RationalAubertOppositeInductionStatement.{u,v}) :
    (SmoothRep.finiteLengthProperty.{u, max (u+1) v} R.M).ι ⋙ R.inductionFunctor.{u,v} ⋙
        D.aubertFunctor.{u,v} ≅
      (SmoothRep.finiteLengthProperty.{u, max (u+1) v} R.M).ι ⋙ R.leviAubertFunctor.{u,v} ⋙
        R.oppositeInductionFunctor.{u,v} :=
  eqToIso (by rw [aubertFunctor_eq_transport, ← R.toTransported_comp_ι, Functor.assoc]) ≪≫
    Functor.isoWhiskerLeft R.toTransported (R.transportedOppositeInductionIso h) ≪≫
    eqToIso (by
      rw [R.leviAubertFunctor_eq_transport, ← R.toTransported_comp_ι]
      simp only [Functor.assoc])

omit [LinearOrder R.LeviRoots] in
/-- Normalized induction from `P` between the full finite-length categories. -/
abbrev inductionAction :=
  SmoothRep.finiteLengthAction R.inductionFunctor.{u,v} R.induction_preservesFiniteLength

omit [LinearOrder R.LeviRoots] in
/-- Normalized induction from `P̄` between the full finite-length categories. -/
abbrev oppositeInductionAction :=
  SmoothRep.finiteLengthAction R.oppositeInductionFunctor.{u,v}
    R.oppositeInduction_preservesFiniteLength

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
/-- The Aubert functor of `M` on its full finite-length category. -/
abbrev leviAubertAction :=
  SmoothRep.finiteLengthAction R.leviAubertFunctor.{u,v} R.leviAubertFunctor_preservesFiniteLength

/-- Theorem B.2.3(5) in a rational realization, on the full finite-length categories,
given the chart statement `RationalAubertOppositeInductionStatement`. -/
def oppositeInductionActionIso (h : RationalAubertOppositeInductionStatement.{u,v}) :
    R.inductionAction.{u,v} ⋙ D.aubertAction.{u,v} ≅
      R.leviAubertAction.{u,v} ⋙ R.oppositeInductionAction.{u,v} :=
  liftInductionIso (SmoothRep.finiteLengthProperty.{u, max (u+1) v} G)
    (SmoothRep.finiteLengthProperty.{u, max (u+1) v} R.M)
    D.aubertFunctor_preservesFiniteLength R.leviAubertFunctor_preservesFiniteLength
    R.induction_preservesFiniteLength R.oppositeInduction_preservesFiniteLength
    (R.oppositeInductionIso h)

/-- The compatibility with maps of inducing representations (the condition `dualE` of
`AubertPiece`): read through the components of `oppositeInductionActionIso`, the Aubert
dual of the map induced from `P` by `f` is the map induced from `P̄` by the Aubert dual
of `f`. -/
theorem dualMap_oppositeInductionActionIso (h : RationalAubertOppositeInductionStatement.{u,v})
    {X Y : (SmoothRep.finiteLengthProperty.{u, max (u+1) v} R.M).FullSubcategory}
    (f : X ⟶ Y) :
    dualMap D.aubertAction.{u,v} ((R.oppositeInductionActionIso h).app X)
        ((R.oppositeInductionActionIso h).app Y) (R.inductionAction.{u,v}.map f) =
      R.oppositeInductionAction.{u,v}.map (R.leviAubertAction.{u,v}.map f) :=
  dualMap_inductionIso (R.oppositeInductionActionIso h) f

end Induction


end OppositeParabolicData

end RationalRealization

end Langlands.Endoscopy.CoTempered
