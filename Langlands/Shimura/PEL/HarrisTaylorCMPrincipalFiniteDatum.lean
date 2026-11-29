import Langlands.Shimura.PEL.HarrisTaylorCMPrimitiveRepresentative
import Langlands.Shimura.PEL.HarrisIntegralPrincipalFullLevelNaturality
import Langlands.Shimura.PEL.HarrisPrincipalMarkingActionIso
import Langlands.Shimura.PEL.HarrisTaylorCMTateBaseChange
import Langlands.Shimura.PEL.HarrisTaylorCMTateGeometricFamilies
import Langlands.Shimura.PEL.HarrisPrimitiveOrdinaryDegree
import Langlands.AbelianScheme.PolarizedFiniteLevel.PrimitivePolarizationBaseChange
import Langlands.AbelianScheme.PolarizedFiniteLevel.PullbackCoherence

/-! # Ordinary polarized finite data at an original principal Harris level -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme
open Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.FiniteEtale
open HarrisPolarizedWeilLevel
open Langlands.GroupScheme
open Langlands.GroupScheme.Tate (Index)

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [IsScalarTower ℚ E F]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  (P : Prerequisites.{0})
  (Z : AdmissibleCMBaseCategory D C P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability P.square P.universality)
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  (htor : TorsionFiniteEtaleStatement.{0})
  (a : HarrisGeometricPoint Z.obj.left)

local notation "NRep" =>
  TateNormalizedCMRepresentative D C P Z compatibility h a.hom a.finiteFibers htor
local notation "gH" => Module.finrank ℚ E * n ^ 2
local notation:max "BOf" x:max =>
  letI := auxiliaryStarRing D C
  (x).data.1.actionObj.abelianScheme
local notation:max "WOf" x:max =>
  letI := auxiliaryStarRing D C
  PolarizedWeilLevel.PolarizedAction.dualWitness P (x).data.1
local notation:max "primitive" x:max =>
  tateNormalizedCMPrimitiveRepresentative D C P Z compatibility h a.hom a.finiteFibers htor x

variable {U : HarrisLevel D} (m : Index (fun _ => True))
  (hU : ((hodgeLevelFunctor D C).obj U).toSubgroup = harrisIntegralAdeleCongruence D C m.val)
  {d : ℕ} (hd : HarrisPrimitiveOrdinaryDegreeUniform D C P compatibility h d)

local notation "marking" x:max =>
  letI := auxiliaryStarRing D C
  harrisPrincipalFullLevelEquiv D C h P compatibility a.hom a.finiteFibers htor
    Z.property.torsionUnits (x).data.1 m ((hodgeLevelFunctor D C).obj U) hU
    ⟨(x).data.2, (x).normalized⟩

/-- The actual ordinary polarized datum on the normalized representative, using
the quadrupled primitive polarization and the corresponding ordered marking. -/
def tateNormalizedCMPrincipalFiniteDatum (x : NRep U) : Datum P Z.obj.left gH d m.val := by
  let := auxiliaryStarRing D C
  let := harrisCMGeometricPoint_charZero D C P Z a
  let eta := Classical.choose x.normalized
  have heta := (Classical.choose_spec x.normalized).1
  let mu := primitive x
  exact {
    abelian := BOf x
    dimension := x.condition.2
    dualWitness := WOf x
    polarization := (4 : ℕ) • mu.val
    polarized := primitivePolarization_four_isPolarization D C P x.data.1 mu.val mu.property
    degree := hd Z.obj.left a.Ω a.hom Z.property.torsionUnits x.data.1 eta heta mu.val mu.property
    level := (marking x).val }

local notation "finiteDatum" => tateNormalizedCMPrincipalFiniteDatum D C P Z
  compatibility h htor a m hU hd

omit [IsCMField F] in
/-- The ordered sections of the ordinary datum admit the original normalized
geometric lift. -/
theorem tateNormalizedCMPrincipalFiniteDatum_marking (x : NRep U) :
    letI := auxiliaryStarRing D C
    HarrisPrincipalFullLevelCondition D C h P compatibility a.hom x.data.1 m
      (finiteDatum x).level :=
  (marking x).property

section Inverse

local notation "PObj" =>
  PositivePolarizedAction D C P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability P.square P.universality
    (S := Z.obj.left)
local notation "orderRestriction" X:max =>
  letI := auxiliaryStarRing D C
  PolarizedWeilLevel.IntegralActionRestriction P.preservation P.composition
    P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square
    P.universality (D.harrisHodgePELIntegralOrder C) X
local notation "validMarkings" X:max =>
  letI := auxiliaryStarRing D C
  {v : FullLevel (X).actionObj.abelianScheme gH m.val //
    HarrisPrincipalFullLevelCondition D C h P compatibility a.hom X m v}
local notation "markingEquiv" X:max =>
  harrisPrincipalFullLevelEquiv D C h P compatibility a.hom a.finiteFibers htor
    Z.property.torsionUnits X m ((hodgeLevelFunctor D C).obj U) hU

/-- A compatible ordered marking on a faithful polarized action with the
specified determinant and integral restriction gives an original normalized
representative on the same family. -/
def tateNormalizedCMPrincipalRepresentativeOfMarking (X : PObj)
    (hc : letI := auxiliaryStarRing D C
      D.HarrisTaylorCMDeterminantDimensionCondition C Z.obj.hom X.actionObj.abelianScheme
        X.actionObj.action)
    (i : orderRestriction X) (v : validMarkings X) : NRep U := by
  let := auxiliaryStarRing D C
  let z := (markingEquiv X).symm v
  exact { data := ⟨X, z.val⟩, condition := hc, restriction := i, normalized := z.property }

omit [IsCMField F] in
/-- The ordered marking of the reconstructed representative is the literal
input marking. -/
theorem tateNormalizedCMPrincipalFiniteDatum_ofMarking_level (X : PObj)
    (hc : letI := auxiliaryStarRing D C
      D.HarrisTaylorCMDeterminantDimensionCondition C Z.obj.hom X.actionObj.abelianScheme
        X.actionObj.action)
    (i : orderRestriction X) (v : validMarkings X) :
    (finiteDatum (tateNormalizedCMPrincipalRepresentativeOfMarking
      D C P Z compatibility h htor a m hU X hc i v)).level = v.val := by
  let := auxiliaryStarRing D C
  exact congrArg Subtype.val ((markingEquiv X).apply_symm_apply v)

end Inverse

section Isomorphism

local notation "Af" => Global.FiniteAdeles ℚ
local notation "Vf" => Af ⊗[ℚ] A
local notation "PAll" => (fun _ : ℕ => True)
local notation "T" => Over.mk a.hom
local notation "K" => (hodgeLevelFunctor D C).obj U
local notation:max "POf" x:max =>
  letI := auxiliaryStarRing D C
  (x).data.1
local notation:max "Frame" x:max =>
  letI := auxiliaryStarRing D C
  Tate.WeilAdelicFrame P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability (POf x).hasDual
    (POf x).geometry (POf x).inversePoincare (POf x).evaluation compatibility (POf x).polarization
    h (POf x).actionObj.action A (D.harrisHodgePELForm C) a.hom
local notation "normalized" => HarrisIntegralFrameCondition D C P compatibility h a.hom
local notation "red" => harrisIntegralFrameReduction D C P compatibility h a.hom
local notation "source" => harrisPrincipalSourceCoordinates D C h m

local notation "O" => D.harrisHodgePELIntegralOrder C
local notation "OrdinaryRelated" =>
  TateNormalizedCMOrdinaryRelated D C P Z compatibility h a.hom a.finiteFibers htor
local notation "ordinaryIso" =>
  tateNormalizedCMOrdinaryRationalIso D C P Z compatibility h a.hom a.finiteFibers htor
local notation "ordinaryMultiple" =>
  tateNormalizedCMOrdinary_multiple_iff D C P Z compatibility h a.hom a.finiteFibers htor
local notation "Equivariant" x:max y:max g:max =>
  letI := auxiliaryStarRing D C
  ∀ r : O, ((x).restriction.action r).asHom ≫ (g).hom =
    (g).hom ≫ ((y).restriction.action r).asHom
local notation "IntegralMultiple" x:max y:max q:max g:max =>
  letI := auxiliaryStarRing D C
  Nonempty (Rationalization.IntegralMultipleData
    (DualWitness.transportMap P g (WOf x) (WOf y) (POf y).polarization)
    (POf x).polarization (q : ℚ))
local notation "rightAction" x:max =>
  letI := auxiliaryStarRing D C
  Tate.weilAdelicFrameRightAction P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability (POf x).hasDual (POf x).geometry
    (POf x).inversePoincare (POf x).evaluation compatibility (POf x).polarization h
    (POf x).actionObj.action A (D.harrisHodgePELForm C) a.hom
local notation "levelTransport" =>
  PolarizedWeilLevel.levelIso P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability P.square P.universality
    compatibility h A (D.harrisHodgePELForm C) a.hom a.finiteFibers htor Z.property.torsionUnits
    Z.property.pairAdditivity
local notation "frameTransport" x:max y:max q:max e:max he:max =>
  Tate.weilAdelicFrameIsogeny P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability
    (POf x).hasDual (POf y).hasDual (POf x).geometry (POf y).geometry
    (POf x).inversePoincare (POf x).evaluation (POf y).inversePoincare (POf y).evaluation
    (Z.property.pairAdditivity (POf x) (POf y)) (POf x).polarization (POf y).polarization
    compatibility rationalWeilFunctoriality h (POf x).actionObj.action (POf y).actionObj.action
    A (D.harrisHodgePELForm C) a.hom q (RationalAlgebraAction.underlyingIso e)
    (RationalAlgebraAction.intertwines (e).hom) he

set_option maxHeartbeats 4000000 in
omit [IsCMField F] [IsScalarTower ℚ E F] in
private theorem transportedLevel_frame
    (x y : NRep U) (q : ℚˣ) (g : BOf x ≅ BOf y)
    (hg : Equivariant x y g) (hpol : IntegralMultiple x y q g)
    (eta : Frame x) (hn : normalized (POf x) eta)
    (hEta : letI := rightAction x
      RightOrbit.mk (K).toSubgroup eta = x.data.2.val) :
    letI := auxiliaryStarRing D C
    letI := rightAction y
    ∃ xi : Frame y, normalized (POf y) xi ∧
      (∀ v : Vf, xi.val v = AbelianScheme.Tate.rationalMap T PAll g.hom (eta.val v)) ∧
      RightOrbit.mk (K).toSubgroup xi =
        (levelTransport (POf x) (POf y) K q (ordinaryIso x y g hg)
          ((ordinaryMultiple x y q g hg).mpr hpol) x.data.2).val := by
  let := auxiliaryStarRing D C
  let := rightAction x
  let := rightAction y
  let e := ordinaryIso x y g hg
  let he := (ordinaryMultiple x y q g hg).mpr hpol
  let transportFrame := frameTransport x y q e he
  let xi := transportFrame eta
  have hmap (v : Vf) : xi.val v = AbelianScheme.Tate.rationalMap T PAll g.hom (eta.val v) := by
    change Tate.rationalHomMap T PAll (Rationalization.ofHom g.hom) (eta.val v) = _
    rw [Tate.rationalHomMap_ofHom]
  have hn' := (harrisIntegralFrameCondition_iff_of_tateMap D C P (POf x) (POf y) g
    compatibility h a.hom eta xi hmap).mp hn
  have hright := Tate.weilAdelicFrameIsogeny_right P.preservation P.composition
      P.unitCoherence P.associativity P.comparison P.symmetry P.stability
      (POf x).hasDual (POf y).hasDual (POf x).geometry (POf y).geometry
      (POf x).inversePoincare (POf x).evaluation (POf y).inversePoincare (POf y).evaluation
      (Z.property.pairAdditivity (POf x) (POf y)) (POf x).polarization (POf y).polarization
      compatibility rationalWeilFunctoriality h (POf x).actionObj.action (POf y).actionObj.action
      A (D.harrisHodgePELForm C) a.hom q (RationalAlgebraAction.underlyingIso e)
      (RationalAlgebraAction.intertwines e.hom) he
  refine ⟨xi, hn', hmap, ?_⟩
  change RightOrbit.mk (K).toSubgroup xi =
    RightOrbit.map (K).toSubgroup transportFrame hright x.data.2.val
  exact congrArg (RightOrbit.map (K).toSubgroup transportFrame hright) hEta

set_option maxHeartbeats 4000000 in
omit [IsCMField F] in
private theorem principalFiniteDatum_sections_of_transport
    (x y : NRep U) (q : ℚˣ) (g : BOf x ≅ BOf y)
    (hg : Equivariant x y g) (hpol : IntegralMultiple x y q g)
    (hlev : letI := auxiliaryStarRing D C
      levelTransport (POf x) (POf y) K q (ordinaryIso x y g hg)
        ((ordinaryMultiple x y q g hg).mpr hpol) x.data.2 = y.data.2) :
    ∀ j, levelIsoLinear g (Over.mk (𝟙 Z.obj.left)) m.val
      ((finiteDatum x).level.sections j) = (finiteDatum y).level.sections j := by
  let := auxiliaryStarRing D C
  let := rightAction x
  let := rightAction y
  obtain ⟨eta, hn, hEta⟩ := x.normalized
  obtain ⟨xi, hn', hmap, hTransport⟩ :=
    transportedLevel_frame D C P Z compatibility h htor a x y q g hg hpol eta hn hEta
  have hXi := hTransport.trans (congrArg Subtype.val hlev)
  have hcoordX (v : Fin (2 * gH) → ZMod m.val) :
      (finiteDatum x).level.fibreCoordinates a.Ω a.hom v = red (POf x) m eta hn (source v) :=
    harrisIntegralOrderedFullLevel_fibreCoordinates D C h P compatibility a.hom a.finiteFibers
      htor Z.property.torsionUnits (POf x) m K hU.le x.data.2 x.normalized eta hn hEta v
  have hcoordY (v : Fin (2 * gH) → ZMod m.val) :
      (finiteDatum y).level.fibreCoordinates a.Ω a.hom v = red (POf y) m xi hn' (source v) :=
    harrisIntegralOrderedFullLevel_fibreCoordinates D C h P compatibility a.hom a.finiteFibers
      htor Z.property.torsionUnits (POf y) m K hU.le y.data.2 y.normalized xi hn' hXi v
  intro j
  let eval := harrisIntegralGlobalTorsionEquiv D C P a.hom a.finiteFibers htor
    Z.property.torsionUnits (POf y) m
  apply eval.injective
  apply Subtype.ext
  change fibreTuple (mapTuple g.hom (finiteDatum x).level.sections) a.hom j =
    fibreTuple (finiteDatum y).level.sections a.hom j
  rw [fibreTuple_map, ← FullLevel.fibreCoordinates_single, ← FullLevel.fibreCoordinates_single]
  let v : Fin (2 * gH) → ZMod m.val := Pi.single j 1
  change levelIsoLinear g T m.val ((finiteDatum x).level.fibreCoordinates a.Ω a.hom v) =
    (finiteDatum y).level.fibreCoordinates a.Ω a.hom v
  exact (congrArg (levelIsoLinear g T m.val) (hcoordX v)).trans
    ((harrisIntegralFrameReduction_apply_iso D C P (POf x) (POf y) g compatibility h
      a.hom m eta xi hn hn' hmap (source v)).trans (hcoordY v).symm)

omit [IsCMField F] [IsScalarTower ℚ E F] in
private theorem transportedLevel_normalized
    (x y : NRep U) (q : ℚˣ) (g : BOf x ≅ BOf y)
    (hg : Equivariant x y g) (hpol : IntegralMultiple x y q g) :
    letI := auxiliaryStarRing D C
    HarrisIntegralLevelCondition D C P compatibility h a.hom a.finiteFibers
      htor Z.property.torsionUnits (POf y) K
      (levelTransport (POf x) (POf y) K q (ordinaryIso x y g hg)
        ((ordinaryMultiple x y q g hg).mpr hpol) x.data.2) := by
  let := auxiliaryStarRing D C
  obtain ⟨eta, hn, hEta⟩ := x.normalized
  obtain ⟨xi, hn', _, hXi⟩ :=
    transportedLevel_frame D C P Z compatibility h htor a x y q g hg hpol eta hn hEta
  exact ⟨xi, hn', hXi⟩

set_option maxHeartbeats 4000000 in
omit [IsCMField F] in
/-- The ordinary relation at the original principal level is equivalent to an
actual marked polarized isomorphism with the original integral equivariance. -/
theorem tateNormalizedCMPrincipalFiniteDatum_isomorphic_iff (x y : NRep U) :
    letI := auxiliaryStarRing D C
    OrdinaryRelated x y ↔
      ∃ e : PolarizedIso (finiteDatum x) (finiteDatum y), Equivariant x y e.abelianIso := by
  let := auxiliaryStarRing D C
  constructor
  · rintro ⟨q, g, hg, hpol, hlev⟩
    have hs := principalFiniteDatum_sections_of_transport D C P Z compatibility h htor a
      m hU hd x y q g hg hpol hlev
    refine ⟨{ abelianIso := g, polarization_eq := ?_, level_eq := hs }, hg⟩
    obtain ⟨hp⟩ := hpol
    change (4 : ℕ) • (primitive x).val =
      DualWitness.transportMap P g (WOf x) (WOf y) ((4 : ℕ) • (primitive y).val)
    rw [DualWitness.transportMap_nsmul, tateNormalizedCMPrimitiveRepresentative_transport D C P
      Z compatibility h a.hom a.finiteFibers htor x y g (q : ℚ) hp]
  · rintro ⟨i, hg⟩
    let g := i.abelianIso
    have hp := i.polarization_eq
    change (4 : ℕ) • (primitive x).val =
      DualWitness.transportMap P g (WOf x) (WOf y) ((4 : ℕ) • (primitive y).val) at hp
    rw [DualWitness.transportMap_nsmul] at hp
    have hmu := (Tate.hom_nsmul_injective Z.property.torsionUnits (by decide : 0 < (4 : ℕ)) hp).symm
    obtain ⟨q, hpol⟩ := tateNormalizedCMPrimitiveRepresentative_originalMultiple D C P Z
      compatibility h a.hom a.finiteFibers htor x y g hmu
    let z := levelTransport (POf x) (POf y) K q (ordinaryIso x y g hg)
      ((ordinaryMultiple x y q g hg).mpr hpol) x.data.2
    let y' : NRep U :=
      { data := ⟨y.data.1, z⟩
        condition := y.condition
        restriction := y.restriction
        «normalized» := transportedLevel_normalized D C P Z compatibility h htor a
          x y q g hg hpol }
    have hs := principalFiniteDatum_sections_of_transport D C P Z compatibility h htor a
      m hU hd x y' q g hg hpol rfl
    have hsections : (finiteDatum y').level.sections = (finiteDatum y).level.sections :=
      funext (fun j => (hs j).symm.trans (i.level_eq j))
    have hl : (finiteDatum y').level = (finiteDatum y).level := by
      generalize (finiteDatum y').level = u at hsections ⊢
      generalize (finiteDatum y).level = v at hsections ⊢
      cases u
      cases v
      cases hsections
      rfl
    have hm : marking y' = marking y := Subtype.ext hl
    have hz := (harrisPrincipalFullLevelEquiv D C h P compatibility a.hom a.finiteFibers htor
      Z.property.torsionUnits (POf y) m K hU).injective hm
    exact ⟨q, g, hg, hpol, congrArg Subtype.val hz⟩

end Isomorphism

omit [IsCMField F] in
/-- When the original polarization already has the uniform square degree,
the ordinary construction retains that literal polarization. -/
theorem tateNormalizedCMPrincipalFiniteDatum_polarization_eq (x : NRep U) (hdpos : 0 < d)
    (hdeg : letI := auxiliaryStarRing D C
      HasDegreeSquare x.data.1.polarization d) :
    letI := auxiliaryStarRing D C
    (finiteDatum x).polarization = x.data.1.polarization := by
  let := auxiliaryStarRing D C
  let := harrisCMGeometricPoint_charZero D C P Z a
  have hg : 0 < gH := Nat.mul_pos Module.finrank_pos
    (pow_pos (lt_trans Nat.zero_lt_one D.rank_gt_one) 2)
  exact harrisQuadrupledPrimitive_eq_of_squareDegree D C P a.hom x.data.1
    (primitive x).val (primitive x).property hg hdpos x.condition.2 hdeg (finiteDatum x).degree

section Point

variable (b : HarrisGeometricPoint Z.obj.left)
    (path : fiberFunctor a.hom a.finiteFibers ≅ fiberFunctor b.hom b.finiteFibers)

local notation "moved" x:max =>
  tateNormalizedCMRepresentativePointMap D C P Z compatibility h htor path U x
local notation "datumMoved" x:max =>
  tateNormalizedCMPrincipalFiniteDatum D C P Z compatibility h htor b m hU hd (moved x)

/-- Changing the geometric presentation leaves the actual marked
ordinary datum unchanged up to the identity on the abelian scheme. -/
def tateNormalizedCMPrincipalFiniteDatumPointIso (x : NRep U) :
    PolarizedIso (datumMoved x) (finiteDatum x) := by
  let := auxiliaryStarRing D C
  let y := moved x
  let mu := tateNormalizedCMPrimitiveRepresentative D C P Z compatibility h
    b.hom b.finiteFibers htor y
  have hmu : mu.val = (primitive x).val :=
    harrisPrimitivePolarization_unique D C P a.hom Z.property.torsionUnits htor
      x.data.1 mu.property (primitive x).property
  have hp : (datumMoved x).polarization = (finiteDatum x).polarization :=
    congrArg (fun v => (4 : ℕ) • v) hmu
  have hl : (datumMoved x).level = (finiteDatum x).level :=
    harrisPrincipalFullLevelEquiv_point D C P compatibility h htor Z.property.torsionUnits
      x.data.1 path m ((hodgeLevelFunctor D C).obj U) hU ⟨x.data.2, x.normalized⟩
  exact
    { abelianIso := Iso.refl _
      polarization_eq := hp.trans (PolarizedIso.refl (finiteDatum x)).polarization_eq
      level_eq := fun j =>
        ((PolarizedIso.refl (datumMoved x)).level_eq j).trans
          (congrArg (fun v => v.sections j) hl) }

end Point

section Pullback

variable (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})
  {X Y : AdmissibleCMBaseCategory D C P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability P.square P.universality}
  (f : Y ⟶ X) (t : HarrisGeometricPoint Y.obj.left)

local notation "xPoint" => t.comp f.hom.left
local notation:max "NRepAt" Z₀:max a₀:max =>
  TateNormalizedCMRepresentative D C P Z₀ compatibility h (a₀).hom (a₀).finiteFibers htor
local notation "prAt" Z₀:max a₀:max x:max =>
  tateNormalizedCMPrimitiveRepresentative D C P Z₀ compatibility h (a₀).hom (a₀).finiteFibers htor x
local notation "pulledRep" x:max =>
  tateNormalizedCMRepresentativeBaseChange D C P dualityNaturality polarizationStability
    compatibility h htor f t U x
local notation "datumAt" Z₀:max a₀:max x:max =>
  tateNormalizedCMPrincipalFiniteDatum D C P Z₀ compatibility h htor a₀ m hU hd x

omit [IsCMField F] [IsScalarTower ℚ E F] in
private theorem primitiveRepresentative_baseChange (x : NRepAt X xPoint U) :
    (prAt Y t (pulledRep x)).val =
      (WOf x).pullbackMap P f.hom.left (WOf (pulledRep x)) (prAt X xPoint x).val := by
  let := auxiliaryStarRing D C
  let y := pulledRep x
  let V : DualWitness ((AbelianScheme.baseChange f.hom.left).obj (BOf x)) := WOf y
  let mu := (WOf x).pullbackPrimitiveRepresentative P f.hom.left htor
    X.property.torsionUnits Y.property.torsionUnits t.hom V x.data.1.polarization
    (prAt X xPoint x)
  exact harrisPrimitivePolarization_unique D C P t.hom Y.property.torsionUnits htor
    y.data.1 (prAt Y t y).property mu.property

/-- The ordinary finite datum of the actual normalized pullback is polarized
isomorphic to the ordinary pullback via the identity of the changed abelian
scheme. -/
def tateNormalizedCMPrincipalFiniteDatumPullbackIso (x : NRepAt X xPoint U) :
    PolarizedIso (datumAt Y t (pulledRep x)) ((datumAt X xPoint x).pullback f.hom.left) := by
  let := auxiliaryStarRing D C
  let b := f.hom.left
  let y := pulledRep x
  let V : DualWitness ((AbelianScheme.baseChange b).obj (BOf x)) := WOf y
  let original := datumAt X xPoint x
  let fresh := datumAt Y t y
  let changed := original.pullbackWith b V
  have hp : fresh.polarization = changed.polarization := by
    change (4 : ℕ) • (prAt Y t y).val =
      (WOf x).pullbackMap P b V ((4 : ℕ) • (prAt X xPoint x).val)
    rw [primitiveRepresentative_baseChange D C P compatibility h htor
      dualityNaturality polarizationStability f t x]
    unfold DualWitness.pullbackMap
    rw [Functor.map_nsmul, Preadditive.nsmul_comp]
  have hl : fresh.level = changed.level := by
    let W := unpointedPullbackDualData D C P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability P.square P.universality f x.data.1
    let frameExists := level_nonempty_adelicFrame D C P.preservation P.composition
      P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square
      P.universality b compatibility h t.hom (xPoint).finiteFibers htor
      X.property.torsionUnits x.data.1 U x.data.2
    exact harrisPrincipalFullLevelEquiv_baseChange D C P compatibility h
      dualityNaturality polarizationStability b t.hom t.finiteFibers (xPoint).finiteFibers
      htor X.property.torsionUnits Y.property.torsionUnits x.data.1 W frameExists
      m ((hodgeLevelFunctor D C).obj U) hU ⟨x.data.2, x.normalized⟩
  let e : PolarizedIso fresh changed :=
    { abelianIso := Iso.refl _
      polarization_eq := by
        change fresh.polarization = 𝟙 _ ≫ changed.polarization ≫ V.map P V (𝟙 _)
        rw [Category.id_comp, DualWitness.map_id]
        exact hp.trans (Category.comp_id changed.polarization).symm
      level_eq := fun j =>
        ((PolarizedIso.refl fresh).level_eq j).trans (congrArg (fun v => v.sections j) hl) }
  exact e.trans (original.pullbackWithIso b V (original.dualWitness.pullback P b))

omit [IsCMField F] in
/-- The comparison between the ordinary data on the normalized pullback has
the identity underlying homomorphism. -/
theorem tateNormalizedCMPrincipalFiniteDatumPullbackIso_hom (x : NRepAt X xPoint U) :
    (tateNormalizedCMPrincipalFiniteDatumPullbackIso D C P compatibility h htor
      m hU hd dualityNaturality polarizationStability f t x).abelianIso.hom =
      𝟙 ((AbelianScheme.baseChange f.hom.left).obj (BOf x)) := by
  change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
  exact Category.comp_id _

end Pullback

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
