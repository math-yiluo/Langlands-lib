import Langlands.Shimura.PEL.HarrisTaylorCMOrdinaryAmbient
import Langlands.Shimura.PEL.HarrisTaylorCMOrdinaryPresheaf
import Langlands.Shimura.PEL.HarrisTaylorCMQuadrupledRepresentative
import Langlands.Shimura.PEL.HarrisCMPrincipalActionTransport
import Langlands.AbelianScheme.PolarizedFiniteLevel.CubicFieldEmbeddingProof
import Langlands.AbelianScheme.PolarizedFiniteLevel.GeometricPointRigidity

/-! # Principal normalized classes from the ordinary marked action functor -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme
open Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.Picard HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.FiniteEtale
open Langlands.GroupScheme.Tate (Index)

private theorem intertwines_comp {S : Scheme.{0}} {B₁ B₂ B₃ : AbelianScheme S}
    {r₁ : B₁ ⟶ B₁} {r₂ : B₂ ⟶ B₂} {r₃ : B₃ ⟶ B₃}
    {i : B₁ ⟶ B₂} {j : B₂ ⟶ B₃} (hi : r₁ ≫ i = i ≫ r₂) (hj : r₂ ≫ j = j ≫ r₃) :
    r₁ ≫ i ≫ j = (i ≫ j) ≫ r₃ := by
  rw [← Category.assoc r₁, hi, Category.assoc i r₂, hj, Category.assoc]

private theorem intertwines_inv {S : Scheme.{0}} {B₁ B₂ : AbelianScheme S}
    {r₁ : B₁ ⟶ B₁} {r₂ : B₂ ⟶ B₂} (i : B₁ ≅ B₂) (hi : r₁ ≫ i.hom = i.hom ≫ r₂) :
    r₂ ≫ i.inv = i.inv ≫ r₁ := by
  apply (cancel_mono i.hom).mp
  rw [Category.assoc r₂, i.inv_hom_id, Category.comp_id,
    Category.assoc i.inv, hi, i.inv_hom_id_assoc]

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
    (P : Prerequisites.{0}) (compatibility : RelativeFiniteWeilTransitionStatement.{0})
    (h : Global.RationalProfiniteIntegerAdeleComparison) (htor : TorsionFiniteEtaleStatement.{0})
    (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})

local notation "g" => Module.finrank ℚ E * n ^ 2
local notation "Bases" => AdmissibleCMBaseCategory D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality

variable {d : ℕ} (m : Index (fun _ => True)) (hdpos : 0 < d) (hm : 3 ≤ m.val)
    (M : OrdinaryCMFieldModuliRepresentation F P (Module.finrank ℚ E * n ^ 2) d m.val hdpos hm)
    (Z : AdmissibleCMBaseCategory D C P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability P.square P.universality)

local notation "a" => M.universalDatum
local notation "p" => M.scheme.hom
local notation "markingFunctor" => (harrisOrdinaryMarkedActionSubfunctor D C P p m a
  compatibility h dualityNaturality).toFunctor
local notation "testOf" u:max =>
  (⟨Over.mk (Over.Hom.left u), inferInstanceAs (IsLocallyNoetherian Z.obj.left)⟩ :
    ObjectProperty.FullSubcategory (fun T : Over M.scheme.left => IsLocallyNoetherian T.left))

/-- Over a connected test, choose the classifying map to ordinary moduli
together with a literal compatible marked order action on its pullback. -/
abbrev PrincipalOrdinaryMarkedData :=
  Σ u : Z.obj ⟶ M.scheme, (markingFunctor).obj (op (testOf u))

local notation "MarkedData" => PrincipalOrdinaryMarkedData D C P compatibility h dualityNaturality
  m hdpos hm M Z

variable (s : HarrisGeometricPoint Z.obj.left) {U : HarrisLevel D}
    (hU : ((hodgeLevelFunctor D C).obj U).toSubgroup = harrisIntegralAdeleCongruence D C m.val)
    (hStab : ((hodgeLevelFunctor D C).obj U).toSubgroup ≤ harrisIntegralAdeleStabilizer D C)
    (hd : HarrisPrimitiveOrdinaryDegreeUniform D C P compatibility h d)

local notation "O" => D.harrisHodgePELIntegralOrder C
local notation "NRep" =>
  TateNormalizedCMRepresentative D C P Z compatibility h s.hom s.finiteFibers htor U
local notation "Classes" =>
  TateNormalizedCMOrdinaryIsoClass D C P compatibility h htor Z s U hStab
local notation "classOf" =>
  tateNormalizedCMOrdinaryClassOf D C P compatibility h htor Z s U hStab
local notation "classEq" =>
  tateNormalizedCMOrdinaryClassOf_eq_iff D C P compatibility h htor Z s U hStab
local notation "finiteDatum" => tateNormalizedCMPrincipalFiniteDatum D C P Z compatibility h htor
  s m hU hd
local notation "isoIff" => tateNormalizedCMPrincipalFiniteDatum_isomorphic_iff D C P Z
  compatibility h htor s m hU hd

/-- Reconstruct a principal normalized representative from the actual
ordinary classifying map and its compatible marked action. -/
def principalOrdinaryMarkedRepresentative (x : MarkedData) : NRep :=
  principalRepresentativeOfOrdinaryAction D C P compatibility h htor p m a Z x.1.left
    (Over.w x.1) s x.2.val.val.down x.2.val.property x.2.property hU

local notation "representative" => principalOrdinaryMarkedRepresentative D C P compatibility h
  htor dualityNaturality m hdpos hm M Z s hU
local notation "comparison" x:max => principalRepresentativeOfOrdinaryAction_datumIso D C P
  compatibility h htor p m a Z (x).1.left (Over.w (x).1) s (x).2.val.val.down
  (x).2.val.property (x).2.property hU hd hdpos
local notation "comparisonIntertwines" x:max z:max =>
  principalRepresentativeOfOrdinaryAction_datumIso_intertwines D C P compatibility h htor
    p m a Z (x).1.left (Over.w (x).1) s (x).2.val.val.down (x).2.val.property
    (x).2.property hU hd hdpos z

/-- Pass the reconstructed representative to its original ordinary class. -/
def principalOrdinaryMarkedClass (x : MarkedData) : Classes :=
  classOf (representative x)

local notation "toClass" => principalOrdinaryMarkedClass D C P compatibility h htor
  dualityNaturality m hdpos hm M Z s hU hStab
local notation "testZ" =>
  (⟨Z.obj, Z.property.locallyNoetherian⟩ :
    ObjectProperty.FullSubcategory (fun T : Over (Spec (.of F)) => IsLocallyNoetherian T.left))

include hd in
private theorem principalOrdinaryMarkedClass_injective
    (hLarge : (cubicProjectiveDimension g d + 1) * (6 ^ g * d * Nat.factorial g) < m.val) :
    Function.Injective toClass := by
  let := auxiliaryStarRing D C
  intro x y hxy
  change classOf (representative x) = classOf (representative y) at hxy
  obtain ⟨e, he⟩ := (isoIff (representative x) (representative y)).mp
    ((classEq (representative x) (representative y)).mp hxy)
  let e' := (comparison x).symm.trans (e.trans (comparison y))
  have huv : x.1 = y.1 := congrArg ULift.down
    ((M.represents.app (op testZ)).toEquiv.injective
      ((OrdinaryCMFieldModuliRepresentation.represents_hom_apply F P g d m.val hdpos hm
        M testZ x.1).trans ((Datum.classOf_eq e').trans
          (OrdinaryCMFieldModuliRepresentation.represents_hom_apply F P g d m.val hdpos hm
            M testZ y.1).symm)))
  rcases x with ⟨u, r⟩
  rcases y with ⟨v, t⟩
  change u = v at huv
  subst v
  let x : MarkedData := ⟨u, r⟩
  let y : MarkedData := ⟨u, t⟩
  let f : PolarizedIso ((a).pullback u.left) ((a).pullback u.left) :=
    (comparison x).symm.trans (e.trans (comparison y))
  have hg : 0 < g := Nat.mul_pos Module.finrank_pos
    (pow_pos (lt_trans Nat.zero_lt_one D.rank_gt_one) 2)
  have hf := f.eq_refl_of_cubicFieldEmbedding cubicFieldEmbedding hg hdpos hLarge
    (Z.property.torsionUnits m)
  apply congrArg (Sigma.mk u)
  apply Subtype.ext
  apply Subtype.ext
  apply ULift.ext
  apply RingHom.ext
  intro z
  apply CategoryTheory.End.ext
  have hz := intertwines_comp
    (intertwines_inv (comparison x).abelianIso (comparisonIntertwines x z))
    (intertwines_comp (he z) (comparisonIntertwines y z))
  change (r.val.val.down z).asHom ≫ f.abelianIso.hom =
    f.abelianIso.hom ≫ (t.val.val.down z).asHom at hz
  rw [hf] at hz
  change (r.val.val.down z).asHom ≫ 𝟙 ((baseChange u.left).obj (a).abelian) =
    𝟙 ((baseChange u.left).obj (a).abelian) ≫ (t.val.val.down z).asHom at hz
  exact (Category.comp_id (r.val.val.down z).asHom).symm.trans
    (hz.trans (Category.id_comp (t.val.val.down z).asHom))

include hd in
private theorem principalOrdinaryMarkedClass_surjective : Function.Surjective toClass := by
  let := auxiliaryStarRing D C
  intro q
  refine Quotient.inductionOn q ?_
  intro x
  let y := tateNormalizedCMQuadrupledRepresentative D C P Z compatibility h htor s hStab x
  have hxy : classOf x = classOf y := (classEq x y).mpr
    (tateNormalizedCMQuadrupledRepresentative_ordinaryRelated D C P Z
      compatibility h htor s hStab x)
  have hy := tateNormalizedCMQuadrupledRepresentative_degree D C P Z
    compatibility h htor s hd hStab x
  let u : Z.obj ⟶ M.scheme := (M.represents.inv.app (op testZ) (finiteDatum y).classOf).down
  have hu : (finiteDatum y).classOf = ((a).pullback u.left).classOf := by
    rw [← OrdinaryCMFieldModuliRepresentation.represents_hom_apply F P g d m.val hdpos hm
      M testZ u]
    exact ((M.represents.app (op testZ)).toEquiv.apply_symm_apply _).symm
  obtain ⟨e⟩ : Nonempty (PolarizedIso (finiteDatum y) ((a).pullback u.left)) := Quotient.exact hu
  let r := principalTransportedOrderAction D C P compatibility h htor m a Z u.left s hU hd y e
  let hr := principalTransportedOrderAction_condition D C P compatibility h htor p m a Z
    u.left (Over.w u) s hU hd hdpos y e hy
  let hs := principalTransportedOrderAction_marked D C P compatibility h htor p m a Z
    u.left (Over.w u) s hU hd hdpos y e hy
  let v : MarkedData := ⟨u, ⟨⟨ULift.up r, hr⟩, hs⟩⟩
  refine ⟨v, ?_⟩
  change classOf (representative v) = classOf x
  apply Eq.trans _ hxy.symm
  apply (classEq (representative v) y).mpr
  apply (isoIff (representative v) y).mpr
  refine ⟨(comparison v).trans e.symm, fun z => ?_⟩
  exact intertwines_comp (comparisonIntertwines v z) (intertwines_inv e.abelianIso
    (principalTransportedOrderAction_intertwines D C P compatibility h htor m a Z u.left
      s hU hd y e z))

include hd in
/-- At a sufficiently large principal level, the actual compatible marked
actions on ordinary pullbacks classify the original normalized classes. -/
def principalOrdinaryMarkedClassEquiv
    (hLarge : (cubicProjectiveDimension g d + 1) * (6 ^ g * d * Nat.factorial g) < m.val) :
    MarkedData ≃ Classes :=
  Equiv.ofBijective toClass
    ⟨principalOrdinaryMarkedClass_injective D C P compatibility h htor dualityNaturality
      m hdpos hm M Z s hU hStab hd hLarge,
      principalOrdinaryMarkedClass_surjective D C P compatibility h htor dualityNaturality
        m hdpos hm M Z s hU hStab hd⟩

local notation "DataAt" Z₀:max => PrincipalOrdinaryMarkedData D C P compatibility h
  dualityNaturality m hdpos hm M Z₀
local notation "mkAt" Z₀:max b:max => principalOrdinaryMarkedRepresentative D C P compatibility h
  htor dualityNaturality m hdpos hm M Z₀ b hU
local notation "classAt" Z₀:max b:max => principalOrdinaryMarkedClass D C P compatibility h
  htor dualityNaturality m hdpos hm M Z₀ b hU hStab
local notation "datumAt" Z₀:max b:max => tateNormalizedCMPrincipalFiniteDatum D C P Z₀
  compatibility h htor b m hU hd
local notation "cmpAt" Z₀:max b:max x:max => principalRepresentativeOfOrdinaryAction_datumIso
  D C P compatibility h htor p m a Z₀ (x).1.left (Over.w (x).1) b
  (x).2.val.val.down (x).2.val.property (x).2.property hU hd hdpos
local notation "cmpActionAt" Z₀:max b:max x:max z:max =>
  principalRepresentativeOfOrdinaryAction_datumIso_intertwines D C P compatibility h htor
    p m a Z₀ (x).1.left (Over.w (x).1) b (x).2.val.val.down (x).2.val.property
    (x).2.property hU hd hdpos z

section Point

variable (t : HarrisGeometricPoint Z.obj.left)
    (path : fiberFunctor s.hom s.finiteFibers ≅ fiberFunctor t.hom t.finiteFibers)

include hd in
/-- The original point transport takes the reconstructed class to the class
reconstructed from the same ordinary map and order action at the new point. -/
theorem principalOrdinaryMarkedClass_pointMap (x : MarkedData) :
    tateNormalizedCMOrdinaryClassPointMap D C P compatibility h htor Z s t path U hStab
      (toClass x) = (classAt Z t) x := by
  let := auxiliaryStarRing D C
  let v := (mkAt Z s) x
  let w := (mkAt Z t) x
  let v' := tateNormalizedCMRepresentativePointMap D C P Z compatibility h htor path U v
  change tateNormalizedCMOrdinaryClassOf D C P compatibility h htor Z t U hStab v' =
    tateNormalizedCMOrdinaryClassOf D C P compatibility h htor Z t U hStab w
  apply (tateNormalizedCMOrdinaryClassOf_eq_iff D C P compatibility h htor
    Z t U hStab v' w).mpr
  apply (tateNormalizedCMPrincipalFiniteDatum_isomorphic_iff D C P Z compatibility h htor
    t m hU hd v' w).mpr
  let i := tateNormalizedCMPrincipalFiniteDatumPointIso D C P Z
    compatibility h htor s m hU hd t path v
  let j := cmpAt Z s x
  let k := cmpAt Z t x
  refine ⟨i.trans (j.trans k.symm), fun z => ?_⟩
  have hi : (v'.restriction.action z).asHom ≫ i.abelianIso.hom =
      i.abelianIso.hom ≫ (v.restriction.action z).asHom :=
    (Category.comp_id (v.restriction.action z).asHom).trans
      (Category.id_comp (v.restriction.action z).asHom).symm
  exact intertwines_comp hi (intertwines_comp (cmpActionAt Z s x z)
    (intertwines_inv k.abelianIso (cmpActionAt Z t x z)))

end Point

section Pullback

variable {X Y : AdmissibleCMBaseCategory D C P.preservation P.composition
    P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality}
    (f : Y ⟶ X)

local notation "rTest" Z₀:max u:max =>
  (⟨Over.mk (Over.Hom.left u), inferInstanceAs (IsLocallyNoetherian (Z₀).obj.left)⟩ :
    ObjectProperty.FullSubcategory (fun T : Over M.scheme.left => IsLocallyNoetherian T.left))

/-- The actual morphism of relative ordinary tests over the universal family. -/
def principalOrdinaryMarkedTestHom (u : X.obj ⟶ M.scheme) :
    rTest Y (f.hom ≫ u) ⟶ rTest X u :=
  ObjectProperty.homMk (Over.homMk f.hom.left rfl)

/-- Precompose the ordinary classifying map and restrict the given order
action along the same actual morphism of bases. -/
def principalOrdinaryMarkedDataPullback (x : DataAt X) : DataAt Y :=
  ⟨f.hom ≫ x.1, (markingFunctor).map (principalOrdinaryMarkedTestHom D C P m hdpos hm M f x.1).op x.2⟩

local notation "restrictData" => principalOrdinaryMarkedDataPullback D C P compatibility h
  dualityNaturality m hdpos hm M f

variable (t : HarrisGeometricPoint Y.obj.left)

local notation "push" => t.comp f.hom.left

include hd in
/-- Reconstruction commutes with the original normalized pullback on
ordinary classes, along every morphism of connected admissible tests. -/
theorem principalOrdinaryMarkedClass_pullback (x : DataAt X) :
    tateNormalizedCMOrdinaryClassBaseChange D C P compatibility h htor dualityNaturality
      P.polarizationBaseChange f t U hStab ((classAt X push) x) =
      (classAt Y t) (restrictData x) := by
  let := auxiliaryStarRing D C
  let b := f.hom.left
  let y := restrictData x
  let v := (mkAt X push) x
  let w := (mkAt Y t) y
  let v' := tateNormalizedCMRepresentativeBaseChange D C P dualityNaturality
    P.polarizationBaseChange compatibility h htor f t U v
  change tateNormalizedCMOrdinaryClassOf D C P compatibility h htor Y t U hStab v' =
    tateNormalizedCMOrdinaryClassOf D C P compatibility h htor Y t U hStab w
  apply (tateNormalizedCMOrdinaryClassOf_eq_iff D C P compatibility h htor
    Y t U hStab v' w).mpr
  apply (tateNormalizedCMPrincipalFiniteDatum_isomorphic_iff D C P Y compatibility h htor
    t m hU hd v' w).mpr
  let i := tateNormalizedCMPrincipalFiniteDatumPullbackIso D C P compatibility h htor
    m hU hd dualityNaturality P.polarizationBaseChange f t v
  let j := (cmpAt X push x).pullback b
  let k := (a).pullbackCompIso x.1.left b
  let l := cmpAt Y t y
  refine ⟨i.trans (j.trans (k.symm.trans l.symm)), fun z => ?_⟩
  let u := (x.2.val.val.down z).asHom
  let r := (y.2.val.val.down z).asHom
  let vMap := (baseChange b).map (v.restriction.action z).asHom
  let uMap := (baseChange b).map u
  have hId := tateNormalizedCMPrincipalFiniteDatumPullbackIso_hom D C P compatibility h htor
    m hU hd dualityNaturality P.polarizationBaseChange f t v
  have hi : (v'.restriction.action z).asHom ≫ i.abelianIso.hom = i.abelianIso.hom ≫ vMap := by
    change vMap ≫ i.abelianIso.hom = i.abelianIso.hom ≫ vMap
    exact congrArg (fun e => vMap ≫ e) hId |>.trans
      ((Category.comp_id vMap).trans ((Category.id_comp vMap).symm.trans
        (congrArg (fun e => e ≫ vMap) hId.symm)))
  have hj : vMap ≫ j.abelianIso.hom = j.abelianIso.hom ≫ uMap := by
    have eq := congrArg ((baseChange b).map) (cmpActionAt X push x z)
    rw [Functor.map_comp, Functor.map_comp] at eq
    exact eq
  let fRel := (principalOrdinaryMarkedTestHom D C P m hdpos hm M f x.1).hom
  let eRel := relativeBaseChangeComparisonIso (a).abelian fRel
  have heRel : eRel.hom = k.abelianIso.hom :=
    relativeBaseChangeComparisonIso_hom_eq_pullbackCompIso (T := Over.mk x.1.left) P m a b
  have hRestr : r ≫ eRel.hom = eRel.hom ≫ uMap :=
    relativeEndRestrict_comparison_intertwines (a).abelian fRel (x.2.val.val.down z)
  have hk : r ≫ k.abelianIso.hom = k.abelianIso.hom ≫ uMap :=
    (congrArg (fun e => r ≫ e) heRel.symm).trans
      (hRestr.trans (congrArg (fun e => e ≫ uMap) heRel))
  exact intertwines_comp hi (intertwines_comp hj (intertwines_comp
    (intertwines_inv k.abelianIso hk) (intertwines_inv l.abelianIso (cmpActionAt Y t y z))))

end Pullback

local notation "FamilyAt" Z₀:max => TateNormalizedCMOrdinaryGeometricFamily D C P
  compatibility h htor Z₀ U hStab

include hd in
/-- A compatible marked action gives the original compatible family at all
geometric points of its connected admissible test. -/
def principalOrdinaryMarkedFamily (x : MarkedData) : FamilyAt Z :=
  ⟨fun t => (classAt Z t) x, fun s t =>
    principalOrdinaryMarkedClass_pointMap D C P compatibility h htor dualityNaturality
      m hdpos hm M Z s hU hStab hd t
        (Classical.choice (geometricPathExists s.hom t.hom s.finiteFibers t.finiteFibers)) x⟩

local notation "familyAt" Z₀:max => principalOrdinaryMarkedFamily D C P compatibility h htor
  dualityNaturality m hdpos hm M Z₀ hU hStab hd

include hd in
/-- At large principal level the original compatible families on every
connected test are classified by the ordinary maps with marked action. -/
def principalOrdinaryMarkedFamilyEquiv
    (hLarge : (cubicProjectiveDimension g d + 1) * (6 ^ g * d * Nat.factorial g) < m.val) :
    MarkedData ≃ FamilyAt Z := by
  let s := Classical.arbitrary (HarrisGeometricPoint Z.obj.left)
  let e := principalOrdinaryMarkedClassEquiv D C P compatibility h htor dualityNaturality
    m hdpos hm M Z s hU hStab hd hLarge
  apply Equiv.ofBijective (familyAt Z)
  constructor
  · intro x y hxy
    exact e.injective (congrArg (fun q : FamilyAt Z => q.val s) hxy)
  · intro q
    let x := e.symm (q.val s)
    have hx : ((familyAt Z) x).val s = q.val s := e.apply_symm_apply _
    refine ⟨x, Subtype.ext (funext (fun t => ?_))⟩
    exact (((familyAt Z) x).property s t).symm.trans
      ((congrArg (tateNormalizedCMOrdinaryGeometricComparison D C P compatibility h htor
        Z s t U hStab) hx).trans (q.property s t))

include hd in
/-- The classification of compatible families commutes with the actual
pullback on connected admissible schemes. -/
theorem principalOrdinaryMarkedFamily_pullback
    {X Y : AdmissibleCMBaseCategory D C P.preservation P.composition
      P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality}
    (f : Y ⟶ X) (x : DataAt X) :
    tateNormalizedCMOrdinaryFamilyPullback D C P dualityNaturality P.polarizationBaseChange
      compatibility h htor f U hStab ((familyAt X) x) =
      (familyAt Y) (principalOrdinaryMarkedDataPullback D C P compatibility h dualityNaturality
        m hdpos hm M f x) := by
  apply Subtype.ext
  funext t
  exact principalOrdinaryMarkedClass_pullback D C P compatibility h htor dualityNaturality
    m hdpos hm M hU hStab hd f t x

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
