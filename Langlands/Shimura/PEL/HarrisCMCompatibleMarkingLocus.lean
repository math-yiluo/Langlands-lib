import Langlands.Shimura.PEL.HarrisCMOrdinaryMarkedAction
import Langlands.Shimura.PEL.HarrisIntegralCMClosedActionLocus
import Langlands.AlgebraicGeometry.LocallyNoetherianComponentSchemes

/-! # Compatible markings of ordinary Harris actions -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Filter TopologicalSpace
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisPolarizedWeilLevel.CompatibleMarkingLocus

open NumberField _root_.Algebra Langlands.AbelianScheme
open Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard
open Langlands.GroupScheme.Cartier
open Langlands.GroupScheme.Tate (Index)
open HarrisTaylorCMWeilLevel (HarrisGeometricPoint)

variable {E F A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field F] [NumberField F] [IsTotallyComplex F]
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
    (h : Global.RationalProfiniteIntegerAdeleComparison)
    {S : Scheme.{0}} [IsLocallyNoetherian S] (p : S ⟶ Spec (.of F))
    {d : ℕ} (m : Index (fun _ => True))
    (a : Datum P S (Module.finrank ℚ E * n ^ 2) d m.val)
    (E₀ : Over S) [IsSeparated E₀.hom] [LocallyOfFiniteType E₀.hom]
    (eE : (locallyNoetherianTestInclusion S).op ⋙
        relativeHomFunctor a.abelian.toCommGroupScheme a.abelian.toCommGroupScheme ⋙
          forget AddCommGrpCat.{0} ≅ (locallyNoetherianTestInclusion S).op ⋙ yoneda.obj E₀)

local notation "basisO" => D.harrisHodgePELIntegralBasis C
local notation "O" => D.harrisHodgePELIntegralOrder C
local notation "W" => a.dualWitness
local notation "lam" => a.polarization

local notation "Z" => harrisIntegralCMClosedActionLocus D C P p a.abelian W lam E₀ eE
local notation "Tests" => ObjectProperty.FullSubcategory
  (fun T : Over S => IsLocallyNoetherian T.left)

private noncomputable abbrev classify (T : Tests) (f : T.obj ⟶ Z) :=
  harrisIntegralCMClosedActionLocusFullHomEquiv D C P p a.abelian W lam E₀ eE T f

omit [IsScalarTower ℚ E F] in
private theorem classify_comp {T T' : Tests} (f : T'.obj ⟶ T.obj) (k : T.obj ⟶ Z) :
    (classify D C P p m a E₀ eE T' (f ≫ k)).val =
      (relativeEndRestrict a.abelian f).comp (classify D C P p m a E₀ eE T k).val := by
  let incl := harrisIntegralCMClosedActionLocusInclusion D C P p a.abelian W lam E₀ eE
  let act := relativeIntegralActionUniversal a.abelian basisO E₀ eE
  let h₁ := harrisIntegralCMClosedActionLocusFullHomEquiv_apply
    D C P p a.abelian W lam E₀ eE T' (f ≫ k)
  let h₂ := harrisIntegralCMClosedActionLocusFullHomEquiv_apply
    D C P p a.abelian W lam E₀ eE T k
  refine h₁.trans (Eq.trans ?_ (congrArg (fun u => (relativeEndRestrict a.abelian f).comp u)
    h₂.symm))
  apply RingHom.ext
  intro z
  apply CategoryTheory.End.ext
  change restrict a.abelian.toCommGroupScheme a.abelian.toCommGroupScheme ((f ≫ k) ≫ incl)
    (act z).asHom = _
  rw [Category.assoc]
  exact restrict_comp a.abelian.toCommGroupScheme a.abelian.toCommGroupScheme f
    (k ≫ incl) (act z).asHom

section GeometricMarking

variable {K : Type} [Field K] (s : Spec (.of K) ⟶ S)

private abbrev fieldTest : Tests :=
  ⟨Over.mk s, inferInstanceAs (IsLocallyNoetherian (Spec (CommRingCat.of K)))⟩

local notation "TK" => fieldTest s

private local instance : QuasiSeparatedSpace (Over.mk s).left :=
  inferInstanceAs (QuasiSeparatedSpace (Spec (CommRingCat.of K)))

private noncomputable abbrev classifiedAction (f : Over.mk s ⟶ Z) :=
  classify D C P p m a E₀ eE TK f

/-- At a geometric test, the actual pulled-back marking admits a normalized
lift for the order action classified by the given map. -/
def GeometricMarkingCompatible [IsAlgClosed K] (f : Over.mk s ⟶ Z) : Prop :=
  let α := classifiedAction D C P p m a E₀ eE s f
  harrisOrdinaryJointMarkingCompatible D C P p m a (Over.mk s)
    ⟨IsLocalRing.closedPoint K⟩ α.val α.property compatibility h (K := K) (𝟙 _)

variable (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})

include dualityNaturality in
private theorem geometricMarkingCompatible_comp_iff [IsAlgClosed K]
    (T : Tests) (nonempty : Nonempty T.obj.left) (k : T.obj ⟶ Z)
    (f : Over.mk s ⟶ T.obj) :
    GeometricMarkingCompatible D C P compatibility h p m a E₀ eE s (f ≫ k) ↔
      letI : IsLocallyNoetherian T.obj.left := T.property
      let α := classify D C P p m a E₀ eE T k
      harrisOrdinaryJointMarkingCompatible D C P p m a T.obj nonempty α.val α.property
        compatibility h (K := K) f.left := by
  let : IsLocallyNoetherian T.obj.left := T.property
  let α := classify D C P p m a E₀ eE T k
  let β : {v : O →+* CategoryTheory.End ((AbelianScheme.baseChange s).obj a.abelian) //
    harrisIntegralCMFullActionCondition D C P p a.abelian W lam (Over.mk s) v} :=
    ⟨(relativeEndRestrict a.abelian f).comp α.val,
      harrisIntegralCMFullActionCondition_restrict D C P p a.abelian W lam f α.val α.property⟩
  let Marking (v : {v : O →+* CategoryTheory.End ((AbelianScheme.baseChange s).obj a.abelian) //
    harrisIntegralCMFullActionCondition D C P p a.abelian W lam (Over.mk s) v}) : Prop :=
    harrisOrdinaryJointMarkingCompatible D C P p m a (Over.mk s)
      ⟨IsLocalRing.closedPoint K⟩ v.val v.property compatibility h (K := K) (𝟙 _)
  have hβ : classifiedAction D C P p m a E₀ eE s (f ≫ k) = β :=
    Subtype.ext (classify_comp D C P p m a E₀ eE (T' := TK) f k)
  change Marking (classifiedAction D C P p m a E₀ eE s (f ≫ k)) ↔ _
  rw [hβ]
  have hh := harrisOrdinaryJointMarkingCompatible_restrict D C P p m a
    nonempty ⟨IsLocalRing.closedPoint K⟩ f dualityNaturality compatibility h
    α.val α.property (K := K) (𝟙 _)
  simpa only [Marking, Category.id_comp] using hh

end GeometricMarking

section Clopen

local notation "openOf" U:max => (show (Z).left.Opens from (U).toOpens)

/-- The actual open subscheme of the joint action scheme cut out by the
specified clopen subset. -/
def clopenChart (U : Clopens (Z).left) : Over S :=
  Over.mk ((openOf U).ι ≫ (Z).hom)

local notation "chart" U:max => clopenChart D C P p m a E₀ eE U

/-- The inclusion of this clopen subscheme over the ordinary base. -/
def clopenInclusion (U : Clopens (Z).left) : chart U ⟶ Z := Over.homMk (openOf U).ι rfl

local notation "ιU" U:max => clopenInclusion D C P p m a E₀ eE U

instance clopenChart_locallyOfFiniteType (U : Clopens (Z).left) :
    LocallyOfFiniteType (chart U).hom := by
  change LocallyOfFiniteType ((openOf U).ι ≫ (Z).hom)
  infer_instance

instance clopenChart_isLocallyNoetherian (U : Clopens (Z).left) :
    IsLocallyNoetherian (chart U).left :=
  LocallyOfFiniteType.isLocallyNoetherian (chart U).hom

private def geomLift {K : Type} [Field K] {T : Over S}
    (j : Spec (.of K) ⟶ T.left) : Over.mk (j ≫ T.hom) ⟶ T :=
  Over.homMk j rfl

end Clopen

section CompatibleLocus

private abbrev componentTest (c : _root_.ConnectedComponents (Z).left) : Tests :=
  ⟨Over.mk (componentι (Z).left c ≫ (Z).hom),
    inferInstanceAs (IsLocallyNoetherian (componentScheme (Z).left c))⟩

private def componentInclusion (c : _root_.ConnectedComponents (Z).left) :
    (componentTest D C P p m a E₀ eE c).obj ⟶ Z :=
  Over.homMk (componentι (Z).left c) rfl

private def componentMarkingCompatible (c : _root_.ConnectedComponents (Z).left) : Prop :=
  let T := componentTest D C P p m a E₀ eE c
  let α := classify D C P p m a E₀ eE T (componentInclusion D C P p m a E₀ eE c)
  ∀ s : HarrisGeometricPoint (componentScheme (Z).left c),
    harrisOrdinaryJointMarkingCompatible D C P p m a T.obj
      (inferInstanceAs (Nonempty (componentScheme (Z).left c))) α.val α.property
      compatibility h (K := s.Ω) s.hom

private theorem componentCondition_isOpen (X : Scheme.{0}) [IsLocallyNoetherian X]
    (condition : _root_.ConnectedComponents X → Prop) :
    IsOpen {x : X | condition (_root_.ConnectedComponents.mk x)} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  let U := componentOpen X (_root_.ConnectedComponents.mk x)
  have hmem : x ∈ U := rfl
  refine mem_of_superset (U.isOpen.mem_nhds hmem) ?_
  intro y hy
  change condition (_root_.ConnectedComponents.mk y)
  rw [(mem_componentOpen _ _).mp hy]
  exact hx

/-- The clopen union of connected components on which the universal action
and the pulled-back ordinary marking are compatible. -/
def compatibleMarkingLocus : Clopens (Z).left where
  carrier := {x | componentMarkingCompatible D C P compatibility h p m a E₀ eE
    (_root_.ConnectedComponents.mk x)}
  isClopen' := ⟨isOpen_compl_iff.mp
    (componentCondition_isOpen (Z).left
      (fun c => ¬ componentMarkingCompatible D C P compatibility h p m a E₀ eE c)),
    componentCondition_isOpen (Z).left
      (componentMarkingCompatible D C P compatibility h p m a E₀ eE)⟩

local notation "good" => compatibleMarkingLocus D C P compatibility h p m a E₀ eE

variable (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
    (htor : TorsionFiniteEtaleStatement.{0})
    (U : FiniteAdelicScalarExtensionLevel A A (D.harrisHodgePELForm C))
    (hU : U.toSubgroup = harrisIntegralAdeleCongruence D C m.val)

set_option maxRecDepth 4096 in
include dualityNaturality htor hU in
/-- A geometric point lies in the clopen marking locus exactly when the
actual action at that point admits the normalized marking. -/
theorem geometricMarkingCompatible_iff_mem
    {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S)
    (f : Over.mk s ⟶ Z) :
    GeometricMarkingCompatible D C P compatibility h p m a E₀ eE s f ↔
      f.left (IsLocalRing.closedPoint K) ∈ good := by
  let : Subsingleton (Over.mk s).left :=
    inferInstanceAs (Subsingleton (Spec (CommRingCat.of K)))
  let c := _root_.ConnectedComponents.mk (f.left (IsLocalRing.closedPoint K))
  let T := componentTest D C P p m a E₀ eE c
  let : IsLocallyNoetherian T.obj.left := T.property
  let : ConnectedSpace T.obj.left :=
    inferInstanceAs (ConnectedSpace (componentScheme (Z).left c))
  let incl := componentInclusion D C P p m a E₀ eE c
  have hrange : Set.range f.left ⊆ Set.range (componentι (Z).left c) := by
    rintro _ ⟨z, rfl⟩
    have hz : f.left z ∈ componentOpen (Z).left c := by
      change _root_.ConnectedComponents.mk (f.left z) = c
      rw [Subsingleton.elim z (IsLocalRing.closedPoint K)]
    exact ⟨⟨f.left z, hz⟩, rfl⟩
  let j := IsOpenImmersion.lift (componentι (Z).left c) f.left hrange
  have hj : j ≫ componentι (Z).left c = f.left := IsOpenImmersion.lift_fac ..
  let fj : Over.mk s ⟶ T.obj := Over.homMk j (by
    change j ≫ componentι (Z).left c ≫ (Z).hom = s
    rw [← Category.assoc, hj]
    exact Over.w f)
  have hfj : fj ≫ incl = f := Over.OverMorphism.ext hj
  let s₀ : HarrisGeometricPoint (componentScheme (Z).left c) := { Ω := K, hom := j }
  let α := classify D C P p m a E₀ eE T incl
  let nonempty : Nonempty (componentScheme (Z).left c) := inferInstance
  let Marking (x : HarrisGeometricPoint (componentScheme (Z).left c)) : Prop :=
    harrisOrdinaryJointMarkingCompatible D C P p m a T.obj nonempty α.val α.property
      compatibility h (K := x.Ω) x.hom
  have hg : GeometricMarkingCompatible D C P compatibility h p m a E₀ eE s f ↔ Marking s₀ := by
    rw [← hfj]
    exact geometricMarkingCompatible_comp_iff D C P compatibility h p m a E₀ eE s
      dualityNaturality T nonempty incl fj
  refine hg.trans ?_
  change Marking s₀ ↔ ∀ x, Marking x
  constructor
  · intro hx x
    exact (harrisOrdinaryJointMarkingCompatible_iff_point D C P p m a T.obj
      compatibility h htor α.val α.property U hU s₀ x).mp hx
  · intro hx
    exact hx s₀


variable (T : ObjectProperty.FullSubcategory
  (fun T : Over S => IsLocallyNoetherian T.left))

local instance : IsLocallyNoetherian T.obj.left := T.property

local notation "actionAt" k:max => classify D C P p m a E₀ eE T k
local notation "marked" v:max => harrisOrdinaryPointwiseMarking D C P p m a
  compatibility h T.obj (v).val (v).property
local notation "goodChart" => clopenChart D C P p m a E₀ eE good
local notation "goodInclusion" => clopenInclusion D C P p m a E₀ eE good

include dualityNaturality htor hU in
private theorem point_compatible_iff_mem (k : T.obj ⟶ Z)
    (x : HarrisGeometricPoint T.obj.left) :
    harrisOrdinaryJointMarkingCompatible D C P p m a T.obj
      ⟨x.hom (IsLocalRing.closedPoint x.Ω)⟩ (actionAt k).val (actionAt k).property
      compatibility h (K := x.Ω) x.hom ↔
      k.left (x.hom (IsLocalRing.closedPoint x.Ω)) ∈ good := by
  let s := x.hom ≫ T.obj.hom
  let f := geomLift x.hom
  exact (geometricMarkingCompatible_comp_iff D C P compatibility h p m a E₀ eE s
    dualityNaturality T ⟨x.hom (IsLocalRing.closedPoint x.Ω)⟩ k f).symm.trans
    (geometricMarkingCompatible_iff_mem D C P compatibility h p m a E₀ eE
      dualityNaturality htor U hU s (f ≫ k))

include dualityNaturality htor hU in
/-- An actual map into the joint action scheme factors through the clopen
locus exactly when its classified action has pointwise compatible marking. -/
theorem compatibleMarkingLocus_factors_iff (k : T.obj ⟶ Z) :
    (∃ l : T.obj ⟶ goodChart, l ≫ goodInclusion = k) ↔ marked (actionAt k) := by
  have hpoint := point_compatible_iff_mem D C P compatibility h p m a E₀ eE
    dualityNaturality htor U hU T k
  constructor
  · rintro ⟨l, hl⟩ x
    apply (hpoint x).mpr
    rw [← hl]
    exact (l.left (x.hom (IsLocalRing.closedPoint x.Ω))).property
  · intro hmarked
    let V : (Z).left.Opens := (good : Clopens (Z).left).toOpens
    have hRange : Set.range k.left ⊆ Set.range V.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨t, rfl⟩
      let x := HarrisGeometricPoint.ofResidue T.obj.left t
      have hx : x.hom (IsLocalRing.closedPoint x.Ω) = t :=
        T.obj.left.fromSpecResidueField_apply t _
      have hon := (hpoint x).mp (hmarked x)
      rw [hx] at hon
      exact hon
    let l := IsOpenImmersion.lift V.ι k.left hRange
    have hl : l ≫ V.ι = k.left := IsOpenImmersion.lift_fac ..
    refine ⟨Over.homMk l ?_, Over.OverMorphism.ext hl⟩
    change l ≫ V.ι ≫ (Z).hom = T.obj.hom
    rw [← Category.assoc, hl]
    exact Over.w k

private abbrev FullActions :=
  {action : O →+* CategoryTheory.End ((AbelianScheme.baseChange T.obj.hom).obj a.abelian) //
    harrisIntegralCMFullActionCondition D C P p a.abelian W lam T.obj action}

private abbrev MarkedActions :=
  {v : FullActions D C P p m a T // marked v}

set_option maxHeartbeats 4000000 in
include dualityNaturality htor hU in
/-- The clopen scheme classifies the actual marked actions on all locally
noetherian tests over the ordinary base. -/
def compatibleMarkingLocusHomEquiv :
    (T.obj ⟶ goodChart) ≃ MarkedActions D C P compatibility h p m a T := by
  let e := harrisIntegralCMClosedActionLocusFullHomEquiv D C P p a.abelian W lam E₀ eE T
  let hf := compatibleMarkingLocus_factors_iff D C P compatibility h p m a E₀ eE
    dualityNaturality htor U hU T
  let V : (Z).left.Opens := (good : Clopens (Z).left).toOpens
  let : Mono (goodInclusion).left := inferInstanceAs (Mono V.ι)
  let : Mono goodInclusion := Over.mono_of_mono_left goodInclusion
  refine Equiv.ofBijective (fun f => ⟨e (f ≫ goodInclusion), (hf _).mp ⟨f, rfl⟩⟩) ⟨?_, ?_⟩
  · intro f f' hff'
    apply (cancel_mono goodInclusion).mp
    exact e.injective (congrArg Subtype.val hff')
  · intro v
    let f := e.symm v.val
    have hfv : e f = v.val := e.apply_symm_apply v.val
    let condition (u : FullActions D C P p m a T) : Prop := marked u
    have hv : condition v.val := v.property
    have hmarked : condition (e f) := (congrArg condition hfv).mpr hv
    obtain ⟨l, hl⟩ := (hf f).mpr hmarked
    refine ⟨l, Subtype.ext ?_⟩
    exact (congrArg e hl).trans hfv

local notation "markedFunctor" => (harrisOrdinaryMarkedActionSubfunctor D C P p m a
  compatibility h dualityNaturality).toFunctor

include htor hU in
/-- The classification of the clopen marking scheme is natural on the
full locally noetherian test category of the ordinary base. -/
def compatibleMarkingLocusIso :
    (locallyNoetherianTestInclusion S).op ⋙ uliftYoneda.{0}.obj goodChart ≅ markedFunctor := by
  refine NatIso.ofComponents (fun Q => ?_) ?_
  · let e := compatibleMarkingLocusHomEquiv D C P compatibility h p m a E₀ eE
      dualityNaturality htor U hU Q.unop
    let lift : MarkedActions D C P compatibility h p m a Q.unop ≃ (markedFunctor).obj Q :=
      { toFun := fun v => ⟨⟨ULift.up v.val.val, v.val.property⟩, v.property⟩
        invFun := fun v => ⟨⟨v.val.val.down, v.val.property⟩, v.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact ((Equiv.ulift.trans e).trans lift).toIso
  · intro Q Q' b
    refine ConcreteCategory.hom_ext _ _ (fun k => ?_)
    apply Subtype.ext
    apply Subtype.ext
    apply ULift.ext
    change (classify D C P p m a E₀ eE Q'.unop
        ((b.unop.hom ≫ k.down) ≫ goodInclusion)).val =
      (relativeEndRestrict a.abelian b.unop.hom).comp
        (classify D C P p m a E₀ eE Q.unop (k.down ≫ goodInclusion)).val
    rw [Category.assoc]
    exact classify_comp D C P p m a E₀ eE b.unop.hom (k.down ≫ goodInclusion)

end CompatibleLocus

end Langlands.Shimura.PEL.HarrisPolarizedWeilLevel.CompatibleMarkingLocus
