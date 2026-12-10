import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalOrdinaryAction
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalPrincipalComparison

/-! # The finite principal level locus over ordinary moduli -/

noncomputable section

open NumberField CategoryTheory AlgebraicGeometry
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.GroupScheme.Tate (Index)
open Langlands.Shimura.PEL
open HarrisTaylorCMWeilLevel (HarrisGeometricPoint)
open HarrisPolarizedWeilLevel (relativeBaseChangeComparisonIso_hom_eq_pullbackCompIso)

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalDatum

open HarrisKottwitzPrimeLocalTuple

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L]
    [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    {p : ℕ} [Fact p.Prime] (Dat : HarrisKottwitzPrimeLocalDatum D C p)
    {P : Prerequisites.{0}} {S : Scheme.{0}} [IsLocallyNoetherian S]
    (s : S ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p)))
    {h : Global.RationalProfiniteIntegerAdeleComparison}
    (hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})
    {d : ℕ} (hd : 0 < d) (hp : d.Coprime p) (k : Index (fun m => m.Coprime p))

local notation "g" => (Module.finrank ℚ E * n ^ 2)

variable (a : Datum P S (Module.finrank ℚ E * n ^ 2) d k.val)

local notation "Tests" => ObjectProperty.FullSubcategory
  (fun T : Over S => IsLocallyNoetherian T.left)
local notation "Z" => Dat.primeLocalOrdinaryActionLocus s a hd
local notation "H" => a.cubicGraphEndomorphismRepresentation hd
local notation "eH" => Functor.isoWhiskerLeft (locallyNoetherianTestInclusion S).op (H).comparison
local notation "sTest" T:max => (T).obj.hom ≫ s
local notation "family" T:max => a.pullback (T).obj.hom
local notation "TestAction" T:max =>
  {i : Dat.integerOrder →+* CategoryTheory.End (family T).abelian //
    Dat.CompatibleIntegerOrderAction (sTest T) P (family T).dualWitness (family T).polarization i}

private local instance (T : Tests) : IsLocallyNoetherian T.obj.left := T.property

private instance : IsSeparated (H).scheme.hom := (H).separated
private instance : LocallyOfFiniteType (H).scheme.hom := (H).locallyOfFiniteType

private instance : IsLocallyNoetherian (Z).left := by
  let : IsFinite (Z).hom := Dat.primeLocalOrdinaryActionLocus_isFinite s a hd
  exact LocallyOfFiniteType.isLocallyNoetherian (Z).hom

private def classify (T : Tests) : (T.obj ⟶ Z) ≃ TestAction T :=
  Dat.primeLocalRelativeActionLocusHomEquiv s P a.dualWitness a.polarization (H).scheme eH T

private theorem classify_comp {T T' : Tests} (f : T ⟶ T') (x : T'.obj ⟶ Z) :
    (classify Dat s hd k a T (f.hom ≫ x)).val =
      (relativeEndRestrict a.abelian f.hom).comp (classify Dat s hd k a T' x).val :=
  Dat.primeLocalRelativeActionLocusHomEquiv_comp s P a.dualWitness a.polarization
    (H).scheme eH T f x

local notation "Ztest" => (⟨Z, inferInstance⟩ : Tests)
local notation "α" => classify Dat s hd k a Ztest (𝟙 Z)
local notation "universalTuple" =>
  Dat.tupleOfOrdinary (s := sTest Ztest) (family Ztest) hp (α).val (α).property
local notation "good" =>
  HarrisKottwitzPrimeLocalTuple.fullLevelLiftLocus (universalTuple) hAway compatibility k
    (family Ztest).level
local notation "goodOpen" => (show (Z).left.Opens from (good).toOpens)

/-- The scheme of compatible actions whose ordered marking admits an integral
Harris frame at every geometric point. -/
def primeLocalPrincipalLocus : Over S :=
  Over.mk ((goodOpen).ι ≫ (Z).hom)

local notation "Y" => Dat.primeLocalPrincipalLocus s hAway compatibility hd hp k a

/-- The inclusion into the scheme of compatible actions. -/
def primeLocalPrincipalLocusInclusion : Y ⟶ Z :=
  Over.homMk (goodOpen).ι rfl

local notation "inc" => Dat.primeLocalPrincipalLocusInclusion s hAway compatibility hd hp k a

/-- The principal locus is finite over the ordinary moduli base. -/
theorem primeLocalPrincipalLocus_isFinite : IsFinite (Y).hom := by
  let : IsClosedImmersion (goodOpen).ι := IsClosedImmersion.of_isPreimmersion _ (by
    rw [Scheme.Opens.range_ι]
    exact (good).isClopen.isClosed)
  let : IsFinite (Z).hom := Dat.primeLocalOrdinaryActionLocus_isFinite s a hd
  change IsFinite ((goodOpen).ι ≫ (Z).hom)
  infer_instance

instance : IsLocallyNoetherian (Y).left := by
  let : IsFinite (Y).hom := Dat.primeLocalPrincipalLocus_isFinite s hAway compatibility hd hp k a
  exact LocallyOfFiniteType.isLocallyNoetherian (Y).hom

private def ordinaryCompIso {T T' : Over S} (f : T' ⟶ T) :
    PolarizedIso (a.pullback T'.hom) ((a.pullback T.hom).pullback f.left) :=
  Eq.mp (congrArg (fun (b : T'.left ⟶ S) =>
    PolarizedIso (a.pullback b) ((a.pullback T.hom).pullback f.left)) (Over.w f))
    (a.pullbackCompIso T.hom f.left)

omit [IsTotallyReal E] [Fact p.Prime] [IsLocallyNoetherian S] in
private theorem ordinaryCompIso_intertwines {T T' : Over S} (f : T' ⟶ T)
    (x : CategoryTheory.End (a.pullback T.hom).abelian) :
    (relativeEndRestrict a.abelian f x).asHom ≫ (ordinaryCompIso (k := k) a f).abelianIso.hom =
      (ordinaryCompIso (k := k) a f).abelianIso.hom ≫ (baseChange f.left).map x.asHom := by
  obtain ⟨B, b, rfl⟩ := Over.mk_surjective T
  obtain ⟨F, c, rfl⟩ := Over.mk_surjective T'
  obtain ⟨u, hu, rfl⟩ := Over.homMk_surjective f
  change F ⟶ B at u
  change u ≫ b = c at hu
  subst c
  change _ ≫ (a.pullbackCompIso b u).abelianIso.hom =
    (a.pullbackCompIso b u).abelianIso.hom ≫ _
  let m : Index (fun _ => True) := ⟨k.val, k.property.1, trivial⟩
  have he := relativeBaseChangeComparisonIso_hom_eq_pullbackCompIso P m
    (a := a) (T := Over.mk b) u
  let v : Over.mk (u ≫ b) ⟶ Over.mk b := Over.homMk u rfl
  change (relativeBaseChangeComparisonIso a.abelian v).hom =
    (a.pullbackCompIso b u).abelianIso.hom at he
  rw [← he]
  exact relativeEndRestrict_comparison_intertwines a.abelian v x

section LiftTransport

variable {T : Scheme.{0}} [IsLocallyNoetherian T]
    {t : T ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p))}
    {X X' : Datum P T (Module.finrank ℚ E * n ^ 2) d k.val}
    {i : Dat.integerOrder →+* CategoryTheory.End X.abelian}
    {i' : Dat.integerOrder →+* CategoryTheory.End X'.abelian}
    {hi : Dat.CompatibleIntegerOrderAction t P X.dualWitness X.polarization i}
    {hi' : Dat.CompatibleIntegerOrderAction t P X'.dualWitness X'.polarization i'}
    (f : PolarizedIso X X')
    (hf : ∀ b : Dat.integerOrder, (i b).asHom ≫ f.abelianIso.hom =
      f.abelianIso.hom ≫ (i' b).asHom)
    (q : HarrisGeometricPoint T)

include hf in
private theorem lifts_of_ordinaryIso
    (hX : (Dat.tupleOfOrdinary (s := t) X hp i hi).HasIntegralFullLevelLift
      hAway compatibility k X.level q) :
    (Dat.tupleOfOrdinary (s := t) X' hp i' hi').HasIntegralFullLevelLift
      hAway compatibility k X'.level q := by
  let e := primeToPIsoOfOrdinary (Dat := Dat) (s := t) (hp := hp)
    (hi := hi) (hj := hi') f hf
  obtain ⟨η, hη⟩ := hX
  exact ⟨e.awayFrameEquiv q η,
    e.liftsFullLevel_awayFrameEquiv k f.abelianIso rfl rfl (funext f.level_eq) hη⟩

include hf in
private theorem lifts_iff_of_ordinaryIso :
    (Dat.tupleOfOrdinary (s := t) X hp i hi).HasIntegralFullLevelLift
        hAway compatibility k X.level q ↔
      (Dat.tupleOfOrdinary (s := t) X' hp i' hi').HasIntegralFullLevelLift
        hAway compatibility k X'.level q := by
  refine ⟨lifts_of_ordinaryIso Dat hAway compatibility hp k f hf q, ?_⟩
  apply lifts_of_ordinaryIso Dat hAway compatibility hp k f.symm _ q
  intro b
  change (i' b).asHom ≫ f.abelianIso.inv = f.abelianIso.inv ≫ (i b).asHom
  apply (cancel_mono f.abelianIso.hom).mp
  rw [Category.assoc (i' b).asHom, f.abelianIso.inv_hom_id, Category.comp_id,
    Category.assoc f.abelianIso.inv, hf, f.abelianIso.inv_hom_id_assoc]

end LiftTransport

local notation "Lifts" T:max v:max => ∀ q : HarrisGeometricPoint (T).obj.left,
  HarrisKottwitzPrimeLocalTuple.HasIntegralFullLevelLift
    (Dat.tupleOfOrdinary (s := sTest T) (family T) hp (v).val (v).property)
      hAway compatibility k (family T).level q

private theorem classified_lifts_iff_range (T : Tests) (x : T.obj ⟶ Z) :
    Set.range x.left ⊆ (good : Set (Z).left) ↔ Lifts T (classify Dat s hd k a T x) := by
  let b := x.left
  have hb : b ≫ sTest Ztest = sTest T := by
    rw [← Category.assoc, Over.w x]
  let i := (baseChangeEnd b (family Ztest).abelian).comp (α).val
  let hi := Dat.compatibleIntegerOrderAction_pullback (s := sTest Ztest) (t := sTest T)
    (family Ztest) hp (α).val (α).property b hb
  have hres := classify_comp Dat s hd k a (T := T) (T' := Ztest)
    (ObjectProperty.homMk x) (𝟙 Z)
  rw [Category.comp_id] at hres
  change (classify Dat s hd k a T x).val =
    (relativeEndRestrict a.abelian x).comp (α).val at hres
  let f := ordinaryCompIso (k := k) a x
  have hf (z : Dat.integerOrder) :
      ((classify Dat s hd k a T x).val z).asHom ≫ f.abelianIso.hom =
        f.abelianIso.hom ≫ (i z).asHom := by
    rw [hres]
    exact ordinaryCompIso_intertwines (k := k) a x ((α).val z)
  have hRange := ((universalTuple).range_subset_fullLevelLiftLocus_iff hAway compatibility k
    (family Ztest).level b hb).trans (forall_congr' fun q =>
      (universalTuple).hasIntegralFullLevelLift_pullbackOver_iff hAway compatibility k
        (family Ztest).level b hb q)
  refine hRange.trans (forall_congr' fun q => ?_)
  exact ((lifts_iff_of_ordinaryIso Dat hAway compatibility hp k
    (hi := (classify Dat s hd k a T x).property) (hi' := hi) f hf q).trans
      (PrincipalOrdinaryDatum.hasIntegralFullLevelLift_pullback_iff
        (hAway := hAway) (compatibility := compatibility) (hp := hp) (k := k)
        b hb (family Ztest) (α).val (α).property hi q)).symm

local notation "actionAt" T:max x:max => classify Dat s hd k a T ((x) ≫ inc)

/-- A map into the principal locus gives an ordinary presentation on the
direct pullback of the ordinary base family. -/
def primeLocalPrincipalLocusDatum (T : Tests) (x : T.obj ⟶ Y)
    {t : T.obj.left ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p))}
    (ht : sTest T = t) :
    PrincipalOrdinaryDatum Dat P t hAway compatibility hp k where
  ordinary := family T
  action := (actionAt T x).val
  compatible := ht ▸ (actionAt T x).property
  liftable := by
    subst t
    apply (classified_lifts_iff_range Dat s hAway compatibility hd hp k a T (x ≫ inc)).mp
    rintro _ ⟨z, rfl⟩
    change (goodOpen).ι (x.left z) ∈ (good : Set (Z).left)
    have hr : Set.range (goodOpen).ι = (good : Set (Z).left) := Scheme.Opens.range_ι _
    exact hr ▸ (show (goodOpen).ι (x.left z) ∈ Set.range (goodOpen).ι from ⟨x.left z, rfl⟩)

local notation "datumAt" =>
  Dat.primeLocalPrincipalLocusDatum s hAway compatibility hd hp k a

/-- The direct presentation and the pulled-back presentation are isomorphic,
with the canonical ordinary comparison intertwining their actions. -/
def primeLocalPrincipalLocusDatum_compIso {T T' : Tests} (f : T ⟶ T') (x : T'.obj ⟶ Y)
    {t : T.obj.left ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p))}
    {t' : T'.obj.left ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p))}
    (ht : sTest T = t) (ht' : sTest T' = t') (hf : f.hom.left ≫ t' = t) :
    (datumAt T (f.hom ≫ x) ht).Iso ((datumAt T' x ht').pullbackOver f.hom.left hf) where
  polarizedIso := ordinaryCompIso (k := k) a f.hom
  intertwines z := by
    let e := (ordinaryCompIso (k := k) a f.hom).abelianIso
    change ((actionAt T (f.hom ≫ x)).val z).asHom ≫ e.hom =
      e.hom ≫ (baseChange f.hom.left).map ((actionAt T' x).val z).asHom
    have hAct : (actionAt T (f.hom ≫ x)).val =
        (relativeEndRestrict a.abelian f.hom).comp (actionAt T' x).val :=
      (congrArg (fun v => (classify Dat s hd k a T v).val) (Category.assoc f.hom x inc)).trans
        (classify_comp Dat s hd k a f (x ≫ inc))
    exact (congrArg (fun r : Dat.integerOrder →+* CategoryTheory.End (family T).abelian =>
      (r z).asHom ≫ e.hom) hAct).trans
      (ordinaryCompIso_intertwines (k := k) a f.hom ((actionAt T' x).val z))

/-- A comparison with the pulled-back ordinary family gives a map into the
principal locus classifying the presented action. -/
theorem exists_primeLocalPrincipalLocusDatum (T : Tests)
    {t : T.obj.left ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p))}
    (ht : sTest T = t) (x : PrincipalOrdinaryDatum Dat P t hAway compatibility hp k)
    (f : PolarizedIso x.ordinary (family T)) :
    ∃ u : T.obj ⟶ Y, Nonempty (x.Iso (datumAt T u ht)) := by
  subst t
  let y := x.transport f
  let r : TestAction T := ⟨y.action, y.compatible⟩
  let v := (classify Dat s hd k a T).symm r
  have hv := (classify Dat s hd k a T).apply_symm_apply r
  have hr := (classified_lifts_iff_range Dat s hAway compatibility hd hp k a T v).mpr
    (by rw [hv]; exact y.liftable)
  have hRange : Set.range (goodOpen).ι = (good : Set (Z).left) := Scheme.Opens.range_ι _
  let b := IsOpenImmersion.lift (goodOpen).ι v.left (hRange.symm ▸ hr)
  have hb : b ≫ (goodOpen).ι = v.left := IsOpenImmersion.lift_fac ..
  let u : T.obj ⟶ Y := Over.homMk b (by
    change b ≫ ((goodOpen).ι ≫ (Z).hom) = T.obj.hom
    rw [← Category.assoc, hb, Over.w v])
  have hu : u ≫ inc = v := Over.OverMorphism.ext hb
  have hAct : (datumAt T u rfl).action = y.action :=
    congrArg Subtype.val ((congrArg (classify Dat s hd k a T) hu).trans hv)
  refine ⟨u, ⟨⟨f, fun z => ?_⟩⟩⟩
  rw [hAct]
  exact (x.transportIso f).intertwines z

/-- A map into the principal locus over a fixed ordinary base map is
determined by the resulting action. -/
theorem primeLocalPrincipalLocusDatum_action_injective (T : Tests)
    {t : T.obj.left ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p))}
    (ht : sTest T = t) :
    Function.Injective (fun x : T.obj ⟶ Y =>
      (show Dat.integerOrder →+* CategoryTheory.End (family T).abelian from
        (datumAt T x ht).action)) := by
  intro x y he
  have hxy : x ≫ inc = y ≫ inc :=
    (classify Dat s hd k a T).injective (Subtype.ext he)
  apply Over.OverMorphism.ext
  exact (cancel_mono (goodOpen).ι).mp (congrArg (fun v : T.obj ⟶ Z => v.left) hxy)

#print axioms classify_comp
#print axioms ordinaryCompIso_intertwines
#print axioms lifts_of_ordinaryIso
#print axioms lifts_iff_of_ordinaryIso
#print axioms classified_lifts_iff_range
#print axioms primeLocalPrincipalLocus_isFinite
#print axioms primeLocalPrincipalLocusDatum_compIso
#print axioms exists_primeLocalPrincipalLocusDatum
#print axioms primeLocalPrincipalLocusDatum_action_injective

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalDatum
