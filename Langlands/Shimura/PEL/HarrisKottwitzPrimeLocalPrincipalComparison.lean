import Langlands.CategoryTheory.Renard.ProgeneratorChange
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalFullLevelLiftLocus
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalNormalizedLevel
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalOrdinaryTuple
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalPrincipalIso

/-! # Ordinary presentations of principal Harris level -/

noncomputable section

open NumberField CategoryTheory AlgebraicGeometry
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.GroupScheme.Tate (Index)
open Langlands.Shimura.PEL
open HarrisTaylorCMWeilLevel (HarrisGeometricPoint)

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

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
    [Dat.ReferenceLattice]
    (P : Prerequisites.{0}) {S : Scheme.{0}} [IsLocallyNoetherian S]
    (s : S ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p)))
    {h : Global.RationalProfiniteIntegerAdeleComparison}
    (hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})
    {d : ℕ} (hp : d.Coprime p) (k : Index (fun m => m.Coprime p))

local notation "g" => (Module.finrank ℚ E * n ^ 2)

/-- Ordinary polarized data with an actual compatible integer-order action
and an integral lift of the marking at every geometric point. -/
structure PrincipalOrdinaryDatum where
  ordinary : Datum P S g d k.val
  action : Dat.integerOrder →+* CategoryTheory.End ordinary.abelian
  compatible : Dat.CompatibleIntegerOrderAction s P ordinary.dualWitness
    ordinary.polarization action
  liftable : ∀ a : HarrisGeometricPoint S,
    (Dat.tupleOfOrdinary (s := s) ordinary hp action compatible).HasIntegralFullLevelLift
      hAway compatibility k ordinary.level a

variable {Dat P s hAway compatibility hp k} {U : TameLevel D p}

namespace PrincipalOrdinaryDatum

local notation "Ordinary" => PrincipalOrdinaryDatum Dat P s hAway compatibility hp k

/-- Localize the polarized datum and its compatible action at `p`. -/
def tuple (x : Ordinary) : HarrisKottwitzPrimeLocalTuple Dat P s :=
  Dat.tupleOfOrdinary (s := s) x.ordinary hp x.action x.compatible

/-- The principal Harris level is recovered from the integral lifts of
the ordinary ordered marking. -/
def toHarris (x : Ordinary) (hU : U.subgroup = Dat.awayPrincipalCongruence k.val) :
    WithAwayLevel (Dat := Dat) (P := P) (s := s) hAway compatibility U :=
  ⟨x.tuple, AwayFrame.levelOfFullLevel k hU x.ordinary.level x.liftable⟩

/-- Isomorphisms of the ordinary polarized and level data must intertwine
the integer-order actions. -/
structure Iso (x y : Ordinary) where
  polarizedIso : PolarizedIso x.ordinary y.ordinary
  intertwines : ∀ b : Dat.integerOrder, (x.action b).asHom ≫ polarizedIso.abelianIso.hom =
    polarizedIso.abelianIso.hom ≫ (y.action b).asHom

local notation "HarrisIso" => WithAwayLevel.Iso (Dat := Dat) (P := P) (s := s)
  (hAway := hAway) (compatibility := compatibility) (U := U)

variable (hU : U.subgroup = Dat.awayPrincipalCongruence k.val)

local notation "present" => toHarris (Dat := Dat) (P := P) (s := s)
  (hAway := hAway) (compatibility := compatibility) (hp := hp) (k := k) (U := U)

section Pullback

variable {T : Scheme.{0}} [IsLocallyNoetherian T]
    {t : T ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p))}
    (b : T ⟶ S) (hb : b ≫ s = t)

private theorem hasLift_congr {X Y : HarrisKottwitzPrimeLocalTuple Dat P t} (e : X = Y)
    {F : FullLevel X.abelian g k.val} {F' : FullLevel Y.abelian g k.val}
    (eF : HEq F F') (a : HarrisGeometricPoint T) :
    X.HasIntegralFullLevelLift hAway compatibility k F a ↔
      Y.HasIntegralFullLevelLift hAway compatibility k F' a := by
  subst Y
  cases eq_of_heq eF
  rfl

include hb in
/-- Liftability for the ordinary pulled-back action is liftability of the
original ordered marking at the composite point. -/
theorem hasIntegralFullLevelLift_pullback_iff
    (a₀ : Datum P S g d k.val) (i : Dat.integerOrder →+* CategoryTheory.End a₀.abelian)
    (hi : Dat.CompatibleIntegerOrderAction s P a₀.dualWitness a₀.polarization i)
    (hiT : Dat.CompatibleIntegerOrderAction t P (a₀.pullback b).dualWitness
      (a₀.pullback b).polarization ((baseChangeEnd b a₀.abelian).comp i))
    (q : HarrisGeometricPoint T) :
    (Dat.tupleOfOrdinary (s := t) (a₀.pullback b) hp
      ((baseChangeEnd b a₀.abelian).comp i) hiT).HasIntegralFullLevelLift
        hAway compatibility k (a₀.pullback b).level q ↔
      (Dat.tupleOfOrdinary (s := s) a₀ hp i hi).HasIntegralFullLevelLift
        hAway compatibility k a₀.level (q.comp b) :=
  (hasLift_congr (hAway := hAway) (compatibility := compatibility) (k := k)
      (F := (a₀.pullback b).level) (F' := a₀.level.pullback b)
      (Dat.tupleOfOrdinary_pullback (s := s) (t := t) a₀ hp i hi b hb hiT)
      HEq.rfl q).trans
    ((Dat.tupleOfOrdinary (s := s) a₀ hp i hi).hasIntegralFullLevelLift_pullbackOver_iff
      hAway compatibility k a₀.level b hb q)

/-- Pull back an ordinary presentation, including its compatible action and
the pointwise integral lift condition. -/
def pullbackOver (x : Ordinary) : PrincipalOrdinaryDatum Dat P t hAway compatibility hp k where
  ordinary := x.ordinary.pullback b
  action := (baseChangeEnd b x.ordinary.abelian).comp x.action
  compatible := Dat.compatibleIntegerOrderAction_pullback (s := s) (t := t)
    x.ordinary hp x.action x.compatible b hb
  liftable q := by
    let hi := Dat.compatibleIntegerOrderAction_pullback (s := s) (t := t)
      x.ordinary hp x.action x.compatible b hb
    exact (hasIntegralFullLevelLift_pullback_iff
      (hAway := hAway) (compatibility := compatibility) (hp := hp) (k := k)
      b hb x.ordinary x.action x.compatible hi q).mpr (x.liftable (q.comp b))

private theorem levelOfFullLevel_pullbackOver {X : HarrisKottwitzPrimeLocalTuple Dat P s}
    (F : FullLevel X.abelian g k.val)
    (hF : ∀ a : HarrisGeometricPoint S, X.HasIntegralFullLevelLift hAway compatibility k F a)
    (hF' : ∀ a : HarrisGeometricPoint T,
      (X.pullbackOver b hb).HasIntegralFullLevelLift hAway compatibility k (F.pullback b) a) :
    AwayFrame.levelOfFullLevel (X := X.pullbackOver b hb) (hAway := hAway)
      (compatibility := compatibility) k hU (F.pullback b) hF' =
      (AwayFrame.levelOfFullLevel (X := X) (hAway := hAway) (compatibility := compatibility)
        k hU F hF).pullbackOver b hb := by
  apply AwayLevel.ext_orbit
  intro a
  obtain ⟨η, hη⟩ := hF (a.comp b)
  have hη' := (η.liftsFullLevel_pullbackOver_iff (b := b) (hb := hb) (a := a) k F).mpr hη
  have el := AwayFrame.levelOfFullLevel_orbit (X := X.pullbackOver b hb)
    k hU (F.pullback b) hF' hη'
  have er := AwayFrame.levelOfFullLevel_orbit (X := X) k hU F hF hη
  change _ = TameOrbit.postcomp (X.awayTateComparison b hb a).symm
    ((AwayFrame.levelOfFullLevel (X := X) k hU F hF).orbit (a.comp b))
  rw [el, er, TameOrbit.postcomp_mk]
  rfl

private theorem mk_levelOfFullLevel_congr {X Y : HarrisKottwitzPrimeLocalTuple Dat P t} (e : X = Y)
    (F : FullLevel X.abelian g k.val)
    (hF : ∀ a : HarrisGeometricPoint T, X.HasIntegralFullLevelLift hAway compatibility k F a)
    (F' : FullLevel Y.abelian g k.val) (eF : HEq F F')
    (hF' : ∀ a : HarrisGeometricPoint T, Y.HasIntegralFullLevelLift hAway compatibility k F' a) :
    WithAwayLevel.mk X (AwayFrame.levelOfFullLevel (X := X) (hAway := hAway)
      (compatibility := compatibility) k hU F hF) =
      WithAwayLevel.mk Y (AwayFrame.levelOfFullLevel (X := Y) (hAway := hAway)
        (compatibility := compatibility) k hU F' hF') := by
  subst Y
  cases eq_of_heq eF
  rfl

/-- The principal Harris tuple attached to the ordinary presentation is
compatible with pullback, including the orbit at every geometric point. -/
theorem toHarris_pullbackOver (x : Ordinary) :
    (x.pullbackOver b hb).toHarris hU = (present x hU).pullbackOver b hb := by
  let y := x.pullbackOver b hb
  have he : y.tuple = x.tuple.pullbackOver b hb :=
    Dat.tupleOfOrdinary_pullback (s := s) (t := t)
      x.ordinary hp x.action x.compatible b hb y.compatible
  have hlifts (a : HarrisGeometricPoint T) :
      (x.tuple.pullbackOver b hb).HasIntegralFullLevelLift hAway compatibility k
        (x.ordinary.level.pullback b) a :=
    (x.tuple.hasIntegralFullLevelLift_pullbackOver_iff hAway compatibility k
      x.ordinary.level b hb a).mpr (x.liftable (a.comp b))
  have hmk := mk_levelOfFullLevel_congr (X := y.tuple) (Y := x.tuple.pullbackOver b hb)
    hU he y.ordinary.level y.liftable (x.ordinary.level.pullback b) HEq.rfl hlifts
  have hlevel := levelOfFullLevel_pullbackOver (X := x.tuple) hU b hb
    x.ordinary.level x.liftable hlifts
  exact hmk.trans (congrArg (WithAwayLevel.mk (x.tuple.pullbackOver b hb)) hlevel)

end Pullback

/-- An ordinary isomorphism carries the principal Harris levels with scalar one. -/
def Iso.toHarris {x y : Ordinary} (f : Iso x y) : HarrisIso (present x hU) (present y hU) where
  tupleIso := primeToPIsoOfOrdinary (Dat := Dat) (s := s) (hp := hp)
    (hi := x.compatible) (hj := y.compatible) f.polarizedIso f.intertwines
  orbit_eq a := by
    let e : PrimeToPIso (Dat := Dat) (P := P) (s := s) x.tuple y.tuple :=
      primeToPIsoOfOrdinary (Dat := Dat) (s := s) (hp := hp)
        (hi := x.compatible) (hj := y.compatible) f.polarizedIso f.intertwines
    obtain ⟨η, hη⟩ := x.liftable a
    have hmark : mapTuple f.polarizedIso.abelianIso.hom x.ordinary.level.sections =
        y.ordinary.level.sections :=
      funext f.polarizedIso.level_eq
    have hξ := e.liftsFullLevel_awayFrameEquiv k f.polarizedIso.abelianIso rfl rfl hmark hη
    change TameOrbit.postcomp (e.awayMap a) ((AwayFrame.levelOfFullLevel k hU
      x.ordinary.level x.liftable).orbit a) =
        (AwayFrame.levelOfFullLevel k hU y.ordinary.level y.liftable).orbit a
    have hx := AwayFrame.levelOfFullLevel_orbit (X := x.tuple) k hU
      x.ordinary.level x.liftable hη
    have hy := AwayFrame.levelOfFullLevel_orbit (X := y.tuple) k hU
      y.ordinary.level y.liftable hξ
    erw [hx, hy, TameOrbit.postcomp_mk]
    rfl

section Transport

variable (x : PrincipalOrdinaryDatum Dat P s hAway compatibility hp k)
    {Y : Datum P S (Module.finrank ℚ E * n ^ 2) d k.val} (f : PolarizedIso x.ordinary Y)

private def transportedAction : Dat.integerOrder →+* CategoryTheory.End Y.abelian :=
  (Langlands.Renard.ProgeneratorTransport.endRingEquivOfIso f.abelianIso).toRingHom.comp x.action

private theorem transportedAction_intertwines (b : Dat.integerOrder) :
    (x.action b).asHom ≫ f.abelianIso.hom =
      f.abelianIso.hom ≫ (transportedAction x f b).asHom := by
  change _ = f.abelianIso.hom ≫ (f.abelianIso.conj (x.action b)).asHom
  simp only [CategoryTheory.Iso.conj_apply_asHom,
    CategoryTheory.Iso.hom_inv_id_assoc]

/-- Transport the action and integral marking lifts along an ordinary
polarized isomorphism. -/
def transport : Ordinary where
  ordinary := Y
  action := transportedAction x f
  compatible := (Dat.compatibleIntegerOrderAction_iso s P Y.dualWitness Y.polarization
    (transportedAction x f) x.ordinary.dualWitness x.ordinary.polarization x.action f.abelianIso
    (transportedAction_intertwines x f) f.polarization_eq).mp x.compatible
  liftable a := by
    let hj : Dat.CompatibleIntegerOrderAction s P Y.dualWitness Y.polarization
        (transportedAction x f) :=
      (Dat.compatibleIntegerOrderAction_iso s P Y.dualWitness Y.polarization
        (transportedAction x f) x.ordinary.dualWitness x.ordinary.polarization x.action
        f.abelianIso (transportedAction_intertwines x f) f.polarization_eq).mp x.compatible
    let Yₚ : HarrisKottwitzPrimeLocalTuple Dat P s :=
      Dat.tupleOfOrdinary (s := s) Y hp (transportedAction x f) hj
    let e : PrimeToPIso x.tuple Yₚ :=
      primeToPIsoOfOrdinary (Dat := Dat) (s := s) (hp := hp)
        (hi := x.compatible) (hj := hj) f (transportedAction_intertwines x f)
    obtain ⟨η, hη⟩ := x.liftable a
    exact ⟨e.awayFrameEquiv a η,
      e.liftsFullLevel_awayFrameEquiv k f.abelianIso rfl rfl (funext f.level_eq) hη⟩

/-- The polarized isomorphism also intertwines the transported action. -/
def transportIso : Iso x (x.transport f) :=
  ⟨f, transportedAction_intertwines x f⟩

end Transport

variable [ConnectedSpace S]

/-- A Harris isomorphism between ordinary presentations gives an actual
isomorphism preserving the marking, action and fixed-degree polarization. -/
theorem nonempty_iso_of_toHarris {x y : Ordinary} (hd : 0 < d)
    (e : HarrisIso (present x hU) (present y hU)) : Nonempty (Iso x y) := by
  let a := HarrisGeometricPoint.ofResidue S (Classical.arbitrary S)
  obtain ⟨η, hη⟩ := x.liftable a
  obtain ⟨ξ, hξ⟩ := y.liftable a
  have ho := e.orbit_eq a
  change TameOrbit.postcomp (e.tupleIso.awayMap a)
    ((AwayFrame.levelOfFullLevel k hU x.ordinary.level x.liftable).orbit a) =
      (AwayFrame.levelOfFullLevel k hU y.ordinary.level y.liftable).orbit a at ho
  have hx := AwayFrame.levelOfFullLevel_orbit (X := x.tuple) k hU
    x.ordinary.level x.liftable hη
  have hy := AwayFrame.levelOfFullLevel_orbit (X := y.tuple) k hU
    y.ordinary.level y.liftable hξ
  erw [hx, hy, TameOrbit.postcomp_mk] at ho
  obtain ⟨f, hf, _, hlevel⟩ :=
    e.tupleIso.exists_actualIso_of_principalOrbit k hU hη hξ ho
  have hpol := tupleOfOrdinary_polarization_eq (hp := hp)
    (hi := x.compatible) (hj := y.compatible) e.tupleIso f hf hd a.hom
  have haction := tupleOfOrdinary_intertwines (hp := hp)
    (hi := x.compatible) (hj := y.compatible) e.tupleIso f hf
  exact ⟨⟨⟨f, hpol, congrFun hlevel⟩, haction⟩⟩

/-- The equivalence relation on ordinary presentations induced by
prime-to-`p` isomorphism with principal level. -/
def setoid : Setoid Ordinary :=
  Setoid.comap (fun x => present x hU) (WithAwayLevel.setoid U)

local notation "ordinarySetoid" => setoid (P := P) (hp := hp) (s := s)
  (hAway := hAway) (compatibility := compatibility) hU

/-- On connected tests this relation is exactly actual isomorphism. -/
theorem setoid_iff_nonempty_iso (x y : Ordinary) (hd : 0 < d) :
    (ordinarySetoid).r x y ↔ Nonempty (Iso x y) :=
  ⟨fun ⟨e⟩ => nonempty_iso_of_toHarris hU hd e, fun ⟨f⟩ => ⟨f.toHarris hU⟩⟩

section Normalized

variable {z : WithAwayLevel (Dat := Dat) (P := P) (s := s) hAway compatibility U}
    {a : HarrisGeometricPoint S} {η : z.tuple.AwayFrame hAway compatibility a}
    (hη : z.level.orbit a = TameOrbit.mk U (fun x => η.1 x))
    {M : η.LatticeRealization} (N : M.NormalizedPolarization)
    (hd : Dat.IsNormalizedDegreeIndex P hAway compatibility d)

/-- The ordinary datum underlying a normalized realization of a principal
Harris frame. -/
def ofNormalized : Ordinary where
  ordinary := ⟨M.abelian, M.prescribedRelativeDimension, M.dualWitness, N.hom,
    N.isPolarization, hd S s z.tuple a η M N, M.principalFullLevel k hU z.level hη⟩
  action := M.integerOrderAction
  compatible := N.compatibleIntegerOrderAction
  liftable c := by
    change ∃ ξ : N.tuple.AwayFrame hAway compatibility c,
      ξ.LiftsFullLevel k (M.principalFullLevel k hU z.level hη)
    exact AwayFrame.exists_liftsFullLevel (X := N.tuple) k
      (N.frame_liftsPrincipalFullLevel k hU z.level hη) c

/-- The ordinary presentation recovers the normalized Harris tuple and its
transported principal level. -/
theorem toHarris_ofNormalized :
    present (ofNormalized (hp := hp) hU hη N hd) hU = N.withAwayLevel z.level := by
  let x : Ordinary := ofNormalized (hp := hp) hU hη N hd
  have hlifts (c : HarrisGeometricPoint S) :
      ∃ ξ : N.tuple.AwayFrame hAway compatibility c,
        ξ.LiftsFullLevel k (M.principalFullLevel k hU z.level hη) := x.liftable c
  have hlevel := AwayFrame.eq_levelOfFullLevel (X := N.tuple) (η := N.frame) k hU
    (M.principalFullLevel k hU z.level hη) hlifts (N.withAwayLevel z.level).level
    (N.frame_liftsPrincipalFullLevel k hU z.level hη)
    (N.withAwayLevel_orbit z.level hη)
  exact congrArg (WithAwayLevel.mk N.tuple) hlevel.symm

end Normalized

/-- Every connected principal Harris datum admits an ordinary presentation
of the degree specified by the reference lattice and form. -/
theorem exists_toHarris_iso (hd : Dat.IsNormalizedDegreeIndex P hAway compatibility d)
    (z : WithAwayLevel (Dat := Dat) (P := P) (s := s) hAway compatibility U) :
    ∃ x : Ordinary, Nonempty (HarrisIso (present x hU) z) := by
  let a := HarrisGeometricPoint.ofResidue S (Classical.arbitrary S)
  obtain ⟨η, hη⟩ := z.level.represented a
  obtain ⟨M⟩ := η.nonempty_latticeRealization z.level hη (fun u hu v =>
    ((Dat.mem_awayPrincipalCongruence k.val u).mp (hU ▸ hu)).1 v)
  obtain ⟨N⟩ := M.nonempty_normalizedPolarization
  refine ⟨ofNormalized (hp := hp) hU hη N hd, ⟨?_⟩⟩
  rw [toHarris_ofNormalized (hp := hp) hU hη N hd]
  exact (N.withAwayLevelIso z.level).symm

/-- Ordinary isomorphism classes with liftable full level are equivalent to
principal Harris classes over every connected locally Noetherian test. -/
def connectedClassesEquiv (hd : Dat.IsNormalizedDegreeIndex P hAway compatibility d) :
    Quotient ordinarySetoid ≃
      WithAwayLevel.Classes (Dat := Dat) (P := P) (s := s) (hAway := hAway)
        (compatibility := compatibility) U := by
  refine Equiv.ofBijective (Quotient.map (fun x => present x hU) (fun _ _ hxy => hxy)) ⟨?_, ?_⟩
  · intro x y
    refine Quotient.inductionOn₂ x y (fun X Y hxy => ?_)
    apply Quotient.sound
    exact Quotient.exact (a := present X hU) (b := present Y hU) hxy
  · intro z
    induction z using Quotient.inductionOn with
    | h z =>
      obtain ⟨x, ⟨e⟩⟩ := exists_toHarris_iso (hp := hp) hU hd z
      exact ⟨Quotient.mk _ x, Quotient.sound ⟨e⟩⟩

#print axioms PrincipalOrdinaryDatum
#print axioms tuple
#print axioms toHarris
#print axioms pullbackOver
#print axioms toHarris_pullbackOver
#print axioms Iso
#print axioms Iso.toHarris
#print axioms hasLift_congr
#print axioms hasIntegralFullLevelLift_pullback_iff
#print axioms levelOfFullLevel_pullbackOver
#print axioms mk_levelOfFullLevel_congr
#print axioms transportedAction
#print axioms transportedAction_intertwines
#print axioms transport
#print axioms transportIso
#print axioms nonempty_iso_of_toHarris
#print axioms setoid
#print axioms setoid_iff_nonempty_iso
#print axioms ofNormalized
#print axioms toHarris_ofNormalized
#print axioms exists_toHarris_iso
#print axioms connectedClassesEquiv

end PrincipalOrdinaryDatum

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalDatum
