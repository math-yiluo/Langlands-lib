import Langlands.AbelianScheme.PrimeLocalizedEtaleHomDescent
import Langlands.AlgebraicGeometry.LangWeil.SpaceFamily.FieldPoints
import Langlands.Shimura.PEL.HarrisKottwitzTameIsoUniqueness

/-! # Étale descent of integral Harris isomorphisms at small tame level -/

noncomputable section

open NumberField CategoryTheory AlgebraicGeometry
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Shimura.PEL
open HarrisTaylorCMWeilLevel (HarrisGeometricPoint)

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.WithAwayLevel

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p} {P : Prerequisites.{0}}
    {h : Global.RationalProfiniteIntegerAdeleComparison}
    {hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {S T : Scheme.{0}} [IsLocallyNoetherian S] [IsLocallyNoetherian T]
    {s : S ⟶ Spec (.of (PrimeLocalRingOfIntegers K p))}
    {t : T ⟶ Spec (.of (PrimeLocalRingOfIntegers K p))}
    {W : TameLevel D p}
    {x y : WithAwayLevel (Dat := Dat) (P := P) (s := s) hAway compatibility W}

private def pullbackCongrIso
    (x : WithAwayLevel (Dat := Dat) (P := P) (s := s) hAway compatibility W)
    {b c : T ⟶ S} (e : b = c) (hb : b ≫ s = t) (hc : c ≫ s = t) :
    Iso (x.pullbackOver b hb) (x.pullbackOver c hc) := by
  subst c
  exact Iso.refl _

private theorem pullbackCongrIso_hom
    (x : WithAwayLevel (Dat := Dat) (P := P) (s := s) hAway compatibility W)
    {b c : T ⟶ S} (e : b = c) (hb : b ≫ s = t) (hc : c ≫ s = t) :
    (pullbackCongrIso x e hb hc).tupleIso.iso.hom =
      homToHomP p (eqToIso (congrArg (fun a => (baseChange a).obj x.tuple.abelian) e)).hom := by
  subst c
  rfl

variable {a : T ⟶ S} (ha : a ≫ s = t)

omit [IsLocallyNoetherian S] in
private theorem tupleIso_pullback_hom {X Y : HarrisKottwitzPrimeLocalTuple Dat P s}
    (e : PrimeToPIso X Y) :
    (show HomP p ((baseChange a).obj X.abelian) ((baseChange a).obj Y.abelian) from
      (e.pullbackOver a ha).iso.hom) = baseChangeHomP p a (A := X.abelian) (B := Y.abelian)
        e.iso.hom := by
  dsimp only [PrimeToPIso.pullbackOver, Functor.mapIso, primeToPBaseChange,
    CoefficientExtension.lift, baseChangeHomP]
  rfl

private def overlapIso
    (x : WithAwayLevel (Dat := Dat) (P := P) (s := s) hAway compatibility W)
    {Z : Scheme.{0}} [IsLocallyNoetherian Z]
    (b c : Z ⟶ T) (hb : b ≫ a = c ≫ a) :
    Iso ((x.pullbackOver a ha).pullbackOver b rfl)
      ((x.pullbackOver a ha).pullbackOver c
        (by rw [← ha, ← Category.assoc, ← hb, Category.assoc, ha])) := by
  let hc : c ≫ t = b ≫ t := by rw [← ha, ← Category.assoc, ← hb, Category.assoc, ha]
  exact ((x.pullbackCompIso a b ha rfl).symm.trans (pullbackCongrIso x hb _ _)).trans
    (x.pullbackCompIso a c ha hc)

private theorem overlapIso_hom
    (x : WithAwayLevel (Dat := Dat) (P := P) (s := s) hAway compatibility W)
    {Z : Scheme.{0}} [IsLocallyNoetherian Z]
    (b c : Z ⟶ T) (hb : b ≫ a = c ≫ a) :
    (show HomP p ((baseChange b).obj ((baseChange a).obj x.tuple.abelian))
      ((baseChange c).obj ((baseChange a).obj x.tuple.abelian)) from
        (overlapIso ha x b c hb).tupleIso.iso.hom) =
      homToHomP p (baseChangeSquareIso a a b c hb x.tuple.abelian).hom := by
  simp only [overlapIso, Iso.trans, Iso.symm, PrimeToPIso.trans, PrimeToPIso.symm,
    CategoryTheory.Iso.trans_hom, CategoryTheory.Iso.symm_hom, pullbackCongrIso_hom]
  change compP p _ _ _
    (compP p _ _ _ (homToHomP p (baseChangeCompIso a b x.tuple.abelian).inv)
      (homToHomP p (eqToIso
        (congrArg (fun k => (baseChange k).obj x.tuple.abelian) hb)).hom))
    (homToHomP p (baseChangeCompIso a c x.tuple.abelian).hom) =
    homToHomP p (baseChangeSquareIso a a b c hb x.tuple.abelian).hom
  rw [compP_homToHomP, compP_homToHomP, Category.assoc]
  rfl

private theorem comp_hom_eq_of_small {T' : Scheme.{0}} [IsLocallyNoetherian T'] [ConnectedSpace T']
    {t' : T' ⟶ Spec (.of (PrimeLocalRingOfIntegers K p))}
    {u v z w : WithAwayLevel (Dat := Dat) (P := P) (s := t') hAway compatibility W}
    (hW : TameLevelSufficientlySmall D p W)
    (eb : Iso u v) (iy : Iso v w) (ix : Iso u z) (ec : Iso z w)
    {fb : HomP p u.tuple.abelian v.tuple.abelian}
    {ib' : HomP p v.tuple.abelian w.tuple.abelian}
    {ib : HomP p u.tuple.abelian z.tuple.abelian}
    {fc : HomP p z.tuple.abelian w.tuple.abelian}
    (hb : eb.tupleIso.iso.hom = fb) (hb' : iy.tupleIso.iso.hom = ib')
    (hc : ix.tupleIso.iso.hom = ib) (hc' : ec.tupleIso.iso.hom = fc) :
    compP p u.tuple.abelian v.tuple.abelian w.tuple.abelian fb ib' =
      compP p u.tuple.abelian z.tuple.abelian w.tuple.abelian ib fc := by
  subst fb ib' ib fc
  exact (eb.trans iy).hom_eq_of_small hW (ix.trans ec)

section OverlapComposition

set_option allowUnsafeReducibility true in
attribute [local reducible] pullbackOver Iso.pullbackOver

set_option maxHeartbeats 250000 in
private theorem hom_compatible_on_test (hW : TameLevelSufficientlySmall D p W)
    (e : Iso (x.pullbackOver a ha) (y.pullbackOver a ha))
    {Z : Scheme.{0}} [IsLocallyNoetherian Z] [ConnectedSpace Z]
    (b c : Z ⟶ T) (hb : b ≫ a = c ≫ a) :
    compP p ((baseChange b).obj ((baseChange a).obj x.tuple.abelian))
      ((baseChange b).obj ((baseChange a).obj y.tuple.abelian))
      ((baseChange c).obj ((baseChange a).obj y.tuple.abelian))
      (baseChangeHomP p b (A := (baseChange a).obj x.tuple.abelian)
        (B := (baseChange a).obj y.tuple.abelian) e.tupleIso.iso.hom)
      (homToHomP p (baseChangeSquareIso a a b c hb y.tuple.abelian).hom) =
    compP p ((baseChange b).obj ((baseChange a).obj x.tuple.abelian))
      ((baseChange c).obj ((baseChange a).obj x.tuple.abelian))
      ((baseChange c).obj ((baseChange a).obj y.tuple.abelian))
      (homToHomP p (baseChangeSquareIso a a b c hb x.tuple.abelian).hom)
      (baseChangeHomP p c (A := (baseChange a).obj x.tuple.abelian)
        (B := (baseChange a).obj y.tuple.abelian) e.tupleIso.iso.hom) := by
  let hc : c ≫ t = b ≫ t := by rw [← ha, ← Category.assoc, ← hb, Category.assoc, ha]
  let eb := e.pullbackOver b (t := b ≫ t) rfl
  let ec := e.pullbackOver c hc
  let ix := overlapIso ha x b c hb
  let iy := overlapIso ha y b c hb
  have hfb := tupleIso_pullback_hom (a := b) (t := b ≫ t) rfl e.tupleIso
  have hfc := tupleIso_pullback_hom (a := c) hc e.tupleIso
  have hib := overlapIso_hom (a := a) ha x b c hb
  have hib' := overlapIso_hom (a := a) ha y b c hb
  have he := comp_hom_eq_of_small (t' := b ≫ t) hW eb iy ix ec hfb hib' hib hfc
  with_reducible_and_instances exact he

private theorem hom_compatible (hW : TameLevelSufficientlySmall D p W)
    (e : Iso (x.pullbackOver a ha) (y.pullbackOver a ha)) :
    PrimeLocalizedEtaleHomCompatible (p := p) (A := x.tuple.abelian) (B := y.tuple.abelian)
      (fun _ : Unit => a) (fun _ => e.tupleIso.iso.hom) := by
  intro _ _ Z _ _ b c hb
  dsimp only at b c hb ⊢
  have he := hom_compatible_on_test (a := a) (x := x) (y := y) ha hW e b c hb
  with_reducible_and_instances exact he

end OverlapComposition

variable [Etale a] [Surjective a]

/-- A small-level isomorphism over a surjective étale test descends to the base.
On connected overlap tests, the two pullbacks agree by small-level uniqueness. -/
def Iso.descend (hW : TameLevelSufficientlySmall D p W)
    (e : Iso (x.pullbackOver a ha) (y.pullbackOver a ha)) : Iso x y := by
  let V : Unit → Scheme.{0} := fun _ => T
  let u (i : Unit) : V i ⟶ S := a
  have hu (i : Unit) : Etale (u i) := inferInstanceAs (Etale a)
  have hcov (z : S) : ∃ (i : Unit) (w : V i), u i w = z := ⟨(), a.surjective z⟩
  let down {B B' : AbelianScheme S} (k : HomP p ((baseChange a).obj B) ((baseChange a).obj B'))
      (hk : PrimeLocalizedEtaleHomCompatible (p := p) (A := B) (B := B') u (fun _ => k)) :
      HomP p B B' := descendPrimeLocalizedEtaleHom u hu hcov (fun _ => k) hk
  have down_eq {B B' : AbelianScheme S}
      (k : HomP p ((baseChange a).obj B) ((baseChange a).obj B'))
      (hk : PrimeLocalizedEtaleHomCompatible (p := p) (A := B) (B := B') u (fun _ => k)) :
      baseChangeHomP p a (A := B) (B := B') (down (B := B) (B' := B') k hk) = k := by
    have hh := @baseChangeHomP_descendPrimeLocalizedEtaleHom p _ S B B' Unit _ V _
      u hu hcov (fun _ => k) hk ()
    dsimp only [down, V, u] at hh ⊢
    exact hh
  let f := down (B := x.tuple.abelian) (B' := y.tuple.abelian)
    e.tupleIso.iso.hom (hom_compatible ha hW e)
  let g := down (B := y.tuple.abelian) (B' := x.tuple.abelian)
    e.tupleIso.iso.inv (hom_compatible ha hW e.symm)
  have hf : baseChangeHomP p a (A := x.tuple.abelian) (B := y.tuple.abelian) f = e.tupleIso.iso.hom :=
    down_eq (B := x.tuple.abelian) (B' := y.tuple.abelian)
      e.tupleIso.iso.hom (hom_compatible ha hW e)
  have hg : baseChangeHomP p a (A := y.tuple.abelian) (B := x.tuple.abelian) g = e.tupleIso.iso.inv :=
    down_eq (B := y.tuple.abelian) (B' := x.tuple.abelian)
      e.tupleIso.iso.inv (hom_compatible ha hW e.symm)
  let cover : Scheme.Cover (Scheme.precoverage @Etale) S :=
    Scheme.Cover.mkOfCovers Unit V u hcov hu
  have detect (B B' : AbelianScheme S) {k l : HomP p B B'}
      (hk : baseChangeHomP p a (A := B) (B := B') k = baseChangeHomP p a (A := B) (B := B') l) :
      k = l := by
    refine @eq_of_baseChangeHomP_family_eq p _ S B B' cover k l (fun i => ?_)
    dsimp only [cover, Scheme.Cover.mkOfCovers, u, V]
    exact hk
  let i : (CoefficientExtension.of x.tuple.abelian : PrimeToPCategory p S) ≅
      CoefficientExtension.of y.tuple.abelian :=
    { hom := f
      inv := g
      hom_inv_id := by
        change compP p _ _ _ f g = idP p x.tuple.abelian
        apply detect
        rw [baseChangeHomP_compP, hf, hg, baseChangeHomP_idP]
        exact e.tupleIso.iso.hom_inv_id
      inv_hom_id := by
        change compP p _ _ _ g f = idP p y.tuple.abelian
        apply detect
        rw [baseChangeHomP_compP, hg, hf, baseChangeHomP_idP]
        exact e.tupleIso.iso.inv_hom_id }
  let d : PrimeToPIso x.tuple y.tuple :=
    { iso := i
      intertwines := fun b => by
        change compP p _ _ _ (x.tuple.action b).asHom f =
          compP p _ _ _ f (y.tuple.action b).asHom
        apply detect
        rw [baseChangeHomP_compP, baseChangeHomP_compP, hf]
        exact e.tupleIso.intertwines b
      scalar := e.tupleIso.scalar
      polarization_eq := by
        let X := x.tuple
        let Y := y.tuple
        let WX := X.dualWitness.pullback P a
        let WY := Y.dualWitness.pullback P a
        let J := (CoefficientExtension.inclusion (PrimeLocalIntegers p)).mapIso
          (X.dualWitness.baseChangeIso P a WX)
        change X.dualWitness.pullbackP P p Y.dualWitness f Y.polarization =
          (e.tupleIso.scalar : PrimeLocalIntegers p) • X.polarization
        apply detect
        apply (cancel_mono J.hom).mp
        change X.dualWitness.pullbackPMap P p a WX
            (X.dualWitness.pullbackP P p Y.dualWitness f Y.polarization) =
          X.dualWitness.pullbackPMap P p a WX
            ((e.tupleIso.scalar : PrimeLocalIntegers p) • X.polarization)
        rw [DualWitness.pullbackPMap_pullbackP P p X.dualWitness Y.dualWitness a WX WY f,
          hf, map_smul]
        have he := e.tupleIso.polarization_eq
        dsimp only [WithAwayLevel.pullbackOver, HarrisKottwitzPrimeLocalTuple.pullbackOver] at he
        dsimp only [X, Y, WX, WY]
        exact he }
  refine ⟨d, fun v => ?_⟩
  obtain ⟨b, hb⟩ :=
    Langlands.AlgebraicGeometry.LangWeil.SpaceFamily.exists_lift_of_surjective a v.hom
  let v' : HarrisGeometricPoint T := ⟨v.Ω, b⟩
  have hv : v'.comp a = v := by
    rcases v with ⟨Ω, v⟩
    exact congrArg (fun k => (⟨Ω, k⟩ : HarrisGeometricPoint S)) hb
  have horbit := e.orbit_eq v'
  change TameOrbit.postcomp (e.tupleIso.awayMap v')
      (TameOrbit.postcomp (x.tuple.awayTateComparison a ha v').symm (x.level.orbit (v'.comp a))) =
    TameOrbit.postcomp (y.tuple.awayTateComparison a ha v').symm (y.level.orbit (v'.comp a))
      at horbit
  have hhom : (d.pullbackOver a ha).iso.hom = e.tupleIso.iso.hom :=
    (tupleIso_pullback_hom ha d).trans hf
  have hmap : e.tupleIso.awayMap v' = (d.pullbackOver a ha).awayMap v' := by
    unfold PrimeToPIso.awayMap
    rw [hhom]
    rfl
  dsimp only [WithAwayLevel.pullbackOver] at hmap horbit
  rw [hmap, TameOrbit.postcomp_comp] at horbit
  have hn := congrArg (fun k => TameOrbit.postcomp k (x.level.orbit (v'.comp a)))
    (d.awayMap_pullback (b := a) (hb := ha) (a := v'))
  have horbit' := hn.symm.trans horbit
  rw [← TameOrbit.postcomp_comp] at horbit'
  let j := y.tuple.awayTateComparison a ha v'
  have hj : (j : _ → _) ∘ j.symm = id := funext j.apply_symm_apply
  have he := congrArg (TameOrbit.postcomp j) horbit'
  change TameOrbit.postcomp j (TameOrbit.postcomp j.symm _) =
    TameOrbit.postcomp j (TameOrbit.postcomp j.symm _) at he
  have hj' : (j : _ → _) ∘ j.symm ∘ d.awayMap (v'.comp a) = d.awayMap (v'.comp a) := by
    rw [← Function.comp_assoc, hj]
    rfl
  simp only [TameOrbit.postcomp_comp, hj, hj', TameOrbit.postcomp_id] at he
  exact hv ▸ he

open Langlands.AlgebraicGeometry
  (componentι componentOpen_mk componentMap componentMap_mk componentHomTo_ι)

/-- A finite étale surjection detects equality of small-level classes. Each connected
component of the base is covered by a single connected component of the source. -/
theorem classTowerPullback_app_injective_of_finiteEtale {X Y : PrimeLocalBases K p}
    (f : Y ⟶ X) [IsFinite f.hom.left] [Etale f.hom.left] [Surjective f.hom.left]
    (hW : TameLevelSufficientlySmall D p W) :
    Function.Injective ((classTowerPullback Dat P hAway compatibility f).app W) := by
  intro u v huv
  funext d
  obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe d
  obtain ⟨w, hw⟩ := f.hom.left.surjective z
  let c : _root_.ConnectedComponents Y.obj.left := .mk w
  let d : _root_.ConnectedComponents X.obj.left := .mk z
  have hcd : componentMap f.hom.left c = d :=
    (componentMap_mk f.hom.left w).trans (congrArg _root_.ConnectedComponents.mk hw)
  let g := PrimeLocalBases.componentHomTo f c d hcd
  have hg : g.hom.left ≫ componentι X.obj.left d = componentι Y.obj.left c ≫ f.hom.left :=
    componentHomTo_ι f.hom.left c d hcd
  have : IsClosedImmersion (componentι Y.obj.left c) :=
    IsClosedImmersion.of_isPreimmersion _ (by
      rw [Scheme.Opens.range_ι, componentOpen_mk]
      exact isClosed_connectedComponent)
  have : IsFinite g.hom.left := by
    have : IsFinite (g.hom.left ≫ componentι X.obj.left d) := by rw [hg]; infer_instance
    exact IsFinite.of_comp g.hom.left (componentι X.obj.left d)
  have : Etale g.hom.left := by
    have : Etale (g.hom.left ≫ componentι X.obj.left d) := by rw [hg]; infer_instance
    exact Etale.of_comp g.hom.left (componentι X.obj.left d)
  have hcl : IsClopen (Set.range g.hom.left) :=
    ⟨g.hom.left.isClosedMap.isClosed_range, g.hom.left.isOpenMap.isOpen_range⟩
  have : Surjective g.hom.left :=
    ⟨Set.range_eq_univ.mp (hcl.eq_univ (Set.range_nonempty g.hom.left))⟩
  have he := congrFun huv c
  rw [classTowerPullback_app_eq Dat P hAway compatibility f W u c d hcd,
    classTowerPullback_app_eq Dat P hAway compatibility f W v c d hcd] at he
  change u d = v d
  generalize hu : u d = u₀ at he ⊢
  generalize hv : v d = v₀ at he ⊢
  induction u₀ using Quotient.inductionOn with
  | h x =>
    induction v₀ using Quotient.inductionOn with
    | h y =>
      have he' : Quotient.mk _ (x.pullbackOver g.hom.left (Over.w g.hom)) =
          Quotient.mk _ (y.pullbackOver g.hom.left (Over.w g.hom)) := he
      obtain ⟨e⟩ := Quotient.exact he'
      exact Quotient.sound ⟨Iso.descend (Over.w g.hom) hW e⟩

#print axioms pullbackCongrIso_hom
#print axioms tupleIso_pullback_hom
#print axioms overlapIso_hom
#print axioms comp_hom_eq_of_small
#print axioms hom_compatible_on_test
#print axioms hom_compatible
#print axioms Iso.descend
#print axioms classTowerPullback_app_injective_of_finiteEtale

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.WithAwayLevel
