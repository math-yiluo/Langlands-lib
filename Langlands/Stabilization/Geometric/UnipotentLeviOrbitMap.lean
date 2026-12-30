import Langlands.Stabilization.Geometric.UnipotentRegularImages
import Langlands.Endoscopy.SimultaneousTransfer.LeviClassDescent
import Langlands.Endoscopy.SimultaneousTransfer.ParabolicOrbit

/-! # Lifting matching points through Levi charts -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.Global Langlands.GroupScheme
open Langlands.Endoscopy.Global Langlands.Endoscopy.SimultaneousTransfer
open scoped Classical CategoryTheory.MonObj PointInstances
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.RegularOrbit.TransferRow

variable {F : Type} [Field F] [NumberField F] {A B C D : PlaceTests F}
    {a : A.Source} {b : B.Target} {c : C.Source} {d : D.Target}
    {M : PlaceMatching a b} {N : PlaceMatching c d} {v : Place F}
    {q : (M.locus v).regular} {z : (N.locus v).regular}

open LocalTestData

def pointFiber (M : PlaceMatching a b) (v : Place F) (q : (M.locus v).regular) (i : (A v).I) :
    Set ((A v).C i).points :=
  {x | ∃ u : (A v).Reg i, u.val = x ∧ (M.locus v).image q.val ⟨i,u⟩}

theorem pointFiber_mem (p : (A v).Index) (hp : (M.locus v).image q.val p) :
    p.2.val ∈ pointFiber M v q p.1 := ⟨p.2,rfl,hp⟩

private theorem untwisted {k : Type} [Field k] [CharZero k] (U : Component k) (x p : U.points) :
    (rationalTwist (Iso.refl U.G)).conj x p = x⁻¹ * p * x := by
  change x⁻¹ * p * (rationalPoints.mapEquiv (Iso.refl U.G) x) = _
  simp [rationalPoints.mapEquiv_apply,rationalPoints.map_apply]

theorem conjugate_component (i : (A v).I) (x y : (A v).Reg i) :
    Conjugate (A := A v) ⟨i,x⟩ ⟨i,y⟩ ↔
      (rationalTwist (Iso.refl ((A v).C i).G)).IsConjugate ⊤ x.val y.val := by
  constructor
  · rintro ⟨u,he,g,hg⟩
    have hu : u = y := by simpa using he
    subst u
    exact ⟨g,Subgroup.mem_top _,(untwisted _ _ _).trans hg⟩
  · rintro ⟨g,_,hg⟩
    exact ⟨y,rfl,g,(untwisted _ _ _).symm.trans hg⟩

private theorem same_component {x y : (A v).Index} (h : Conjugate x y) : x.1 = y.1 := by
  obtain ⟨t,rfl,_⟩ := h
  rfl

private local instance affine {k : Type} [Field k] [CharZero k] (U : Component k) :
    IsAffine U.G.X.left := by
  let := U.reductive.isAffineHom
  exact isAffine_of_isAffineHom U.G.X.hom

abbrev LeviChart (A C : PlaceTests F) (v : Place F) (i : (C v).I) (j : (A v).I) :=
  LeviCoordinates (Iso.refl ((A v).C j).G) (Iso.refl ((C v).C i).G)

namespace LeviChart

variable (σ : (C v).I ↪ (A v).I) (L : ∀ i, LeviChart A C v i (σ i))
    (h : ∀ i, (L i).Corresponds (pointFiber N v z i) (pointFiber M v q (σ i)))

def lift (p : (C v).Index) (hp : (N.locus v).image z.val p) : (A v).Index :=
  ⟨σ p.1,((h p.1).image _ (pointFiber_mem p hp)).choose⟩

theorem lift_val (p : (C v).Index) (hp : (N.locus v).image z.val p) :
    (lift σ L h p hp).2.val = (L p.1).chart.j p.2.val :=
  ((h p.1).image _ (pointFiber_mem p hp)).choose_spec.1

theorem lift_conjugate (p : (C v).Index) (hp : (N.locus v).image z.val p)
    (s : (C v).Index) (hs : (N.locus v).image z.val s) :
    Conjugate (lift σ L h p hp) (lift σ L h s hs) ↔ Conjugate p s := by
  obtain ⟨i,x⟩ := p
  obtain ⟨j,y⟩ := s
  by_cases hij : i = j
  · subst j
    let X : (C v).Index := ⟨i,x⟩
    let Y : (C v).Index := ⟨i,y⟩
    change Conjugate (A := A v) ⟨σ i,(lift σ L h X hp).2⟩ ⟨σ i,(lift σ L h Y hs).2⟩ ↔ _
    rw [conjugate_component,conjugate_component,lift_val,lift_val]
    constructor
    · exact (h i).reflects _ (pointFiber_mem X hp) _ (pointFiber_mem Y hs)
    · rintro ⟨g,_,hg⟩
      exact ⟨(L i).chart.i g,Subgroup.mem_top _,
        ((L i).chart.conj_i g x.val).trans (congrArg (L i).chart.j hg)⟩
  · exact iff_of_false (fun e => hij (σ.injective (same_component e)))
      (fun e => hij (same_component e))

/-- Only ambient components containing matches need to occur. -/
def orbitMap (covered : ∀ j, (pointFiber M v q j).Nonempty → j ∈ Set.range σ) :
    OrbitMap N M v z q where
  lift := lift σ L h
  image p hp := ((h p.1).image _ (pointFiber_mem p hp)).choose_spec.2
  classes := lift_conjugate σ L h
  covers := by
    rintro ⟨j,x⟩ hx
    obtain ⟨i,rfl⟩ := covered j ⟨x.val,⟨x,rfl,hx⟩⟩
    obtain ⟨p,⟨s,rfl,hs⟩,he⟩ := (h i).covers x.val ⟨x,rfl,hx⟩
    refine ⟨⟨i,s⟩,hs,?_⟩
    apply (conjugate_component (A := A) (σ i) (lift σ L h ⟨i,s⟩ hs).2 x).mpr
    rw [lift_val]
    exact he

end LeviChart

section Finite

variable (w : FinitePlace F)

private local instance : ValuativeRel (AtPlace F (.inr w)) := FiniteCompletion.valuativeRel w
private local instance : IsNonarchimedeanLocalField (AtPlace F (.inr w)) :=
  FiniteCompletion.isNonarchimedeanLocalField w

private local instance finiteType {k : Type} [Field k] [CharZero k] (U : Component k) :
    LocallyOfFiniteType U.G.X.hom := by
  let := U.reductive.smooth
  infer_instance

/-- A geometric point over the finite completion suffices. The invariant
class need not contain a rational point on the specified component. -/
theorem LeviChart.corresponds_of_fibers
    (i : (C (.inr w)).I) (j : (A (.inr w)).I)
    (L : LeviChart A C (.inr w) i j)
    {z : (N.locus (.inr w)).regular} {q : (M.locus (.inr w)).regular}
    (p : Regular (geometricTwist (Iso.refl ((C (.inr w)).C i).G)))
    (hr : Nonempty (RegularModel (geometricTwist (Iso.refl ((A (.inr w)).C j).G))
      (L.geometricInclusion p.val)))
    (hi : InvariantClass (Iso.refl ((C (.inr w)).C i).G) p.val)
    (hs : pointFiber N (.inr w) z i = rationalFiber (Iso.refl ((C (.inr w)).C i).G) p.val)
    (ht : pointFiber M (.inr w) q j = rationalFiber (Iso.refl ((A (.inr w)).C j).G)
      (L.geometricInclusion p.val)) :
    L.Corresponds (pointFiber N (.inr w) z i) (pointFiber M (.inr w) q j) := by
  rw [hs,ht]
  exact leviClassDescent _ _ _ _ L p hr hi

end Finite
end Langlands.Stabilization.Geometric.RegularOrbit.TransferRow
