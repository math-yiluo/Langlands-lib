import Langlands.Endoscopy.Weighted.DiagramGeometricAmbient
import Langlands.GroupScheme.Torus.MaximalBaseChangeForwardReduction
import Langlands.GroupScheme.Torus.BaseChange
import Langlands.GroupScheme.Rational.CocharacterCentralizers
import Langlands.GroupScheme.ConjugacyBaseChange

/-! # The ambient torus determined by the lower torus -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GeometricLie RationalLie
open Nonstandard CentralProjection StableOrbit LieTorusTwist LocalDuality DiagramParameter
open GroupScheme.TorusPointsTensorGalois CharZeroLocalField ShiftedClass LocalGalois
open scoped _root_.CategoryTheory.MonObj ValuativeRel GroupScheme.Lie.FieldLie

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

section Torus
variable {B : Scheme} {T : CommGroupScheme B} {G : GroupScheme B}

/-- Cocharacters detect equality even for a noncommutative target. -/
private theorem test_torus (hT : IsSplitTorus T.toGrp) {f g : T.toGrp ⟶ G}
    (h : ∀ y : cocharacterLattice T, CommGroupScheme.groupHom y ≫ f =
      CommGroupScheme.groupHom y ≫ g) : f = g := by
  obtain ⟨I, _, π, ν, he⟩ := hT.exists_sum_comp_eq_id
  apply hom_ext_points
  intro U t
  have ht : t = ∏ j, t ≫ (CommGroupScheme.groupHom (π j ≫ ν j)).hom.hom := by
    rw [← comp_groupHom_sum, he]
    exact (Category.comp_id t).symm
  rw [ht]
  refine Finset.prod_induction _ (fun x : U ⟶ T.X => x ≫ f.hom.hom = x ≫ g.hom.hom)
    (fun x y hx hy => ?_) ?_ (fun j _ => ?_)
  · rw [MonObj.mul_comp, MonObj.mul_comp, hx, hy]
  · rw [MonObj.one_comp, MonObj.one_comp]
  · rw [comp_groupHom_comp, Category.assoc, ← Grp.comp_hom_hom, h, Grp.comp_hom_hom,
      Category.assoc]
    simp only [Category.assoc]

private theorem centralizes_of_contains {U : CommGroupScheme B} (v : T.toGrp ⟶ G)
    (w : U.toGrp ⟶ G) (h : SubgroupFunctor.range v ≤ SubgroupFunctor.range w) :
    SubgroupFunctor.range w ≤ torusCentralizer v := by
  intro A g hg V a t
  have hm : t ≫ v.hom.hom ∈ (SubgroupFunctor.range v).carrier V := ⟨t, rfl⟩
  obtain ⟨x, hx⟩ := SubgroupFunctor.mem_range.mp (h V hm)
  rw [← hx]
  exact range_le_torusCentralizer w A hg V a x

end Torus

namespace ShiftedClass.TorusPlacement

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {p : DiagramPinned F K} {X : p.lie} {B : ShiftedClass p X}
  {G : GroupScheme (Spec (CommRingCat.of F))} {i : B.n.group ⟶ G}
  {W : CommGroupScheme (Spec (CommRingCat.of K))} (P : B.TorusPlacement i)
  (w : W.toGrp ⟶ (GroupScheme.baseChange (algebraBaseMap F K)).obj G)
  (hw : IsMaximalTorus w)
  (hl : SubgroupFunctor.range ((GroupScheme.baseChange (algebraBaseMap F K)).map (P.s ≫ i)) ≤
    SubgroupFunctor.range w)

include hw hl in
/-- Any maximal torus containing the lower torus represents its geometric centralizer. -/
theorem exists_ambientIso : ∃ e : W ≅ baseChanged F K P.T,
    CommGroupScheme.groupHom e.hom ≫ (GroupScheme.baseChange (algebraBaseMap F K)).map P.t = w := by
  let b := algebraBaseMap F K
  let H := GroupScheme.baseChange b
  have hrep : (torusCentralizer (T := baseChanged F K P.S) (H.map (P.s ≫ i))).IsRepresentedBy
      (H.map P.t) := by
    rw [torusCentralizer_baseChange]
    exact P.centralizer.baseChange b
  have h := centralizes_of_contains (T := baseChanged F K P.S) (H.map (P.s ≫ i)) w hl
  let f := hrep.factorHom w h
  have hf : f ≫ H.map P.t = w := hrep.factorHom_comp _ _
  have : IsIso f := hw.2.2 (baseChanged F K P.T) (H.map P.t) f
    (P.maximal.1.baseChange (K := K)) (P.maximal.2.1.baseChange b) hf
  exact ⟨CommGroupScheme.isoOfGroupIso (asIso f), hf⟩

/-- Identify an ambient maximal torus containing the lower torus. -/
def ambientIso : W ≅ baseChanged F K P.T := (P.exists_ambientIso w hw hl).choose

theorem ambientIso_comp : CommGroupScheme.groupHom (P.ambientIso w hw hl).hom ≫
    (GroupScheme.baseChange (algebraBaseMap F K)).map P.t = w :=
  (P.exists_ambientIso w hw hl).choose_spec

end ShiftedClass.TorusPlacement

namespace DiagramForwardEllipticFace.GeometricChart

variable {F N : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  [NormedField N] [Algebra F N] [CharZero N] [IsUltrametricDist N]
  [CompleteSpace N] [FiniteDimensional F N] [IsGalois F N]
  [Algebra N (SeparableClosure F)] [IsScalarTower F N (SeparableClosure F)]
  {m a h b g p r n : DiagramPinned F (SeparableClosure F)}
  {X : DiagramLieData m a h b g} {I : DiagramInnerData X p}
  {S T₀ W : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom S.toGrp.X.hom]
  {E : DiagramForwardEllipticFace I r}
  {R : DiagramRootChart E.small.lattice (SeparableClosure F) S} {x : r.lie}
  (Q : E.GeometricChart R x T₀ W)
  {D : DiagramShiftData E.small n} {G : GroupScheme (Spec (CommRingCat.of F))}
  {i : n.group ⟶ G}

local notation "Ω" => SeparableClosure F
local notation "bc" => GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))

/-- Conjugation by the image of the given Lie splitting element. -/
def rotation (D : DiagramShiftData E.small n) (i : n.group ⟶ G) : (bc).obj G ≅ (bc).obj G :=
  ((bc).obj G).innerIso (sectionOver Ω Q.splitting.g ≫ ((bc).map (D.f ≫ i)).hom.hom)

variable (jW : (baseChanged F (SeparableClosure F) W).toGrp ⟶
  (GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))).obj G)

/-- Read the lower pinned cocharacters in the ambient torus, after
    conjugation by the image of the splitting element. -/
def ReadsLower (D : DiagramShiftData E.small n) (i : n.group ⟶ G) : Prop :=
  ∀ y : g.datum.Y, CommGroupScheme.groupHom (Q.V.ident (X.C.g y)) ≫ jW ≫ (Q.rotation D i).hom =
    CommGroupScheme.groupHom (D.inner y) ≫ n.pin.toSplitPinning.inclusion ≫ (bc).map i

variable (hr : Q.ReadsLower jW D i)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  [IsAffineHom S.toGrp.X.hom] in
include hr in
private theorem fixedMap_comp :
    CommGroupScheme.groupHom Q.fixedMap ≫ jW ≫ (Q.rotation D i).hom =
      r.pin.toSplitPinning.inclusion ≫ (bc).map (D.f ≫ i) := by
  apply test_torus (T := r.pin.toSplitPinning.torus) r.pin.isSplitTorus
  intro y
  have hv : y ≫ Q.fixedMap = Q.V.ident (X.C.g (E.small.lattice.e y)) := by
    rw [Q.fixedMap_apply]
    exact congrArg Q.V.ident (E.small.lattice.lift y).symm
  rw [← Category.assoc]
  change CommGroupScheme.groupHom (y ≫ Q.fixedMap) ≫ _ = _
  have he := congrArg (fun f => f ≫ (bc).map i) (D.torus y)
  rw [hv, hr, Functor.map_comp]
  simp only [Category.assoc] at he
  exact he.symm

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  [IsAffineHom S.toGrp.X.hom] in
include hr in
theorem ambientMap_comp : CommGroupScheme.groupHom Q.ambientMap ≫ jW =
    (bc).map (Q.realization.j ≫ D.f ≫ i) := by
  apply (cancel_mono (Q.rotation D i).hom).mp
  change ((CommGroupScheme.groupHom Q.realization.c.hom ≫ CommGroupScheme.groupHom Q.fixedMap) ≫
    jW) ≫ (Q.rotation D i).hom = _
  have ht : CommGroupScheme.groupHom Q.realization.c.hom ≫ r.pin.toSplitPinning.inclusion =
      (bc).map Q.realization.j ≫ (((bc).obj r.group).innerIso (sectionOver Ω Q.splitting.g)).hom :=
    Q.realization.conjugates
  rw [Category.assoc, Category.assoc]
  erw [Q.fixedMap_comp jW hr, ← Category.assoc, ht]
  unfold rotation
  rw [Category.assoc, innerIso_hom_comp, Functor.map_comp _ Q.realization.j, Category.assoc]

private local instance : NontriviallyNormedField F := localNormedField F
private local instance : IsUltrametricDist F := localNormedField_ultrametric F
private local instance : CompleteSpace F := localNormedField_complete F

variable {h₀ : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F N)).obj S).toGrp}
  {t : DiagramTorusMatch (R.descend h₀)} {Y : m.lie}
  (A : t.FiniteShift D Y) (hx : x ∈ stableToralClass r.pin (E.small.point t.geometricBarred))
  (P : (A.shifted hx).TorusPlacement i) (hw : IsMaximalTorus jW)
  (hl : SubgroupFunctor.range
    ((GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))).map (P.s ≫ i)) ≤
      SubgroupFunctor.range jW)

include hr in
/-- The geometric square follows from the pinned lower torus calculation. -/
theorem realizesInclusion : Q.RealizesInclusion (N := N) (t := t) A hx P
    (P.ambientIso jW hw hl) := by
  change (CommGroupScheme.groupHom Q.ambientMap ≫
    CommGroupScheme.groupHom (P.ambientIso jW hw hl).hom) ≫ (bc).map P.t = _
  rw [Category.assoc, P.ambientIso_comp]
  exact Q.ambientMap_comp jW hr

end DiagramForwardEllipticFace.GeometricChart
end Langlands.Endoscopy.Weighted
