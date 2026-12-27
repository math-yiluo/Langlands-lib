import Langlands.Endoscopy.Weighted.DiagramAmbientPlacement
import Langlands.GroupScheme.Absolute.RegularCocharacterBorel
import Langlands.GroupScheme.Derived.SplitTorusCommutators
import Langlands.GroupScheme.Reductive.SplitBorelCell

/-! # Locating the shifted stabilizer using a regular cocharacter -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GeometricLie RationalLie
open Nonstandard CentralProjection StableOrbit LieTorusTwist LocalDuality DiagramParameter
open GroupScheme.TorusPointsTensorGalois CharZeroLocalField ShiftedClass LocalGalois
open scoped _root_.CategoryTheory.MonObj ValuativeRel GroupScheme.Lie.FieldLie

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace DiagramShiftData

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {m a h b g r n : DiagramPinned F K}
  {X : DiagramLieData m a h b g} {I : DiagramInnerData X r} (D : DiagramShiftData I n)

local notation "bc" => GroupScheme.baseChange (algebraBaseMap F K)

/-- A single pinned cocharacter of the upper torus detects the entire
    lower pinned torus by its centralizer. -/
theorem exists_regular_image : ∃ y : r.datum.Y,
    Dynamic.centralizer (CommGroupScheme.groupHom y ≫ r.pin.toSplitPinning.inclusion ≫
      (bc).map D.f) = SubgroupFunctor.range n.pin.toSplitPinning.inclusion := by
  let y : r.datum.Y := r.pin.toSplitPinning.positiveCocharacter
  refine ⟨y, ?_⟩
  refine (congrArg Dynamic.centralizer (D.torus y)).trans ?_
  refine centralizer_comp_eq_range_of_isRegular n.pin.isConnectedReductive n.pin.isSplitTorus
    _ n.pin.isMaximalTorus (D.inner (X.C.e (I.inner.symm y))) ?_
  intro χ hχ
  rw [← n.pin.isRootDatum.2.1] at hχ
  obtain ⟨k, rfl⟩ := hχ
  obtain ⟨j, rfl⟩ := D.index.surjective k
  rw [← n.pin.isRootDatum.1]
  change n.datum.datum.root' (D.index j) (D.inner (X.C.e (I.inner.symm y))) ≠ 0
  rw [D.roots, ← I.ambientRoot, LinearEquiv.apply_symm_apply]
  change r.pin.rootDatum.toLinearMap (r.pin.rootDatum.root j) y ≠ 0
  rw [r.pin.isRootDatum.1]
  exact r.pin.toSplitPinning.latticePairing_root_positiveCocharacter_ne_zero j

/-- Conjugation by the image of the upper splitting element. -/
def lowerRotation (z : Points K r.group) : (bc).obj n.group ≅ (bc).obj n.group :=
  ((bc).obj n.group).innerIso (sectionOver K z ≫ ((bc).map D.f).hom.hom)

/-- If the map to the lower group takes the upper torus into a commutative
    subgroup, the same conjugation takes that subgroup into the pinned torus. -/
theorem rotated_le {T U : CommGroupScheme (Spec (CommRingCat.of F))}
    {u : T.toGrp ⟶ r.group} {z : Points K r.group}
    {c : baseChanged F K T ≅ baseChanged F K r.pin.torus}
    (hc : ConjugatesTori K u r.pin.inclusion z c)
    (s : U.toGrp ⟶ n.group) (l : T.toGrp ⟶ U.toGrp) (hl : l ≫ s = u ≫ D.f) :
    SubgroupFunctor.range ((bc).map s ≫ (D.lowerRotation z).hom) ≤
      SubgroupFunctor.range n.pin.toSplitPinning.inclusion := by
  obtain ⟨y, hy⟩ := D.exists_regular_image
  let χ := CommGroupScheme.groupHom y ≫ CommGroupScheme.groupHom c.inv ≫ (bc).map l
  have h : CommGroupScheme.groupHom c.hom ≫ r.pin.toSplitPinning.inclusion =
      (bc).map u ≫ (((bc).obj r.group).innerIso (sectionOver K z)).hom := hc
  have hi : CommGroupScheme.groupHom c.inv ≫ CommGroupScheme.groupHom c.hom =
      𝟙 (baseChanged F K r.pin.torus).toGrp :=
    congrArg CommGroupScheme.groupHom c.inv_hom_id
  have he : χ ≫ (bc).map s ≫ (D.lowerRotation z).hom =
      CommGroupScheme.groupHom y ≫ r.pin.toSplitPinning.inclusion ≫ (bc).map D.f := by
    dsimp only [χ, lowerRotation]
    rw [Category.assoc, Category.assoc, ← Category.assoc ((bc).map l), ← Functor.map_comp,
      hl, Functor.map_comp, Category.assoc, ← innerIso_hom_comp, ← Category.assoc ((bc).map u)]
    rw [← h, Category.assoc (CommGroupScheme.groupHom c.hom),
      ← Category.assoc (CommGroupScheme.groupHom c.inv), hi, Category.id_comp]
  let j := (bc).map s ≫ (D.lowerRotation z).hom
  have hc' := (range_le_torusCentralizer (T := baseChanged F K U) j).trans
    (torusCentralizer_le_dynamicCentralizer (T := baseChanged F K U) j χ)
  exact hc'.trans ((congrArg Dynamic.centralizer he).trans hy).le

end DiagramShiftData

namespace DiagramForwardEllipticFace.GeometricChart

private theorem le_by_rotation {B : Scheme} {U V H W G : GroupScheme B}
    (s : U ⟶ H) (v : V ⟶ H) (i : H ⟶ G) (w : W ⟶ G) (a : H ≅ H) (b : G ≅ G)
    (h : a.hom ≫ i = i ≫ b.hom)
    (hs : SubgroupFunctor.range (s ≫ a.hom) ≤ SubgroupFunctor.range v)
    (hv : SubgroupFunctor.range (v ≫ i) ≤ SubgroupFunctor.range (w ≫ b.hom)) :
    SubgroupFunctor.range (s ≫ i) ≤ SubgroupFunctor.range w := by
  intro Z x hx
  obtain ⟨t, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  have ht : t ≫ (s ≫ a.hom).hom.hom ∈ (SubgroupFunctor.range (s ≫ a.hom)).carrier Z :=
    ⟨t, rfl⟩
  obtain ⟨q, hq⟩ := SubgroupFunctor.mem_range.mp (hs Z ht)
  have hq' : q ≫ (v ≫ i).hom.hom ∈ (SubgroupFunctor.range (v ≫ i)).carrier Z := ⟨q, rfl⟩
  obtain ⟨p, hp⟩ := SubgroupFunctor.mem_range.mp (hv Z hq')
  refine SubgroupFunctor.mem_range.mpr ⟨p, (cancel_mono b.hom.hom.hom).mp ?_⟩
  rw [Grp.comp_hom_hom, Grp.comp_hom_hom, ← Category.assoc q, hq] at hp
  have hh := congrArg (fun f => f.hom.hom) h
  simp only [Grp.comp_hom_hom] at hh
  simpa only [Grp.comp_hom_hom, Category.assoc, hh] using hp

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

variable (jW : (baseChanged F (SeparableClosure F) W).toGrp ⟶
  (GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))).obj G)

variable (hr : Q.ReadsLower jW D i)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  [IsAffineHom S.toGrp.X.hom] in
include hr in
private theorem pinned_le : SubgroupFunctor.range (n.pin.toSplitPinning.inclusion ≫ (bc).map i) ≤
    SubgroupFunctor.range (jW ≫ (Q.rotation D i).hom) := by
  apply n.pin.isSplitTorus.range_le_of_cocharacters
  apply eq_top_iff.mpr
  intro y _
  obtain ⟨v, rfl⟩ := D.inner.surjective y
  intro Z z
  erw [← hr v, Grp.comp_hom_hom, ← Category.assoc]
  exact ⟨_, rfl⟩

private local instance : NontriviallyNormedField F := localNormedField F
private local instance : IsUltrametricDist F := localNormedField_ultrametric F
private local instance : CompleteSpace F := localNormedField_complete F

variable {h₀ : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F N)).obj S).toGrp}
  {t : DiagramTorusMatch (R.descend h₀)} {Y : m.lie}
  (A : t.FiniteShift D Y) (hx : x ∈ stableToralClass r.pin (E.small.point t.geometricBarred))
  (P : (A.shifted hx).TorusPlacement i)
include hr in
/-- The pinned cocharacter condition forces containment on all schemes. -/
theorem lower_le : SubgroupFunctor.range ((bc).map (P.s ≫ i)) ≤ SubgroupFunctor.range jW := by
  let U : UpperTorus T₀ (Q.splitting.orbit 1 1) :=
    ⟨Q.torus, Q.realization.j, fun v => (Q.realization.point v).symm⟩
  have hs := D.rotated_le Q.realization.conjugates P.s
    (CommGroupScheme.groupHom (P.differential U)) (P.differential_comp U)
  rw [Functor.map_comp]
  apply le_by_rotation _ _ _ _ _ _ _ hs (Q.pinned_le jW hr)
  unfold DiagramShiftData.lowerRotation rotation
  rw [innerIso_hom_comp, Functor.map_comp, Grp.comp_hom_hom, Category.assoc]

/-- Identify the diagram torus with the geometric ambient centralizer
    using only maximality and the pinned cocharacter condition. -/
def placedIso (hw : IsMaximalTorus jW) :
    baseChanged F Ω W ≅ baseChanged F Ω P.T :=
  P.ambientIso jW hw (Q.lower_le jW hr A hx P)

theorem placedIso_spec (hw : IsMaximalTorus jW) :
    Q.RealizesInclusion (N := N) (t := t) A hx P (Q.placedIso jW hr A hx P hw) :=
  Q.realizesInclusion jW hr A hx P hw (Q.lower_le jW hr A hx P)

end DiagramForwardEllipticFace.GeometricChart
end Langlands.Endoscopy.Weighted
