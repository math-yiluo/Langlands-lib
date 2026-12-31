import Langlands.Endoscopy.Weighted.FacetIwahoriDirections
import Langlands.Endoscopy.Weighted.FacetSubsystemChartProof
import Langlands.Endoscopy.Weighted.FacetSubsystemTransportProof
import Langlands.GroupScheme.Rational.MaximalSplitTorusCentralizer
import Langlands.GroupScheme.Rational.MaximalSplitTorusSubgroup
import Langlands.GroupScheme.Rational.SplitTorusCentralizerReduction
import Langlands.GroupScheme.Dynamic.CentralizerReductiveProof
import Langlands.GroupScheme.Torus.MaximalBaseChangeForwardReduction

/-! # The chart of the centralizer of the maximal split torus -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.Facet.Chart

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.GroupScheme GeometricLie
open scoped CategoryTheory.MonObj GroupScheme.Lie.FieldLie

universe i x y r u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 180000

variable {D : BasedDatum.{i,x,y}} {R S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {C : Chart R P} {t : Transport R k}
  {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom T.toGrp.X.hom]
  {a : T.toGrp ⟶ C.G} {H : GroupScheme (Spec (CommRingCat.of F))}
  {j : H ⟶ C.G}

local notation "K" => SeparableClosure F
local notation "bK" => algebraBaseMap F K
local notation "BC" => GroupScheme.baseChange bK

/-- The geometric chart torus factors through the centralizer of the split torus. -/
theorem point_mem_splitCentralizer (ha : IsMaximalSplitTorus a)
    (hs : ∀ s : Points K T.toGrp, ∃ b, s ≫ a.hom.hom = C.point b)
    (hj : (torusCentralizer a).IsRepresentedBy j)
    (x : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) :
    ∃ y : Points K H, y ≫ j.hom.hom = C.point x := by
  have hle : SubgroupFunctor.range C.torusIncl ≤ SubgroupFunctor.range ((BC).map j) := by
    rw [(hj.baseChange bK).2, ← torusCentralizer_baseChange]
    exact range_le_torusCentralizer_of_factor (A := (CommGroupScheme.baseChange bK).obj T)
      (B := C.p.toSplitPinning.torus) ((BC).map a) C.torusIncl
      (C.torusFactorHom ha hs) (C.torusFactorHom_comp ha hs)
  have hx : x ≫ C.torusIncl.hom.hom ∈ (SubgroupFunctor.range C.torusIncl).carrier _ :=
    SubgroupFunctor.mem_range.mpr ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := SubgroupFunctor.mem_range.mp (hle _ hx)
  refine ⟨Lie.affineBaseChangeEquiv F K H K y, ?_⟩
  rw [← Lie.affineBaseChangeEquiv_target, hy, C.point_eq]

omit [IsAffineHom T.toGrp.X.hom] in
/-- The centralizer on rational points is the range of the rational points of the
scheme-theoretic centralizer. -/
theorem range_splitCentralizer (ha : IsMaximalSplitTorus a)
    (hj : (torusCentralizer a).IsRepresentedBy j) :
    (rationalPoints.map j).range = Subgroup.centralizer
      ((rationalPoints.map a).range : Set (rationalPoints C.G)) := by
  have : Infinite F := LocalField.infinite_of_isNonarchimedeanLocalField F
  have hz := (normalizerPointsInfiniteField F C.G C.redG T a ha.1).2
  have he := torusCentralizer_carrier_base a
  rw [← hj.2, hz] at he
  exact he

/-- A restricted chart containing the maximal split torus still has a maximal apartment. -/
theorem Restricts.maxApartment_of_torus {M : Chart S P} {i : M.G ⟶ C.G} {h : S ⊆ R}
    (hi : C.Restricts M h i) (ha : IsMaximalSplitTorus a)
    (hs : ∀ s : Points K T.toGrp, ∃ b, s ≫ a.hom.hom = C.point b)
    (hin : SubgroupFunctor.range a ≤ SubgroupFunctor.range i) : M.MaxApartment := by
  have hr : (SubgroupFunctor.range i).IsRepresentedBy i := ⟨hi.closed.mono_overHom, rfl⟩
  obtain ⟨a', ha', hc⟩ := ha.exists_lift hr hi.closed hin
  refine ⟨T, inferInstance, a', ha', fun s => ?_⟩
  obtain ⟨b, hb⟩ := hs s
  obtain ⟨b', hb', -⟩ := hi.torus b
  have : Mono i.hom.hom := hi.closed.mono_overHom
  refine ⟨b', (cancel_mono i.hom.hom).mp ?_⟩
  rw [hb', ← hb, ← hc, Grp.comp_hom_hom, Category.assoc]

/-- A generic cocharacter vanishes precisely on the roots of the minimal Levi. -/
theorem Realizes.generic_pairing_eq_zero (ht : C.Realizes t) (ha : IsMaximalSplitTorus a)
    (hs : ∀ s : Points K T.toGrp, ∃ b, s ≫ a.hom.hom = C.point b)
    {ν : cocharacterLattice T} (hν : IsGenericCocharacter a ν) (b : R) :
    latticePairing T (C.restrict ha hs (D.datum.root b)) ν = 0 ↔ b.val ∈ t.minimalRoots := by
  rw [ht.mem_minimalRoots_iff ha hs, and_iff_right b.property]
  constructor
  · intro h
    by_contra hn
    exact hν _ ((C.mem_relativeRoots_iff ha hs _).mpr ⟨hn, b, b.property, rfl⟩) h
  · intro h
    rw [h, map_zero, LinearMap.zero_apply]

open Dynamic.Affine in
/-- Realize the centralizer as a restricted chart with the minimal root set, keeping the
embedding to identify the centralizer on rational points. -/
theorem Realizes.exists_minimalChart (ht : C.Realizes t) (ha : IsMaximalSplitTorus a)
    (hs : ∀ s : Points K T.toGrp, ∃ b, s ≫ a.hom.hom = C.point b) :
    ∃ (M : Chart t.minimalRoots P) (i : M.G ⟶ C.G),
      C.Restricts M (fun _ h => h.1) i ∧ (torusCentralizer a).IsRepresentedBy i ∧
      M.MaxApartment ∧ (rationalPoints.map i).range = Subgroup.centralizer
        ((rationalPoints.map a).range : Set (rationalPoints C.G)) := by
  have := C.redG.smooth
  have := C.redG.connectedSpace
  obtain ⟨ν, hν⟩ := ha.1.1.exists_genericCocharacter a
  let ψ := CommGroupScheme.groupHom ν ≫ a
  have he : Dynamic.centralizer ψ = torusCentralizer a :=
    ha.1.1.dynamicCentralizer_eq_torusCentralizer a ν hν
  have hc := isClosedSubgroup_centralizerHom ψ
  have : IsAffineHom (centralizerScheme ψ).X.hom := hc.isAffineHom
  have hd := isRepresentedBy_centralizerHom ψ
  have hj : (torusCentralizer a).IsRepresentedBy (centralizerHom ψ) := he ▸ hd
  have hsub : C.Subsystem t.minimalRoots (centralizerHom ψ) := by
    refine ⟨fun _ h => h.1, hc, dynamicCentralizerReductive F C.G C.redG ψ _ _ hc hd,
      point_mem_splitCentralizer ha hs hj, fun X z => ?_⟩
    rw [mem_range_of_represented_iff hd, (C.inApartment_restrict ha hs ν).mem_centralizer_iff]
    apply forall_congr'
    intro b
    exact imp_congr_left (not_congr (ht.generic_pairing_eq_zero ha hs hν b))
  obtain ⟨M, e, hi⟩ := subsystemChart ht hsub
  have hr : (torusCentralizer a).IsRepresentedBy (e.hom ≫ centralizerHom ψ) :=
    ⟨hi.closed.mono_overHom, (SubgroupFunctor.range_iso_comp e _).trans hj.2⟩
  refine ⟨M, _, hi, hr, hi.maxApartment_of_torus ha hs ?_, range_splitCentralizer ha hr⟩
  rw [hr.2]
  exact range_le_torusCentralizer a

end Langlands.Endoscopy.Weighted.Facet.Chart
