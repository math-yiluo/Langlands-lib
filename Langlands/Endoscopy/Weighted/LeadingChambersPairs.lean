import Langlands.Endoscopy.Weighted.LeadingChambers
import Langlands.Endoscopy.Weighted.FacetChamberDictionary
import Langlands.Endoscopy.Weighted.FacetApartmentParabolic

/-! # Parabolic pairs at an aligned centralizer -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard GMFamily
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie RealInnerProductSpace

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

section Inclusion

variable {G G' L L' : GroupScheme (Spec (CommRingCat.of F))}
  {B : IntegralModel ↥𝒪[F] F G} {B' : IntegralModel ↥𝒪[F] F G'}
  {j : G' ⟶ G} {i : L ⟶ G} {i' : L' ⟶ G'}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem factor_comap (hi : IsClosedSubgroup i)
    (h : SubgroupFunctor.range i' ≤ (SubgroupFunctor.range i).comap j) :
    ∃ m : L' ⟶ L, m ≫ i = i' ≫ j := by
  have hle : SubgroupFunctor.range (i' ≫ j) ≤ SubgroupFunctor.range i := by
    intro U x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    rw [Grp.comp_hom_hom, ← Category.assoc]
    exact h _ (SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩)
  have hrep : (SubgroupFunctor.range i).IsRepresentedBy i := ⟨hi.mono_overHom, rfl⟩
  exact ⟨_, hrep.factorHom_comp _ hle⟩

/-- A map of Levis with compatible inclusions and containment of parabolics gives a
parabolic pair. The Levi square inside the parabolics follows by cancellation. -/
def ParabolicPair.ofContainment (Q : LocalParabolic B i) (Q' : LocalParabolic B' i')
    (m : L' ⟶ L) (hm : m ≫ i = i' ≫ j)
    (h : SubgroupFunctor.range Q'.p ≤ (SubgroupFunctor.range Q.p).comap j) :
    ParabolicPair B B' j i i' where
  Q := Q
  Q' := Q'
  levi := m
  parabolic := (factor_comap Q.parabolic.isClosedSubgroup h).choose
  map_parabolic := (factor_comap Q.parabolic.isClosedSubgroup h).choose_spec
  map_levi := by
    have : Mono Q.p := (Grp.forget _).mono_of_mono_map Q.parabolic.isClosedSubgroup.mono_overHom
    apply (cancel_mono Q.p).mp
    rw [Category.assoc, (factor_comap Q.parabolic.isClosedSubgroup h).choose_spec,
      ← Category.assoc, Q'.inclusion, Category.assoc, Q.inclusion, hm]

end Inclusion

namespace Facet

variable {D : BasedDatum.{i,x,y}} {I R S T U q : Set D.I} {k : Type r} [Field k] [Finite k]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I} {t : Transport R k}
  {v₀ : ToralPoint D ℚ} {d : ℚ} {Z : ToralPoint D (AlgebraicClosure k)}
  {Y : Inherited t S W v₀ e P} {o : Y.LeadingInput d Z}
  {u : Transport T k} {w₀ : ToralPoint D ℚ} {H : Inherited.Centralized o u w₀}
  {s : Transport R k} {g : GeometricLie.Points (SeparableClosure F) Y.M.G} {l : T ⊆ R}

local notation "GmF" => GroupScheme.Gm (Spec (CommRingCat.of F))

/-- A rechart by a point centralizing the cocharacter preserves its pairing. -/
theorem Chart.InApartment.rechart_of_centralizer {C : Chart R P}
    {ν : (GmF).toGrp ⟶ C.G} {w : D.X →ₗ[ℤ] ℤ} (h : C.InApartment ν w)
    {z : GeometricLie.Points (SeparableClosure F) C.G}
    (hz : z ∈ (Dynamic.centralizer ν).carrier _) : (C.rechart z).InApartment ν w := by
  rw [← torusCentralizer_gm_eq_dynamicCentralizer] at hz
  intro x
  obtain ⟨b, hb, he⟩ := h x
  refine ⟨b, ?_, he⟩
  have hc := (hz _ (𝟙 _) x).eq
  rw [Category.id_comp] at hc
  rw [C.rechart_point, ← hb, hc, mul_inv_cancel_right]

namespace Inherited.Centralized.Aligned

variable (h : H.Aligned l s g)
include h

/-- The same cocharacter cuts out the two parabolics and their Levi subgroups, with the
cocharacter in the centralizer obtained by lifting from the recharted apartment. -/
theorem comap_pair {L : Chart U P} {L' : Chart (U ∩ T) P}
    {i : L.G ⟶ Y.C.G} {i' : L'.G ⟶ H.H.C.G} {hU : U ⊆ R}
    (hi : Y.C.Restricts L hU i) (hi' : H.H.C.Restricts L' Set.inter_subset_right i')
    (hS : S ⊆ U) (Q : LocalParabolic Y.base.model i) (Q' : LocalParabolic H.H.base.model i')
    (hsign : ∀ a ∈ T, 0 ≤ hi.pairing Q (D.datum.root a) ↔ 0 ≤ hi'.pairing Q' (D.datum.root a)) :
    SubgroupFunctor.range Q'.p = (SubgroupFunctor.range Q.p).comap H.j ∧
    SubgroupFunctor.range i' = (SubgroupFunctor.range i).comap H.j := by
  obtain ⟨ν, hν, hp, hc⟩ := hi.exists_cocharacter Q
  obtain ⟨ν', hν', hp', hc'⟩ := hi'.exists_cocharacter Q'
  have hz : ∀ a : S, hi.pairing Q (D.datum.root a) = 0 := fun a =>
    (hi.pairing_root_eq_zero_iff Q (Y.sub a.property)).mpr (hS a.property)
  have hg := Y.levi.le_centralizer hν hz _ (SubgroupFunctor.mem_range.mpr ⟨g, rfl⟩)
  have hr := hν.rechart_of_centralizer hg
  have hl := h.restricts.inApartment_lift hr
  have hlp := (hl.parabolic_eq_iff hν').mpr hsign
  have hlc := hl.centralizer_eq hν' (by
    intro a ha
    rw [hi.pairing_root_eq_zero_iff Q (l ha), hi'.pairing_root_eq_zero_iff Q' ha]
    exact ⟨fun h => ⟨h, ha⟩, And.left⟩)
  constructor
  · rw [hp'.2, ← hlp, Dynamic.parabolic_eq_comap_of_isClosedSubgroup _ H.j H.ambient_closed,
      h.restricts.apartmentLift_comp hr, hp.2]
  · rw [← hc', ← hlc, Dynamic.centralizer_eq_comap_of_isClosedSubgroup _ H.j H.ambient_closed,
      h.restricts.apartmentLift_comp hr, hc]

/-- Intersecting both root lists with the centralizer roots yields a parabolic pair.
Its map of Levis commutes with both the lower and the upper inclusions. -/
theorem exists_face_pair (J : Y.Parabolic U q) (K : H.H.Parabolic (U ∩ T) (q ∩ T)) :
    ∃ A : ParabolicPair Y.base.model H.H.base.model H.j J.l K.l,
      A.Q = J.Q ∧ A.Q' = K.Q ∧ H.i ≫ J.j = K.j ≫ A.levi ∧ A.levi ≫ J.l = K.l ≫ H.j := by
  have hsign : ∀ a ∈ T, 0 ≤ J.restricts.pairing J.Q (D.datum.root a) ↔
      0 ≤ K.restricts.pairing K.Q (D.datum.root a) := by
    intro a ha
    exact (J.mem_roots_iff ⟨a, l ha⟩).symm.trans
      ((show a ∈ q ↔ a ∈ q ∩ T from ⟨fun hq => ⟨hq, ha⟩, And.left⟩).trans
        (K.mem_roots_iff ⟨a, ha⟩))
  obtain ⟨hp, hc⟩ := h.comap_pair J.restricts K.restricts J.contains J.Q K.Q hsign
  obtain ⟨m, hm⟩ := factor_comap J.restricts.closed hc.le
  refine ⟨ParabolicPair.ofContainment J.Q K.Q m hm hp.le, rfl, rfl, ?_, hm⟩
  change H.i ≫ J.j = K.j ≫ m
  have : Mono J.l := (Grp.forget _).mono_of_mono_map J.restricts.closed.mono_overHom
  apply (cancel_mono J.l).mp
  rw [Category.assoc, J.inclusion, Category.assoc, hm, ← Category.assoc K.j, K.inclusion, H.square]

end Inherited.Centralized.Aligned

variable [FiniteDimensional ℝ V]

/-- At any point of the chamber of a parabolic, testing nonnegativity of a root is the same
as testing nonnegativity of the integral pairing defining the parabolic. -/
theorem Inherited.chamberOf_nonneg (Q : LocalParabolic Y.base.model Y.i) {z : t.flat e ∅}
    (hz : Y.chamberOf Q = posSet (t.rootVectors e R) z) {a : D.I} (ha : a ∈ R) :
    0 ≤ Y.levi.pairing Q (D.datum.root a) ↔ 0 ≤ ⟪t.rootVector e a, z⟫ := by
  obtain ⟨b, hb, hba⟩ := Y.C.neg_mem_roots a ha
  have htest : ∀ x : t.flat e ∅, t.rootVector e b ∈ posSet (t.rootVectors e R) x ↔
      0 < ⟪t.rootVector e b, x⟫ := by
    intro x
    refine ⟨fun h => (mem_posSet.mp h).2, fun h => mem_posSet.mpr ⟨?_, h⟩⟩
    refine (t.mem_rootVectors e).mpr ⟨?_, b, hb, rfl⟩
    intro hzero
    rw [hzero, inner_zero_left] at h
    exact (lt_irrefl _ h)
  unfold Inherited.chamberOf at hz
  have hpos := (htest _).symm.trans ((Finset.ext_iff.mp hz _).trans (htest z))
  rw [Transport.inner_flatDirection, hba, map_neg, t.rootVector_neg e hba, inner_neg_left,
    Int.cast_neg, neg_pos, neg_pos, Int.cast_lt_zero] at hpos
  simpa only [not_lt] using not_congr hpos

/-- Two chambers tested by the same real cocharacter in the two apartments have
compatible parabolic inclusions. -/
theorem Inherited.Centralized.Aligned.exists_chamber_map (h : H.Aligned l s g)
    (Q : LocalParabolic Y.base.model Y.i) (Q' : LocalParabolic H.H.base.model H.H.i)
    {z : t.flat e ∅} {z' : u.flat e ∅} (he : z.val = z'.val)
    (hz : Y.chamberOf Q = posSet (t.rootVectors e R) z)
    (hz' : H.H.chamberOf Q' = posSet (u.rootVectors e T) z') :
    ∃ p : Q'.P ⟶ Q.P, Q'.l ≫ p = H.i ≫ Q.l ∧ p ≫ Q.p = Q'.p ≫ H.j := by
  have hsign : ∀ a ∈ T, 0 ≤ Y.levi.pairing Q (D.datum.root a) ↔
      0 ≤ H.H.levi.pairing Q' (D.datum.root a) := by
    intro a ha
    rw [Inherited.chamberOf_nonneg Q hz (l ha), Inherited.chamberOf_nonneg Q' hz' ha,
      Transport.inner_rootVector, Transport.inner_rootVector, he]
  have hp := (h.comap_pair Y.levi H.H.levi Set.Subset.rfl Q Q' hsign).1
  let A := ParabolicPair.ofContainment Q Q' H.i H.square.symm hp.le
  exact ⟨A.parabolic, A.map_levi, A.map_parabolic⟩

end Facet
end Langlands.Endoscopy.Weighted
