import Langlands.Endoscopy.SimultaneousTransfer.LeviNormDet
import Langlands.Endoscopy.SimultaneousTransfer.TransitionClass
import Langlands.Endoscopy.SimultaneousTransfer.TransitionRows

/-! # Norm transport along isomorphisms of twisted charts -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme GaloisPointComparison
open scoped PointInstances
open private Langlands.Endoscopy.MW.LeviNorm.move Langlands.Endoscopy.MW.LeviNorm.Inclusion.geom_mul
  from Langlands.Endoscopy.MW.LeviNormProof

universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 80000

variable {F : Type u} [Field F] {G H K J V : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} {σ : K ≅ K} {ψ : V ≅ V}

namespace ChartIso

/-- The affine formula on points, as an equivalence. -/
def mapEquiv (I : ChartIso θ σ) : rationalPoints H ≃ rationalPoints K :=
  (rationalPoints.mapEquiv I.group).toEquiv.trans (Equiv.mulRight I.offset)

theorem mapEquiv_apply (I : ChartIso θ σ) (p : rationalPoints H) : I.mapEquiv p = I.map p := rfl

/-- Isomorphisms are a special case of the translated inclusions in a norm square. -/
def normInclusion (I : ChartIso θ σ) : MW.LeviNorm.Inclusion σ θ :=
  ⟨I.group.hom, I.offset, I.transports⟩

theorem geometric_map (I : ChartIso θ σ) (p : rationalPoints (geometricGroup H)) :
    I.normInclusion.geometric p = I.baseChange.map p := by
  change _ = I.normInclusion.linear p * rationalExtend F (AlgebraicClosure F) K I.offset
  rw [rationalExtend_eq_baseChangeBasePoint]
  rfl

/-- A change of target or of auxiliary data can leave the source coordinates fixed. -/
def refl (α : G ≅ G) : ChartIso α α where
  group := Iso.refl _
  offset := 1
  transports := by rw [adjointAt, Iso.trans_hom, innerIso_one_hom, Category.comp_id,
    Iso.refl_hom, Category.comp_id, Category.id_comp]

theorem refl_map (p : rationalPoints G) : (refl α).map p = p := by
  rw [map, refl, rationalPoints.map_apply, Iso.refl_hom, Grp.id_hom_hom, Category.comp_id, mul_one]

theorem regular_iff (L : ChartIso α α) (p : rationalPoints G) :
    Nonempty (RegularModel α p) ↔ Nonempty (RegularModel α (L.map p)) := by
  constructor
  · rintro ⟨m⟩
    refine ⟨m.transport L.group.symm ?_⟩
    apply (cancel_mono L.group.hom).mp
    rw [Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.assoc, L.adjointAt_comp, Iso.inv_hom_id_assoc]
  · rintro ⟨m⟩
    exact ⟨m.transport L.group (L.adjointAt_comp p)⟩

private theorem conjugator (I : ChartIso θ σ) (x y : rationalPoints (geometricGroup K)) :
    ∃ a, x * I.normInclusion.linear a = y := by
  obtain ⟨a, ha⟩ := (rationalPoints.mapEquiv I.baseChange.group).surjective (x⁻¹ * y)
  change I.normInclusion.linear a = x⁻¹ * y at ha
  exact ⟨a, by rw [ha, mul_inv_cancel_left]⟩

variable [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom K.X.hom]
  {L : ChartIso α α} {I : ChartIso θ σ} {N : NormData α θ} {n : NormData α σ}

/-- The same norm diagram in two systems of coordinates. -/
def Aligns (L : ChartIso α α) (I : ChartIso θ σ) (N : NormData α θ) (n : NormData α σ) : Prop :=
  MW.LeviNorm.Aligned L.normInclusion I.normInclusion N.chart n.chart

namespace Aligns

/-- Both conjugators and the common parameter can be lifted, including
at singular geometric points. -/
theorem geometric (h : Aligns L I N n) (δ : rationalPoints (geometricGroup H))
    (p : rationalPoints (geometricGroup G)) :
    N.chart.Related δ p ↔ n.chart.Related (I.baseChange.map δ) (L.baseChange.map p) := by
  rw [← geometric_map, ← geometric_map]
  refine ⟨(show MW.LeviNorm.Aligned _ _ _ _ from h).related, ?_⟩
  obtain ⟨s, r, x, y, u, hξ, hs, hr, he, he'⟩ := h
  rintro ⟨v, b, d, hb, hd⟩
  obtain ⟨t, ht⟩ := s.surjective (v * u⁻¹)
  obtain ⟨a, ha⟩ := L.conjugator x b
  obtain ⟨c, hc⟩ := I.conjugator y d
  have hv : s t * u = v := by rw [ht, inv_mul_cancel_right]
  refine ⟨t, a, c, L.baseChange.map_injective ?_, I.baseChange.map_injective ?_⟩
  · rw [← geometric_map, ← geometric_map, ← Langlands.Endoscopy.MW.LeviNorm.move
      (Langlands.Endoscopy.MW.LeviNorm.Inclusion.geom_mul L.normInclusion)
      L.normInclusion.geom_conj hs he t a, hv, ha, hb]
  · rw [← geometric_map, ← geometric_map, ← Langlands.Endoscopy.MW.LeviNorm.move
      (Langlands.Endoscopy.MW.LeviNorm.Inclusion.geom_mul I.normInclusion)
      I.normInclusion.geom_conj hr he' (N.chart.ξPoints t) c, hξ, ← map_mul, hv, hc, hd]

omit [IsAffineHom H.X.hom] [IsAffineHom K.X.hom] in
private theorem extended (I : ChartIso θ σ) (p : rationalPoints H) :
    I.baseChange.map (baseChangeBasePoint (toAlgebraicClosure F) H p) =
      baseChangeBasePoint (toAlgebraicClosure F) K (I.map p) := by
  have h := I.baseChange_map_ext p
  rw [rationalExtend_eq_baseChangeBasePoint, rationalExtend_eq_baseChangeBasePoint] at h
  exact h

theorem related (h : Aligns L I N n) (δ : rationalPoints H) (p : rationalPoints G) :
    N.Related δ p ↔ n.Related (I.map δ) (L.map p) := by
  rw [NormData.Related, NormData.Related, h.geometric, extended, extended]

/-- Strong regularity is read from a geometric source match even for
targets with no rational source match. -/
theorem strong (h : Aligns L I N n) (δ : rationalPoints H) :
    N.Strong δ ↔ n.Strong (I.map δ) := by
  unfold NormData.Strong NormChart.Strong
  rw [← extended]
  constructor
  · rintro ⟨p, hp, hr⟩
    exact ⟨L.baseChange.map p, (h.geometric _ _).mp hp, (L.baseChange.regular_iff p).mp hr⟩
  · rintro ⟨q, hq, hr⟩
    obtain ⟨p, rfl⟩ := L.baseChange.mapEquiv.surjective q
    exact ⟨p, (h.geometric _ _).mpr hq, (L.baseChange.regular_iff p).mpr hr⟩

theorem det (h : Aligns L I N n) : N.det = n.det := by
  apply (algebraMap F (AlgebraicClosure F)).injective
  rw [N.descends, n.descends]
  refine (LeviMatching.twistDet_of_aligned ?_ (show MW.LeviNorm.Aligned _ _ _ _ from h)).symm
  change IsClosedImmersion L.group.hom.hom.hom.left
  have : IsIso L.group.hom.hom.hom.left :=
    Functor.map_isIso (Grp.forget _ ⋙ Over.forget _) L.group.hom
  infer_instance

variable {E : Auxiliary θ φ} {B : Auxiliary σ ψ}

theorem rows (h : Aligns L I N n) {p : Regular φ} {q : Regular ψ} (hp : I.paired E B p q) :
    p ∈ N.rows E ↔ q ∈ n.rows B := by
  change N.Strong _ ↔ n.Strong _
  rw [h.strong, hp.1]

theorem locus (h : Aligns L I N n) {p : Regular φ} {q : Regular ψ} (hp : I.paired E B p q)
    (x : rationalPoints G) : x ∈ N.locus E p ↔ L.map x ∈ n.locus B q := by
  simp only [NormData.locus, Set.mem_ofPred_eq, h.rows hp, L.regular_iff x,
    h.related (E.project p.val) x, hp.1]

end Aligns
end ChartIso

namespace Transition
variable [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom K.X.hom]
  {E : Auxiliary θ φ} {B : Auxiliary σ ψ} {N : NormData α θ} {n : NormData α σ}
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left] [IsAffine K.X.left] [IsAffine V.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType K.X.hom]
  {D : Source α} {S : Stable E} {T : Stable B}
  {A : Factors N D S} {a : Factors n D T} {C : Transition S T} {I : ChartIso θ σ}

/-- For a change of auxiliary charts with fixed source, only the factor
comparisons remain after alignment. -/
theorem normalization_of_aligned (h : (ChartIso.refl α).Aligns I N n)
    (ratio : ∀ x y, Linked I (N := N) (n := n) (E := E) (B := B) x y →
      ∀ r z, Linked I r z →
        a.relative.relative y z = C.weight x.val.1.val y.val.1.val *
          (C.weight r.val.1.val z.val.1.val)⁻¹ * A.relative.relative x r)
    (anchor : (∃ x y, Linked I (N := N) (n := n) (E := E) (B := B) x y) →
      ∃ x y, Linked I x y ∧ a.Δ y = C.weight x.val.1.val y.val.1.val * A.Δ x) :
    Normalization A a C I where
  det := h.det
  strong _ _ hp := (h.rows hp).mpr
  locus _ _ hp _ := Set.ext fun x => by simpa only [ChartIso.refl_map] using h.locus hp x
  ratio := ratio
  anchor := anchor

end Transition
end Langlands.Endoscopy.SimultaneousTransfer
