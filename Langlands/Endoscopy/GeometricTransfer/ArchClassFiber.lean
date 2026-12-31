import Langlands.Endoscopy.GeometricTransfer.ArchJordan

/-! # Transfer over a semisimple class parameter -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer
open Langlands.GroupScheme HaarLine
open SimultaneousTransfer Transfer.Archimedean Weighted.OrbitalGerm
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

universe u

namespace ArchIntegrals
namespace Parameters

variable {F : Type u} [RCLike F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} {E : Auxiliary θ φ} {N : NormData α θ}
  [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  {D : SourceData α} {M : Neutral D} {S : StableData E}
  {V W : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
  [ChartedSpace W (rationalPoints J)] [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)]
  {h : SourceConverges D V} {k : StableConverges S W}
  {R : ∀ δ : N.rows E, N.Representatives E δ.val}
  {T : ∀ p : Regular φ, StableRepresentatives φ p} {b : N.Pairs E → ℂˣ}
  {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- A source parameter and its full norm fiber on realized semisimple target classes.
There need not be a rational source point with this parameter. The relation `rel`
specifies the target classes, independently of the strongly regular rows. -/
structure ClassFiber (C : Parameters N E V W P Q) (O : Set (rationalPoints G))
    (U : Set (rationalPoints H))
    (rel : rationalPoints H → rationalPoints H → Prop := geometricConjugate θ) where
  value : P
  source : JordanParameter α C.src
  target : JordanParameter θ C.tgt
  source_iff : ∀ s, s ∈ O ↔ TwistedSemisimple α s ∧ C.src s = value
  target_iff : ∀ t, t ∈ U ↔ TwistedSemisimple θ t ∧ C.norm (C.tgt t) = value
  finite : (C.norm ⁻¹' {value} ∩ C.tgt '' {t | TwistedSemisimple θ t}).Finite
  classes : ∀ t u, TwistedSemisimple θ t → TwistedSemisimple θ u →
    (rel t u ↔ C.tgt t = C.tgt u)

namespace ClassFiber
variable {C : Parameters N E V W P Q} {O : Set (rationalPoints G)} {U : Set (rationalPoints H)}
  {rel : rationalPoints H → rationalPoints H → Prop} (A : C.ClassFiber O U rel)

section
omit [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)] [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)]
omit [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]

theorem image : C.tgt '' U = C.norm ⁻¹' {A.value} ∩ C.tgt '' {t | TwistedSemisimple θ t} := by
  ext q
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨hs, hn⟩ := (A.target_iff t).mp ht
    exact ⟨hn, t, hs, rfl⟩
  · rintro ⟨hn, t, hs, rfl⟩
    exact ⟨t, (A.target_iff t).mpr ⟨hs, hn⟩, rfl⟩

include A in
theorem finite_image : (C.tgt '' U).Finite := A.image.symm ▸ A.finite

include A in
theorem finite_classes : ∃ R ⊆ U, R.Finite ∧ ∀ t,
    t ∈ U ↔ TwistedSemisimple θ t ∧ ∃ r ∈ R, rel r t := by
  obtain ⟨R, hR, hfin, he⟩ := (Set.exists_subset_image_finite_and
    (f := C.tgt) (s := U) (p := fun Y => Y = C.tgt '' U)).mp
      ⟨_, Set.Subset.rfl, A.finite_image, rfl⟩
  refine ⟨R, hR, hfin, fun t => ?_⟩
  constructor
  · intro ht
    have hs := ((A.target_iff t).mp ht).1
    have hq : C.tgt t ∈ C.tgt '' R := he.symm ▸ mem_image_of_mem C.tgt ht
    obtain ⟨r, hr, eq⟩ := hq
    exact ⟨hs, r, hr, (A.classes r t ((A.target_iff r).mp (hR hr)).1 hs).mpr eq⟩
  · rintro ⟨hs, r, hr, eq⟩
    obtain ⟨hs', hn⟩ := (A.target_iff r).mp (hR hr)
    exact (A.target_iff t).mpr ⟨hs, (A.classes r t hs' hs).mp eq ▸ hn⟩

theorem maps : MapsTo C.norm (C.tgt '' U) {A.value} := by
  rintro _ ⟨t, ht, rfl⟩
  exact ((A.target_iff t).mp ht).2

theorem source_mem (s) (hs : TwistedSemisimple α s) : s ∈ O ↔ C.src s ∈ ({A.value} : Set P) :=
  (A.source_iff s).trans (and_iff_right hs)

include A in
theorem target_mem (t) (ht : TwistedSemisimple θ t) : t ∈ U ↔ C.tgt t ∈ C.tgt '' U :=
  ⟨mem_image_of_mem C.tgt, fun h => (A.target_iff t).mpr ⟨ht, A.maps h⟩⟩

end

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ Q]
  (L : I D M V h →L[ℂ] SI S W k T)
  (ht : (matching N D M S V W h k R T b).IsTransfer L.toLinearMap)
  (hc : ∀ g, Continuous (fun p => stable S W k T p g)) (hd : Dense (N.rows E))
  (dh : Measure (rationalPoints H)) [dh.IsHaarMeasure]

/-- Geometric transfer with full norm fiber and dual measure lines. -/
def transferGeom : stableOver S W k T U ⊗[ℂ] DualMes (rationalPoints H) →ₗ[ℂ]
    sourceOver D M V h O ⊗[ℂ] DualMes (rationalPoints G) :=
  C.measuredOver L ht hc hd (finite_singleton A.value) A.finite_image A.maps A.source A.target
    A.source_mem A.target_mem dh

theorem pairing (d : stableOver S W k T U ⊗[ℂ] DualMes (rationalPoints H))
    (f : I D M V h ⊗[ℂ] Mes (rationalPoints G)) :
    HaarLine.pairing (D := ↥(sourceOver D M V h O)) (V := I D M V h) D.dg
      ((invariant D M V h).pairMap (sourceOver D M V h O)) (A.transferGeom L ht hc hd dh d) f =
    HaarLine.pairing (D := ↥(stableOver S W k T U)) (V := SI S W k T) dh
      ((stableSpace S W k T).pairMap (stableOver S W k T U)) d (measuredTests L dh f) :=
  C.measuredOver_pairing L ht hc hd (finite_singleton A.value) A.finite_image A.maps A.source A.target
    A.source_mem A.target_mem dh d f

end ClassFiber
end Parameters
end ArchIntegrals
end Langlands.Endoscopy.GeometricTransfer
