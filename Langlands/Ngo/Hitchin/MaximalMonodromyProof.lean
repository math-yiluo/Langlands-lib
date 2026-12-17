import Langlands.Ngo.Hitchin.MaximalMonodromy
import Langlands.AlgebraicGeometry.ClosedRationalPoints
import Langlands.AlgebraicGeometry.Picard.TranslationInvariantH0VanishingProof
import Langlands.Topology.FrontierStratificationProof

/-! # Wall zeros and the greatest monodromy label -/

open CategoryTheory AlgebraicGeometry TopologicalSpace
open Langlands.Scheme.Modules (structureSheaf)
open Langlands.SchemeModule Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard

universe u v

namespace Langlands.Ngo.Hitchin

variable {k : Type u} [Field k] {X C : Over (Spec (CommRingCat.of k))}

/-- Riemann–Roch gives a section whose trivialization open is nonempty and proper. -/
private theorem exists_partial_frame [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    [GeometricallyConnected X.hom] (D : LineBundle X.left)
    (hd : 2 * (Curve.genus X : ℤ) < Curve.degree X D) :
    ∃ t : GlobalSections D.obj, trivializationOpen D.obj t ≠ ⊥ ∧
      trivializationOpen D.obj t ≠ ⊤ := by
  let : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  have hdim := Curve.h_zero_eq X D (by omega)
  have hpos : 0 < Curve.h X D 0 := by omega
  have : Nontrivial (Scheme.Modules.H D.obj 0) := Module.nontrivial_of_finrank_pos (R := k) hpos
  obtain ⟨σ, hσ⟩ := Scheme.Modules.exists_ne_zero_of_nontrivial_H_zero D.obj
  obtain ⟨t, ht⟩ := (sectionHomEquiv D.obj).surjective σ
  change sectionHom D.obj t = σ at ht
  refine ⟨t, fun hb => ?_, fun ht' => ?_⟩
  · have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
    have : IsReduced X.left := SmoothReducedProof.isReduced_of_smooth_over_field k _ X.hom
    exact hσ (ht.symm.trans ((sectionHom_eq_zero_iff D.obj t).mpr
      (D.eq_zero_of_trivializationOpen_eq_bot t hb)))
  · have := isIso_sectionHom_of_trivializationOpen_eq_top D.obj t ht'
    have hz : Curve.degree X D = 0 :=
      (Scheme.Modules.degree_congr k (asIso (sectionHom D.obj t)).symm).trans
        (Scheme.Modules.degree_unit k)
    omega

/-- A section with nonempty proper trivialization open obstructs triviality after
surjective pullback to a scheme whose global functions form a field. -/
private theorem pullback_nontrivial {Y Z : Scheme.{u}} (p : Y ⟶ Z) [Surjective p]
    (hΓ : IsField Γ(Y, ⊤)) (L : LineBundle Z) (t : GlobalSections L.obj)
    (hb : trivializationOpen L.obj t ≠ ⊥) (ht : trivializationOpen L.obj t ≠ ⊤)
    (e : (Scheme.Modules.pullback p).obj L.obj ≅ structureSheaf Y) : False := by
  let g : Γ(Y, ⊤) := e.hom.app ⊤ (pullbackSection p L.obj t)
  have hg : trivializationOpen (structureSheaf Y) g = p ⁻¹ᵁ trivializationOpen L.obj t :=
    (trivializationOpen_mapIso e _).trans (lineBundlePullbackSectionOpen Z Y p L t)
  have hinj : Function.Injective (fun U : Z.Opens => p ⁻¹ᵁ U) := by
    intro U V h
    exact Opens.ext (Set.preimage_injective.mpr p.surjective (congrArg SetLike.coe h))
  by_cases h : g = 0
  · rw [h] at hg
    exact hb (hinj (hg.symm.trans (trivializationOpen_zero (LineBundle.trivial Y))))
  · obtain ⟨b, hgb⟩ := hΓ.mul_inv_cancel h
    have hu := trivializationOpen_structureSheaf_of_isUnit (IsUnit.of_mul_eq_one b hgb)
    exact ht (hinj (hg.symm.trans hu))

/-- A section of a nontrivial line bundle over an algebraically closed field
has a rational zero on a scheme locally of finite type. -/
private theorem exists_rational_zero [IsAlgClosed k] [LocallyOfFiniteType C.hom]
    (L : LineBundle C.left) (hn : (L.obj ≅ structureSheaf C.left) → False)
    (s : structureModule C.left ⟶ L.obj) :
    ∃ y : Spec (CommRingCat.of k) ⟶ C.left,
      y ≫ C.hom = 𝟙 _ ∧ (Scheme.Modules.pullback y).map s = 0 := by
  obtain ⟨t, ht⟩ := (sectionHomEquiv L.obj).surjective s
  change sectionHom L.obj t = s at ht
  let U := trivializationOpen L.obj t
  have hU : U ≠ ⊤ := fun h => by
    have := isIso_sectionHom_of_trivializationOpen_eq_top L.obj t h
    exact hn (asIso (sectionHom L.obj t)).symm
  have hne : ((U : Set C.left)ᶜ).Nonempty := by
    simpa only [Set.nonempty_compl, Ne, ← Opens.coe_top, SetLike.coe_set_eq] using hU
  have : JacobsonSpace C.left := LocallyOfFiniteType.jacobsonSpace C.hom
  obtain ⟨z, hz, hzc⟩ := nonempty_inter_closedPoints hne U.isOpen.isClosed_compl.isLocallyClosed
  obtain ⟨y, hy⟩ := ClosedRationalPoints.exists_rationalPoint_of_isClosed (X := C) z hzc
  refine ⟨y.left, Over.w y, ?_⟩
  rw [← ht, ← pullbackSection_eq_zero_iff]
  apply (vanishesAlong_field_iff L y.left t (IsLocalRing.closedPoint k)).mpr
  rw [hy]
  exact hz

/-- Wall sections have rational zeros on surjective covers with a field of global
functions. In particular the source may be a singular proper integral scheme. -/
theorem wallSection_has_zero_of_isField [IsAlgClosed k] [SmoothOfRelativeDimension 1 X.hom]
    [IsProper X.hom] [GeometricallyConnected X.hom] (D : LineBundle X.left)
    (hd : 2 * (Curve.genus X : ℤ) < Curve.degree X D)
    [LocallyOfFiniteType C.hom] (hΓ : IsField Γ(C.left, ⊤))
    (f : C ⟶ X) [Surjective f.left] (s : WallSection f D) :
    ∃ y : Spec (CommRingCat.of k) ⟶ C.left,
      y ≫ C.hom = 𝟙 _ ∧ (Scheme.Modules.pullback y).map s = 0 := by
  obtain ⟨t, hb, ht⟩ := exists_partial_frame D hd
  exact exists_rational_zero (C := C) ((LineBundle.pullback f.left).obj D)
    (pullback_nontrivial f.left hΓ D t hb ht) s

/-- Every wall section has a rational zero. -/
theorem wallSection_has_zero [IsAlgClosed k] [SmoothOfRelativeDimension 1 X.hom]
    [IsProper X.hom] [GeometricallyConnected X.hom] (D : LineBundle X.left)
    (hd : 2 * (Curve.genus X : ℤ) < Curve.degree X D)
    [SmoothOfRelativeDimension 1 C.hom] [IsProper C.hom] [GeometricallyConnected C.hom]
    (f : C ⟶ X) [Surjective f.left] (s : WallSection f D) :
    ∃ y : Spec (CommRingCat.of k) ⟶ C.left,
      y ≫ C.hom = 𝟙 _ ∧ (Scheme.Modules.pullback y).map s = 0 := by
  let : C.left.Over (Spec (.of k)) := ⟨C.hom⟩
  have hΓ : IsField Γ(C.left, ⊤) := by
    let e := RingEquiv.ofBijective (Scheme.globalSectionsRingHom k (X := C.left))
      (Curve.constants C).bijective_globalSectionsRingHom
    exact e.symm.toMulEquiv.isField (Field.toIsField k)
  exact wallSection_has_zero_of_isField D hd hΓ f s

/-- Meeting the walls attains the inertia bound and the full stabilizer, and
monotonicity then gives this pair on the greatest stratum. -/
theorem maximalMonodromy : MaximalMonodromyStatement.{u,v} := by
  intro k _ _ X _ _ _ D hd C _ _ _ f _
  have hzero := wallSection_has_zero D hd f
  refine ⟨hzero, ?_⟩
  intro G _ ρ H R hR hfix x hI P
  have : ConnectedSpace C.left := GeometricallyConnected.connectedSpace_of_subsingleton C.hom
  have hcomp : connectedComponent x = Set.univ := PreconnectedSpace.connectedComponent_eq_univ x
  have hstab : componentStabilizer ρ x = ⊤ := by
    apply top_le_iff.mp
    intro g _
    change (ρ g).asIso.hom x ∈ connectedComponent x
    rw [hcomp]
    trivial
  have hpair : P = (H, ⊤) := by
    refine Prod.ext (le_antisymm hI ?_) hstab
    rw [← hR]
    apply Subgroup.closure_mono
    intro r hr
    obtain ⟨s, hs⟩ := hfix r hr
    obtain ⟨y, hy, hys⟩ := hzero s
    refine ⟨?_, k, inferInstance, inferInstance, y, hs y hy hys, ?_⟩
    · rw [hstab]
      trivial
    · rw [hcomp]
      exact Set.subset_univ _
  refine ⟨hpair, ?_⟩
  rintro A _ S F hF hbound ⟨j, hj⟩
  obtain ⟨i, hi, -⟩ := S.exists_generic
  refine ⟨i, hi, le_antisymm (Prod.mk_le_mk.mpr ⟨hbound i, le_top⟩) ?_⟩
  rw [← hpair, ← hj]
  exact hF (hi j)

end Langlands.Ngo.Hitchin
