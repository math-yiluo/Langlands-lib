import Langlands.Stabilization.Elliptic.SL2.Measures
import Langlands.GroupScheme.SpecialLinearPointTopology
import Langlands.Endoscopy.EllipticSL2.RegularProof
import Langlands.BaseChange.RegularTransferMeasures
import Langlands.Global.AdelicGroupPolish
import Mathlib.Topology.Algebra.Group.OpenMapping

/-! # Adelic norm-one tori as centralizers of regular elliptic points of SL₂ -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.SL2

open Global TraceFormula Endoscopy.EllipticSL2 MeasureTheory
open scoped CategoryTheory.MonObj MatrixGroups

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section Conjugation

variable {R : Type*} [CommRing R]

/-- Conjugation `M ↦ g M g⁻¹` of determinant-one matrices by an invertible matrix. -/
def conjSL (g : GL (Fin 2) R) : SL(2, R) →* SL(2, R) where
  toFun M := ⟨g.val * M.val * g⁻¹.val, by
    rw [Matrix.det_mul, Matrix.det_mul, M.property, mul_one, ← Matrix.det_mul,
      Units.mul_inv, Matrix.det_one]⟩
  map_one' := by
    apply Subtype.ext
    change g.val * 1 * g⁻¹.val = 1
    simp
  map_mul' M N := by
    apply Subtype.ext
    change g.val * (M.val * N.val) * g⁻¹.val =
      g.val * M.val * g⁻¹.val * (g.val * N.val * g⁻¹.val)
    simp only [mul_assoc, Units.inv_mul_cancel_left]

theorem conjSL_val (g : GL (Fin 2) R) (M : SL(2, R)) :
    (conjSL g M).val = g.val * M.val * g⁻¹.val := rfl

theorem toGL_conjSL (g : GL (Fin 2) R) (M : SL(2, R)) :
    Matrix.SpecialLinearGroup.toGL (conjSL g M) =
      g * Matrix.SpecialLinearGroup.toGL M * g⁻¹ :=
  Units.ext rfl

theorem conjSL_mul_apply (g h : GL (Fin 2) R) (M : SL(2, R)) :
    conjSL (g * h) M = conjSL g (conjSL h M) := by
  ext1
  simp only [conjSL_val, Units.val_mul, mul_inv_rev, mul_assoc]

theorem conjSL_one_apply (M : SL(2, R)) : conjSL 1 M = M := by
  ext1
  simp [conjSL_val]

theorem conjSL_inv_conjSL (g : GL (Fin 2) R) (M : SL(2, R)) :
    conjSL g⁻¹ (conjSL g M) = M := by
  rw [← conjSL_mul_apply, inv_mul_cancel, conjSL_one_apply]

theorem conjSL_conjSL_inv (g : GL (Fin 2) R) (M : SL(2, R)) :
    conjSL g (conjSL g⁻¹ M) = M := by
  rw [← conjSL_mul_apply, mul_inv_cancel, conjSL_one_apply]

/-- Conjugation by a determinant-one matrix is conjugation in `SL₂`. -/
theorem conjSL_toGL (s M : SL(2, R)) :
    conjSL (Matrix.SpecialLinearGroup.toGL s) M = s * M * s⁻¹ := by
  apply Matrix.SpecialLinearGroup.toGL_injective
  rw [toGL_conjSL, map_mul, map_mul, map_inv]

/-- A transporter is exactly a matrix whose conjugation carries the first point to the
second. -/
theorem transports_iff {x y : SL(2, R)} {g : GL (Fin 2) R} :
    Transports x y g ↔ conjSL g x = y := by
  rw [Transports, ← toGL_conjSL]
  exact Matrix.SpecialLinearGroup.toGL_injective.eq_iff

/-- An invertible matrix whose conjugation fixes a point commutes with it. -/
theorem commute_of_conjSL_eq {g : GL (Fin 2) R} {M : SL(2, R)} (h : conjSL g M = M) :
    Commute g (Matrix.SpecialLinearGroup.toGL M) := by
  have h' := congrArg Matrix.SpecialLinearGroup.toGL h
  rw [toGL_conjSL, mul_inv_eq_iff_eq_mul] at h'
  exact h'

/-- Conjugation by a matrix commuting with a point fixes it. -/
theorem conjSL_eq_of_commute {g : GL (Fin 2) R} {M : SL(2, R)}
    (h : Commute g (Matrix.SpecialLinearGroup.toGL M)) : conjSL g M = M := by
  apply Matrix.SpecialLinearGroup.toGL_injective
  rw [toGL_conjSL, h.eq, mul_inv_cancel_right]

theorem continuous_conjSL [TopologicalSpace R] [IsTopologicalRing R] (g : GL (Fin 2) R) :
    Continuous (conjSL g) := by
  refine continuous_induced_rng.mpr ?_
  change Continuous (fun M : SL(2, R) => g.val * M.val * g⁻¹.val)
  exact (continuous_const.matrix_mul continuous_subtype_val).matrix_mul continuous_const

/-- The diagonal matrix `diag(1, -1)`, its own inverse. -/
def reflection : GL (Fin 2) R where
  val := !![1, 0; 0, -1]
  inv := !![1, 0; 0, -1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Conjugation by `diag(1, -1)` inverts the norm-one points. -/
theorem conjSL_reflection_embed {d : R} (w : Torus d) :
    conjSL reflection (embed d w) = embed d w⁻¹ := by
  ext i j
  have hinv : ((w⁻¹ : Torus d).val.val : Extension d) = star w.val.val :=
    torus_inv_eq_star w
  rw [conjSL_val, embed_val, embed_val, hinv]
  change (!![1, 0; 0, -1] * matrix d w.val.val * !![1, 0; 0, -1] :
    Matrix (Fin 2) (Fin 2) R) i j = matrix d (star w.val.val) i j
  fin_cases i <;> fin_cases j <;>
    simp [matrix_apply, Matrix.mul_apply, Fin.sum_univ_two, QuadraticAlgebra.re_star,
      QuadraticAlgebra.im_star]

/-- An invertible matrix commuting with a regular norm-one point commutes with every
norm-one point. -/
theorem conjSL_embed_of_commute {d : R} {z : Torus d} (hb : IsUnit z.val.val.im)
    {g : GL (Fin 2) R} (hg : Commute g (Matrix.SpecialLinearGroup.toGL (embed d z)))
    (w : Torus d) : conjSL g (embed d w) = embed d w := by
  obtain ⟨u, hu, -⟩ := (commute_toGL_embed_iff z hb g).mp hg
  apply conjSL_eq_of_commute
  apply Units.ext
  change g.val * matrix d w.val.val = matrix d w.val.val * g.val
  rw [← hu, ← map_mul, ← map_mul, mul_comm]

end Conjugation

section Torus

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme

variable {F : Type} [Field F] [NumberField F]

private local instance : _root_.AlgebraicGeometry.IsAffine (group F).X.left :=
  GroupScheme.SpecialLinear.isAffine_groupScheme (Fin 2) (CommRingCat.of F)

variable (F) in
/-- Matrix coordinates identify the adelic points of `SL₂` with `SL(2, 𝔸_F)` as
topological groups. -/
abbrev adelicCoordinates : AdelicGroupPoints F (group F) ≃ₜ* SL(2, Adeles F) :=
  SpecialLinear.affinePointsHomeomorph (Fin 2) (CommRingCat.of F) (CommAlgCat.of F (Adeles F))

theorem adelicCoordinates_apply (x : AdelicGroupPoints F (group F)) :
    adelicCoordinates F x = coordinates F (Adeles F) x := rfl

variable (d : F)

/-- The adelic points of the norm-one torus, embedded as multiplication matrices. -/
def torusEmbed : AdelicGroupPoints F (schemeTorus d).toGrp →* SL(2, Adeles F) :=
  (embed (algebraMap F (Adeles F) d)).comp
    (affineTorusEquiv d (CommAlgCat.of F (Adeles F))).toMonoidHom

theorem torusEmbed_apply (w : AdelicGroupPoints F (schemeTorus d).toGrp) :
    torusEmbed d w =
      embed (algebraMap F (Adeles F) d) (affineTorusEquiv d (CommAlgCat.of F (Adeles F)) w) :=
  rfl

/-- The embedding is induced by the closed immersion of group schemes. -/
theorem torusEmbed_eq (w : AdelicGroupPoints F (schemeTorus d).toGrp) :
    torusEmbed d w = coordinates F (Adeles F) (w ≫ (schemeEmbed d).hom.hom) :=
  (affinePointsEquiv_schemeEmbed d (CommAlgCat.of F (Adeles F)) w).symm

theorem continuous_torusEmbed : Continuous (torusEmbed d) := by
  have h : (torusEmbed d : AdelicGroupPoints F (schemeTorus d).toGrp → SL(2, Adeles F)) =
      adelicCoordinates F ∘ (fun w => w ≫ (schemeEmbed d).hom.hom) :=
    funext (torusEmbed_eq d)
  rw [h]
  exact (adelicCoordinates F).continuous.comp
    (GroupScheme.continuous_affinePointPostcomp _ _ _)

theorem torusEmbed_injective : Function.Injective (torusEmbed d) :=
  (embed_injective _).comp (affineTorusEquiv d _).injective

/-- The adelic points of the norm-one torus commute. -/
theorem torus_mul_comm (v w : AdelicGroupPoints F (schemeTorus d).toGrp) : v * w = w * v :=
  (affineTorusEquiv d (CommAlgCat.of F (Adeles F))).injective (by
    rw [map_mul, map_mul, mul_comm])

/-- The commutative group structure on the adelic points of the norm-one torus. -/
abbrev torusCommGroup : CommGroup (AdelicGroupPoints F (schemeTorus d).toGrp) :=
  { (inferInstance : Group (AdelicGroupPoints F (schemeTorus d).toGrp)) with
    mul_comm := torus_mul_comm d }

variable {d}

/-- Conjugating the embedded torus by `g` and reading the result as an adelic point. -/
def centralizerHom (g : GL (Fin 2) (Adeles F)) :
    AdelicGroupPoints F (schemeTorus d).toGrp →* AdelicGroupPoints F (group F) :=
  ((adelicCoordinates F).symm : SL(2, Adeles F) →* AdelicGroupPoints F (group F)).comp
    ((conjSL g).comp (torusEmbed d))

theorem coordinates_centralizerHom (g : GL (Fin 2) (Adeles F))
    (w : AdelicGroupPoints F (schemeTorus d).toGrp) :
    coordinates F (Adeles F) (centralizerHom g w) = conjSL g (torusEmbed d w) :=
  (adelicCoordinates F).apply_symm_apply _

theorem continuous_centralizerHom (g : GL (Fin 2) (Adeles F)) :
    Continuous (centralizerHom (d := d) g) :=
  (adelicCoordinates F).symm.continuous.comp
    ((continuous_conjSL g).comp (continuous_torusEmbed d))

theorem centralizerHom_injective (g : GL (Fin 2) (Adeles F)) :
    Function.Injective (centralizerHom (d := d) g) := by
  intro v w h
  apply torusEmbed_injective d
  have h' := congrArg (fun x => conjSL g⁻¹ (coordinates F (Adeles F) x)) h
  dsimp only at h'
  rwa [coordinates_centralizerHom, coordinates_centralizerHom, conjSL_inv_conjSL,
    conjSL_inv_conjSL] at h'

variable {zA : Torus (algebraMap F (Adeles F) d)} {g : GL (Fin 2) (Adeles F)}
  {x : AdelicGroupPoints F (group F)}

theorem centralizerHom_mem
    (hg : conjSL g (embed _ zA) = coordinates F (Adeles F) x)
    (w : AdelicGroupPoints F (schemeTorus d).toGrp) :
    centralizerHom g w ∈ twistedCentralizer (MonoidHom.id _) x := by
  rw [twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff]
  apply (coordinates F (Adeles F)).injective
  rw [map_mul, map_mul, ← hg, coordinates_centralizerHom, torusEmbed_apply, ← map_mul,
    ← map_mul, ← map_mul, ← map_mul, mul_comm]

theorem centralizerHom_surjective (hb : IsUnit zA.val.val.im)
    (hg : conjSL g (embed _ zA) = coordinates F (Adeles F) x)
    (c : twistedCentralizer (MonoidHom.id (AdelicGroupPoints F (group F))) x) :
    ∃ w : AdelicGroupPoints F (schemeTorus d).toGrp, centralizerHom g w = c.val := by
  have hc : c.val ∈ Subgroup.centralizer {x} := by
    rw [← twistedCentralizer_id]
    exact c.property
  rw [Subgroup.mem_centralizer_singleton_iff] at hc
  have hcomm : Commute (conjSL g⁻¹ (coordinates F (Adeles F) c.val)) (embed _ zA) := by
    have h := congrArg (fun y => conjSL g⁻¹ (coordinates F (Adeles F) y)) hc
    simp only [map_mul, ← hg, conjSL_inv_conjSL] at h
    exact h
  obtain ⟨u, hu, -⟩ := (commute_embed_iff zA hb _).mp hcomm
  refine ⟨(affineTorusEquiv d (CommAlgCat.of F (Adeles F))).symm u, ?_⟩
  apply (coordinates F (Adeles F)).injective
  rw [coordinates_centralizerHom, torusEmbed_apply, MulEquiv.apply_symm_apply, hu,
    conjSL_conjSL_inv]

/-- A transporter identifies the adelic torus with the centralizer, as topological
groups; the inverse is continuous by the open mapping theorem. -/
def centralizerEquiv [IsAffine (schemeTorus d).toGrp.X.left]
    [LocallyOfFiniteType (schemeTorus d).toGrp.X.hom]
    [LocallyOfFiniteType (group F).X.hom] (hb : IsUnit zA.val.val.im)
    (hg : conjSL g (embed _ zA) = coordinates F (Adeles F) x) :
    AdelicGroupPoints F (schemeTorus d).toGrp ≃ₜ*
      twistedCentralizer (MonoidHom.id (AdelicGroupPoints F (group F))) x :=
  let f : AdelicGroupPoints F (schemeTorus d).toGrp →*
      twistedCentralizer (MonoidHom.id (AdelicGroupPoints F (group F))) x :=
    (centralizerHom g).codRestrict _ (centralizerHom_mem hg)
  have hinj : Function.Injective f := fun v w h =>
    centralizerHom_injective g (congrArg Subtype.val h)
  have hsurj : Function.Surjective f := fun c => by
    obtain ⟨w, hw⟩ := centralizerHom_surjective hb hg c
    exact ⟨w, Subtype.ext hw⟩
  have hcont : Continuous f := (continuous_centralizerHom g).subtype_mk _
  have hclosed : IsClosed (twistedCentralizer (MonoidHom.id (AdelicGroupPoints F (group F)))
      x : Set (AdelicGroupPoints F (group F))) :=
    isClosed_twistedCentralizer (MonoidHom.id _) continuous_id x
  have : LocallyCompactSpace (twistedCentralizer
      (MonoidHom.id (AdelicGroupPoints F (group F))) x) := hclosed.locallyCompactSpace
  have hopen : IsOpenMap f := f.isOpenMap_of_sigmaCompact hsurj hcont
  { MulEquiv.ofBijective f ⟨hinj, hsurj⟩ with
    continuous_toFun := hcont
    continuous_invFun := by
      rw [continuous_def]
      intro U hU
      have h := (Equiv.ofBijective f ⟨hinj, hsurj⟩).image_eq_preimage_symm U
      exact h ▸ hopen U hU }

theorem centralizerEquiv_apply [IsAffine (schemeTorus d).toGrp.X.left]
    [LocallyOfFiniteType (schemeTorus d).toGrp.X.hom]
    [LocallyOfFiniteType (group F).X.hom] (hb : IsUnit zA.val.val.im)
    (hg : conjSL g (embed _ zA) = coordinates F (Adeles F) x)
    (w : AdelicGroupPoints F (schemeTorus d).toGrp) :
    (centralizerEquiv hb hg w).val = centralizerHom g w := rfl

/-- Two transporters of the same regular point give the same identification. -/
theorem centralizerHom_eq_of_conjSL_eq (hb : IsUnit zA.val.val.im)
    {g' : GL (Fin 2) (Adeles F)} (hg : conjSL g (embed _ zA) = coordinates F (Adeles F) x)
    (hg' : conjSL g' (embed _ zA) = coordinates F (Adeles F) x) :
    centralizerHom (d := d) g = centralizerHom g' := by
  have hfix : conjSL (g⁻¹ * g') (embed _ zA) = embed _ zA := by
    rw [conjSL_mul_apply, hg', ← hg, conjSL_inv_conjSL]
  have hc := conjSL_embed_of_commute hb (commute_of_conjSL_eq hfix)
  apply MonoidHom.ext
  intro w
  apply (coordinates F (Adeles F)).injective
  rw [coordinates_centralizerHom, coordinates_centralizerHom, torusEmbed_apply]
  conv_lhs => rw [← hc]
  rw [conjSL_mul_apply, conjSL_conjSL_inv]

/-- A transporter of the inverse point, followed by `diag(1, -1)`, transports the point. -/
theorem conjSL_mul_reflection (hg : conjSL g (embed _ zA⁻¹) = coordinates F (Adeles F) x) :
    conjSL (g * reflection) (embed _ zA) = coordinates F (Adeles F) x := by
  rw [conjSL_mul_apply, conjSL_reflection_embed, hg]

/-- The identification for the inverse point is the identification for the point,
composed with inversion of the torus. -/
theorem centralizerHom_mul_reflection (g : GL (Fin 2) (Adeles F))
    (w : AdelicGroupPoints F (schemeTorus d).toGrp) :
    centralizerHom (g * reflection) w = centralizerHom g w⁻¹ := by
  apply (coordinates F (Adeles F)).injective
  rw [coordinates_centralizerHom, coordinates_centralizerHom, conjSL_mul_apply,
    torusEmbed_apply, torusEmbed_apply, conjSL_reflection_embed,
    map_inv (affineTorusEquiv d (CommAlgCat.of F (Adeles F))) w]

end Torus

end Langlands.Stabilization.Elliptic.SL2
