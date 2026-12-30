import Langlands.Endoscopy.Weighted.AdelicFrames
import Langlands.Endoscopy.Weighted.GeometricPicardPoints

/-! # Picard classes from adelic transitions -/

noncomputable section
universe u v w
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor Langlands.Ngo.Hitchin
open Langlands.GroupScheme.GaloisPoint
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

namespace Langlands.Endoscopy.Weighted.GeometricPicard
open FrameDiagram

variable {k : Type u} [Field k] {X : Over (Spec (.of k))} {J : CommGroupScheme X.left}
  (P : UnframedPicardRepresentation X J) {ι₀ : Type v}
  {L : FrameDiagram (family X (test k)).left ι₀}

local notation "H₀" => familyGroup X J.toGrp (test k)
local notation "B₀" => Bun X J.toGrp (test k)

variable [Flat (familyGroup X J.toGrp (test k)).X.hom]
  [LocallyOfFinitePresentation (familyGroup X J.toGrp (test k)).X.hom]
  (extend : ∀ F : Bun X J.toGrp (test k), Realizes (L := L) 1 F → Nonempty (Over.mk (𝟙 _) ⟶ F.X))

include extend in
/-- Trivial transition gives the identity Picard point when compatible sections extend. -/
theorem point_one {F : B₀} (h : Realizes (L := L) 1 F) : P.point F = 1 := by
  obtain ⟨s⟩ := extend F h
  exact (P.point_hom (F.ofSection s)).symm.trans P.point_trivial

/-- The inverse action on the torsor induces group inversion on classes. -/
theorem point_inverse (F : B₀) : P.point F.inverse = (P.point F)⁻¹ := by
  obtain ⟨D,h⟩ := P.product (test k) F.inverse F
  apply eq_inv_of_mul_eq_one_left
  exact h.symm.trans ((P.point_hom (F.evaluation D)).trans P.point_trivial)

include extend in
/-- The class of any realization is independent of the gluing choices. -/
theorem point_unique {F G : B₀} {a : L.Loops H₀} (h : Realizes a F) (g : Realizes a G) :
    P.point F = P.point G := by
  obtain ⟨D,r⟩ := P.product (test k) F G.inverse
  have hD : Realizes (L := L) 1 D.Q := by simpa using h.product g.inverse D
  exact mul_inv_eq_one.mp (by rw [← point_inverse, ← P.point_product D]; exact point_one P extend hD)

variable {M : Type w} [Group M] (e : M →* L.Loops (familyGroup X J.toGrp (test k)))
  (glue : ∀ a, ∃ F : Bun X J.toGrp (test k), Realizes (e a) F)

/-- The Picard class of the torsor glued with the specified transitions. -/
def project : M →* geometricPoints k P.group where
  toFun a := P.point (glue a).choose
  map_one' := point_one P extend (by rw [← map_one e]; exact (glue 1).choose_spec)
  map_mul' a b := by
    obtain ⟨D,h⟩ := P.product (test k) (glue a).choose (glue b).choose
    refine (point_unique P extend (glue (a * b)).choose_spec ?_).trans h
    rw [map_mul]
    exact (glue a).choose_spec.product (glue b).choose_spec D

theorem project_eq {a : M} {F : B₀} (h : Realizes (e a) F) :
    project P extend e glue a = P.point F :=
  point_unique P extend (glue a).choose_spec h

theorem project_surjective (frames : ∀ F : B₀, ∃ a, Realizes (e a) F) :
    Function.Surjective (project P extend e glue) := by
  intro y
  obtain ⟨F,rfl⟩ := geometric_surjective P y
  obtain ⟨a,h⟩ := frames F
  exact ⟨a,project_eq P extend e glue h⟩

/-- The only relations are changes of generic frame and integral disc frames. -/
theorem project_ker : (project P extend e glue).ker =
    ((L.diagonal H₀).range ⊔ (L.integral H₀).range).comap e := by
  ext a
  rw [MonoidHom.mem_ker, Subgroup.mem_comap, ← realizes_trivial]
  constructor
  · intro h
    have he : P.point (glue a).choose = P.point (trivial H₀) := h.trans P.point_trivial.symm
    obtain ⟨f⟩ := (geometric_eq_iff P _ _).mp he
    exact (glue a).choose_spec.map f.hom
  · intro h
    exact (project_eq P extend e glue h).trans P.point_trivial

variable [Finite k]

theorem project_frobenius (σ : M →* M)
    (hf : ∀ (a : M) (F : B₀), Realizes (e a) F → Realizes (e (σ a))
      ((Bun.restrict X J.toGrp (frobenius k)).obj F)) (a : M) :
    project P extend e glue (σ a) = geometricFrobeniusOnPoints k P.group.toGrp
      (project P extend e glue a) :=
  (project_eq P extend e glue (hf a _ (glue a).choose_spec)).trans (point_frobenius P _)

end Langlands.Endoscopy.Weighted.GeometricPicard
