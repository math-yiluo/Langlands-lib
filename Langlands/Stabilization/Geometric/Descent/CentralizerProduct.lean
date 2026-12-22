import Langlands.Stabilization.Geometric.Descent.LocalizedCentralizer
import Langlands.Stabilization.Geometric.Descent.SingleComponent
import Langlands.AlgebraicGeometry.PointTopology.RepresentedSubgroup
import Langlands.GroupScheme.Rational.SplitTorus

/-! # Restricted products in connected full centralizers -/

noncomputable section

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory Opposite Topology
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology Langlands.Global Langlands.GroupScheme
open Langlands.GroupScheme.GaloisPointComparison

universe u

namespace Langlands.Stabilization.Geometric

set_option backward.isDefEq.respectTransparency false

section Field

variable {K : Type u} [Field K] [CharZero K] {C D : Component K}
    {x : D.points} {f : C.G ⟶ D.G} (hf : (D.G.pointCentralizer x).IsRepresentedBy f)

include hf in
theorem Component.centralizer_closed : IsClosedSubgroup f := by
  let A := Descent.fullCentralizer D.reductive x
  have h := IsClosedSubgroup.iso_comp (hf.isoOfIsRepresentedBy A.represents) A.closed
  rwa [hf.isoOfIsRepresentedBy_hom_comp] at h

include hf in
theorem Component.centralizer_compactOpen [TopologicalSpace K] [T2Space K]
    (U : Subgroup D.points) (hU : letI := D.pointTopology
      IsCompact (U : Set D.points) ∧ IsOpen (U : Set D.points)) :
    letI := C.pointTopology
    IsCompact ((U.comap (rationalPoints.map f)) : Set C.points) ∧
    IsOpen ((U.comap (rationalPoints.map f)) : Set C.points) := by
  let := C.reductive.isAffineHom
  let := D.reductive.isAffineHom
  let := isAffine_of_isAffineHom C.G.X.hom
  let := isAffine_of_isAffineHom D.G.X.hom
  let := C.pointTopology
  let := D.pointTopology
  have : IsClosedImmersion f.hom.hom.left := Component.centralizer_closed hf
  have he : IsClosedEmbedding (rationalPoints.map f) :=
    isClosedEmbedding_rationalPointMap K f.hom.hom
  exact ⟨he.isCompact_preimage hU.1, hU.2.preimage he.continuous⟩

include hf in
theorem Component.centralizer_commutes (a : C.points) :
    rationalPoints.map f a * x = x * rationalPoints.map f a := by
  have h : rationalPoints.map f a ∈ (D.G.pointCentralizer x).carrier (𝟙_ _) := by
    rw [← hf.2]
    exact ⟨a, rfl⟩
  rw [mem_pointCentralizer, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp] at h
  exact h

end Field

variable {F : Type u} [Field F] [NumberField F] {C D : Component F}

namespace ComponentLocalization

variable {v : Place F} {B E : Component (AtPlace F v)}
    (l : ComponentLocalization C B) (m : ComponentLocalization D E)

theorem mapHom_atPlace (f : C.G ⟶ D.G) (a : AdelicGroupPoints F C.G) :
    rationalPoints.map (l.mapHom m f) (l.atPlace a) =
      m.atPlace (C.G.affinePointsTarget f (CommAlgCat.of F (Adeles F)) a) := by
  let p := CommAlgCat.ofHom (AtPlace.projection F v)
  let y := (baseChangeCoeffEquiv F (AtPlace F v) C.G).symm (C.G.affinePointMap p a)
  have he : (baseChangeCoeffEquiv F (AtPlace F v) D.G).symm (D.G.affinePointMap p
      (C.G.affinePointsTarget f (CommAlgCat.of F (Adeles F)) a)) =
      rationalPoints.map ((GroupScheme.baseChange (algebraBaseMap F (AtPlace F v))).map f) y := by
    apply (baseChangeCoeffEquiv F (AtPlace F v) D.G).injective
    rw [MulEquiv.apply_symm_apply, baseChangeCoeffEquiv_map]
    unfold y
    rw [MulEquiv.apply_symm_apply]
    exact DFunLike.congr_fun (C.G.affinePointsTarget_naturality f p) a
  change rationalPoints.map (l.mapHom m f) (rationalPoints.map l.iso.hom y) =
    rationalPoints.map m.iso.hom ((baseChangeCoeffEquiv F (AtPlace F v) D.G).symm _)
  rw [he]
  simp only [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom,
    mapHom, Iso.hom_inv_id_assoc]

theorem atPlace_section (x : C.points) :
    l.atPlace (toUnit ((algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F (Adeles F)))) ≫ x) =
      l.onPoints x := by
  unfold atPlace onPoints
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.comp_apply]
  congr 1
  apply (baseChangeCoeffEquiv F (AtPlace F v) C.G).injective
  rw [MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply,
    baseChangeCoeffEquiv_rationalExtend, affinePointMap_apply, ← Category.assoc]
  change _ ≫ x = _ ≫ _ ≫ x
  rw [← Category.assoc]
  exact congrArg (fun t => t ≫ x) (toUnit_unique _ _)

end ComponentLocalization

namespace Descent.SingleComponent

variable {B E : ∀ v, Component (AtPlace F v)}
    (l : ∀ v, ComponentLocalization C (B v)) (m : ∀ v, ComponentLocalization D (E v))
    {x : D.points} {f : C.G ⟶ D.G} (hf : (D.G.pointCentralizer x).IsRepresentedBy f)

/-- Local inclusion attached to a homomorphism of global components. -/
def localMap (f : C.G ⟶ D.G) (v : Place F) : (B v).points →* (E v).points :=
  rationalPoints.map ((l v).mapHom (m v) f)

include hf in
theorem centralizer_image (a : ∀ v, (B v).points) :
    (∃ z : AdelicGroupPoints F C.G, ∀ v, (l v).atPlace z = a v) ↔
    ∃ y : AdelicGroupPoints F D.G, ∀ v, (m v).atPlace y = localMap l m f v (a v) := by
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨C.G.affinePointsTarget f (CommAlgCat.of F (Adeles F)) z, fun v => ?_⟩
    rw [← ComponentLocalization.mapHom_atPlace, hz]
    rfl
  rintro ⟨y, hy⟩
  have hm (v : Place F) := represents_precomp_iso ((m v).centralizer_represents x hf) (l v).iso.symm
  have hy' : y ∈ (D.G.pointCentralizer x).carrier
      ((algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F (Adeles F)))) := by
    rw [mem_pointCentralizer]
    apply injective_atPlace m
    funext v
    simp only [map_mul, hy]
    erw [(m v).atPlace_section x]
    exact Component.centralizer_commutes (C := B v) (D := E v) (hm v) (a v)
  rw [← hf.2, SubgroupFunctor.mem_range] at hy'
  obtain ⟨z, rfl⟩ := hy'
  refine ⟨z, fun v => ?_⟩
  have : Mono (((l v).mapHom (m v) f).hom.hom) := (hm v).1
  apply (cancel_mono (((l v).mapHom (m v) f).hom.hom)).mp
  exact ((l v).mapHom_atPlace (m v) f z).trans (hy v)

include hf in
theorem centralizer_restricted (U : ∀ v : FinitePlace F, Subgroup (E (.inr v)).points)
    (hr : ∀ y : ∀ v, (E v).points,
      (∃ z : AdelicGroupPoints F D.G, ∀ v, (m v).atPlace z = y v) ↔
        ∀ᶠ v : FinitePlace F in Filter.cofinite, y (.inr v) ∈ U v)
    (a : ∀ v, (B v).points) :
    (∃ z : AdelicGroupPoints F C.G, ∀ v, (l v).atPlace z = a v) ↔
      ∀ᶠ v : FinitePlace F in Filter.cofinite,
        a (.inr v) ∈ (U v).comap (localMap l m f (.inr v)) :=
  (centralizer_image l m hf a).trans (hr fun v => localMap l m f v (a v))

end Descent.SingleComponent

end Langlands.Stabilization.Geometric
