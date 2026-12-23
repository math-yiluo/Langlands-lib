import Langlands.Stabilization.Geometric.Descent.Weights
import Langlands.Stabilization.Geometric.KGroupCentreHeight

/-! # Levels supplied by the global restricted product -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric

open GroupScheme GroupScheme.GaloisPointComparison Global Global.AdelicGroupPoints Descent

variable {F : Type u} [Field F] [NumberField F]

namespace ComponentLocalization

variable {v : Place F} {C : Component F} {D : Component (AtPlace F v)}
    (l : ComponentLocalization C D)

/-- Return from the coefficient model of a completion to its local component. -/
def fromPlacePoints : PlaceGroupPoints F C.G v →* D.points :=
  (rationalPoints.map l.iso.hom).comp
    ((baseChangeCoeffEquiv F (AtPlace F v) C.G).symm.toMonoidHom.comp
      (C.G.affinePointMap (CommAlgCat.ofHom (AtPlace.equiv F v).symm.toAlgHom)))

@[simp] theorem fromPlacePoints_toPlacePoints (x : D.points) :
    l.fromPlacePoints (l.toPlacePoints x) = x := by
  change rationalPoints.map l.iso.hom ((baseChangeCoeffEquiv F (AtPlace F v) C.G).symm
    (C.G.affinePointMap (CommAlgCat.ofHom (AtPlace.equiv F v).symm.toAlgHom)
      (C.G.affinePointMap (CommAlgCat.ofHom (AtPlace.equiv F v).toAlgHom)
        ((baseChangeCoeffEquiv F (AtPlace F v) C.G) (rationalPoints.map l.iso.inv x))))) = x
  rw [← MonoidHom.comp_apply (C.G.affinePointMap _), ← affinePointMap_comp,
    show CommAlgCat.ofHom (AtPlace.equiv F v).toAlgHom ≫
        CommAlgCat.ofHom (AtPlace.equiv F v).symm.toAlgHom = 𝟙 _ by ext; simp,
    affinePointMap_id, MonoidHom.id_apply, MulEquiv.symm_apply_apply]
  simp only [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom, Iso.inv_hom_id,
    Grp.id_hom_hom, Category.comp_id]

@[simp] theorem toPlacePoints_fromPlacePoints (x : PlaceGroupPoints F C.G v) :
    l.toPlacePoints (l.fromPlacePoints x) = x := by
  have hinv (y : rationalPoints (baseChanged F (AtPlace F v) C.G)) :
      rationalPoints.map l.iso.inv (rationalPoints.map l.iso.hom y) = y := by
    simp only [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom, Iso.hom_inv_id,
      Grp.id_hom_hom, Category.comp_id]
  change C.G.affinePointMap (CommAlgCat.ofHom (AtPlace.equiv F v).toAlgHom)
    ((baseChangeCoeffEquiv F (AtPlace F v) C.G) (rationalPoints.map l.iso.inv
      (rationalPoints.map l.iso.hom ((baseChangeCoeffEquiv F (AtPlace F v) C.G).symm
        (C.G.affinePointMap (CommAlgCat.ofHom (AtPlace.equiv F v).symm.toAlgHom) x))))) = x
  rw [hinv, MulEquiv.apply_symm_apply,
    ← MonoidHom.comp_apply (C.G.affinePointMap _), ← affinePointMap_comp,
    show CommAlgCat.ofHom (AtPlace.equiv F v).symm.toAlgHom ≫
        CommAlgCat.ofHom (AtPlace.equiv F v).toAlgHom = 𝟙 _ by ext; simp,
    affinePointMap_id, MonoidHom.id_apply]

theorem continuous_fromPlacePoints :
    letI := D.pointTopology
    Continuous l.fromPlacePoints := by
  let := D.pointTopology
  let := C.reductive.isAffineHom
  let := isAffine_of_isAffineHom C.G.X.hom
  let := D.reductive.isAffineHom
  let := isAffine_of_isAffineHom D.G.X.hom
  have : IsAffine (baseChanged F (AtPlace F v) C.G).X.left := by
    change IsAffine (CategoryTheory.Limits.pullback C.G.X.hom (baseMap F (AtPlace F v)))
    infer_instance
  let : TopologicalSpace (rationalPoints (baseChanged F (AtPlace F v) C.G)) :=
    Langlands.AlgebraicGeometry.PointTopology.rationalPointTopology (AtPlace F v)
      (baseChanged F (AtPlace F v) C.G).X
  have h1 : Continuous (rationalPoints.map l.iso.hom) :=
    Langlands.AlgebraicGeometry.PointTopology.continuous_rationalPointMap (AtPlace F v)
      l.iso.hom.hom.hom
  let : TopologicalSpace (C.G.affinePoints (CommAlgCat.of F (AtPlace F v))) :=
    C.G.affinePointsTopologicalSpace _
  let : TopologicalSpace (C.G.affinePoints (CommAlgCat.of F (placeCompletion F v))) :=
    C.G.affinePointsTopologicalSpace _
  have h2 := (baseChangeCoeffContinuousMulEquiv F (AtPlace F v) C.G).symm.continuous
  have h3 : Continuous (C.G.affinePointMap (CommAlgCat.ofHom (AtPlace.equiv F v).symm.toAlgHom)) :=
    C.G.continuous_affinePointMap _ (by cases v <;> exact continuous_id)
  exact h1.comp (h2.comp h3)

theorem fromPlacePoints_atPlace (a : AdelicGroupPoints F C.G) :
    l.fromPlacePoints (AdelicGroupPoints.atPlace F C.G v a) = l.atPlace a := by
  unfold fromPlacePoints ComponentLocalization.atPlace
  simp only [MonoidHom.comp_apply]
  change rationalPoints.map l.iso.hom ((baseChangeCoeffEquiv F (AtPlace F v) C.G).symm
    (C.G.affinePointMap _ (C.G.affinePointMap (CommAlgCat.ofHom (adeleProjection F v)) a))) = _
  rw [← MonoidHom.comp_apply (C.G.affinePointMap _), ← affinePointMap_comp]
  have he : CommAlgCat.ofHom (adeleProjection F v) ≫
      CommAlgCat.ofHom (AtPlace.equiv F v).symm.toAlgHom =
      CommAlgCat.ofHom (AtPlace.projection F v) := by cases v <;> rfl
  rw [he]
  rfl

end ComponentLocalization

namespace GlobalKGroup

variable (G : GlobalKGroup F) (i : G.Index)

/-- The distinguished integral subgroups in coefficient coordinates, with the
whole group at the archimedean places. -/
def integralLevels : Levels (G.component i).G
  | .inl _ => ⊤
  | .inr v => (G.integral v ((G.localization (.inr v)).index i)).map
      ((G.localization (.inr v)).component i).toPlacePoints

theorem mem_integralLevels (v : FinitePlace F)
    (x : PlaceGroupPoints F (G.component i).G (.inr v)) :
    x ∈ G.integralLevels i (.inr v) ↔ ((G.localization (.inr v)).component i).fromPlacePoints x ∈
      G.integral v ((G.localization (.inr v)).index i) := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    rwa [ComponentLocalization.fromPlacePoints_toPlacePoints]
  · exact fun h => ⟨_, h, ComponentLocalization.toPlacePoints_fromPlacePoints _ _⟩

theorem restricted_integralLevels (x : ∀ v, PlaceGroupPoints F (G.component i).G v) :
    (∃ a : AdelicGroupPoints F (G.component i).G, ∀ v, atPlace F (G.component i).G v a = x v) ↔
      ∀ᶠ v in cofinite, x v ∈ G.integralLevels i v := by
  let y := fun v => ((G.localization v).component i).fromPlacePoints (x v)
  constructor
  · rintro ⟨a, ha⟩
    have hy := ((G.identification i).restricted y).mp ⟨a, fun v => by
      unfold y
      rw [← ha, ComponentLocalization.fromPlacePoints_atPlace]⟩
    exact eventually_place_of_finite F (hy.mono fun v hv => (G.mem_integralLevels i v _).mpr hv)
  · intro hx
    have hy := Sum.inr_injective.tendsto_cofinite.eventually hx
    obtain ⟨a, ha⟩ := ((G.identification i).restricted y).mpr
      (hy.mono fun v hv => (G.mem_integralLevels i v _).mp hv)
    refine ⟨a, fun v => ?_⟩
    apply Function.LeftInverse.injective
      (ComponentLocalization.toPlacePoints_fromPlacePoints ((G.localization v).component i))
    rw [ComponentLocalization.fromPlacePoints_atPlace]
    exact ha v

theorem eventually_mem_integralLevels (a : AdelicGroupPoints F (G.component i).G) :
    ∀ᶠ v in cofinite, atPlace F (G.component i).G v a ∈ G.integralLevels i v :=
  (G.restricted_integralLevels i _).mp ⟨a, fun _ => rfl⟩

theorem localSection_mem_integralLevels (x : (G.component i).points) :
    ∀ᶠ v in cofinite, localSection x v ∈ G.integralLevels i v :=
  G.eventually_mem_integralLevels i (rational F _ (rationalCoeffEquiv F _ x))

theorem boundedOutside_iff {S : Finset (Place F)} {x : (G.component i).points} :
    G.BoundedOutside S i x ↔ Descent.BoundedOutside S x := by
  constructor
  · intro hx v hv
    let := ((G.localGroup v).component ((G.localization v).index i)).pointTopology
    let l := (G.localization v).component i
    obtain ⟨K, hK, hk⟩ := hx v hv
    exact ⟨K.map l.toPlacePoints, hK.image l.continuous_toPlacePoints, _, hk,
      l.toPlacePoints_onPoints x⟩
  · intro hx v hv
    let := ((G.localGroup v).component ((G.localization v).index i)).pointTopology
    let l := (G.localization v).component i
    obtain ⟨K, hK, hk⟩ := hx v hv
    refine ⟨K.map l.fromPlacePoints, hK.image l.continuous_fromPlacePoints, _, hk, ?_⟩
    exact (congrArg l.fromPlacePoints (l.toPlacePoints_onPoints x).symm).trans
      (l.fromPlacePoints_toPlacePoints _)

end GlobalKGroup

end Langlands.Stabilization.Geometric
