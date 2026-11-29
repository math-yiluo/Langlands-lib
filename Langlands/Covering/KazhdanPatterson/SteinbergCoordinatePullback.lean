import Langlands.Covering.KazhdanPatterson.CoordinateEmbedding
import Langlands.Covering.KazhdanPatterson.SteinbergDefectTransport
import Langlands.Covering.KazhdanPatterson.SteinbergPowerRelations

/-! # Lifting coordinate inclusions to a central special-linear cover -/

namespace Langlands.CentralTwoCocycle

open NormalizedTwoCocycle.Extension (inl)

attribute [local instance] trivialCoefficientAction

variable {G H A : Type*} [Group G] [Group H] [CommGroup A]
  (σ : CentralTwoCocycle H A) (f : G →* H)

/-- The map from a central cocycle pullback to the original extension. -/
def pullbackExtensionMap : (σ.pullback f).Extension →* σ.Extension :=
  (show NormalizedTwoCocycle.MapData (σ.pullback f) σ (MonoidHom.id A) f from
    { cochain := fun _ => 1
      equivariant := fun _ _ => rfl
      compatible := fun _ _ => by simp }).toMonoidHom

@[simp]
theorem pullbackExtensionMap_right (x : (σ.pullback f).Extension) :
    (pullbackExtensionMap σ f x).right = f x.right := rfl

@[simp]
theorem pullbackExtensionMap_inl (a : A) :
    pullbackExtensionMap σ f (inl (σ.pullback f) a) = inl σ a := by
  apply NormalizedTwoCocycle.Extension.ext
  · exact mul_one a
  · exact f.map_one

end Langlands.CentralTwoCocycle

namespace Langlands.KazhdanPatterson

open Covering.BrylinskiDeligne
open Matrix (SpecialLinearGroup)
open Matrix.SpecialLinearGroup (transvection)
open NormalizedTwoCocycle.Extension (inl projection projection_surjective)

attribute [local instance] trivialCoefficientAction

universe u v

variable {r s : ℕ} {F : Type u} [Field F]
  (f : Fin (r + 1) ↪ Fin (s + 1))

/-- A root of the larger group supported at the two included coordinates. -/
def typeARootCoordinate (α : TypeARoot (r + 1)) : TypeARoot (s + 1) :=
  ⟨(f α.val.1, f α.val.2), f.injective.ne α.property⟩

variable {A : Type v} [CommGroup A] (σ : CentralTwoCocycle (SpecialLinearGroup (Fin (s + 1)) F) A)
  (n : ℕ) (hn : (n : F) ≠ 0) (hA : ∀ a : A, a ^ n = 1)

/-- The pullback of the larger cover along the coordinate embedding receives the smaller
Steinberg group, with its canonical lifts of smaller root groups. -/
noncomputable def coordinateSteinbergPullback : TypeASteinbergGroup r F →*
    (σ.pullback (slCoordinateEmbedding f)).Extension :=
  let τ := σ.pullback (slCoordinateEmbedding f)
  typeASteinbergCoverHom n (projection_surjective τ) hn τ.ker_projection_le_center (τ.ker_projection_pow n hA)

@[simp]
theorem coordinateSteinbergPullback_right (x : TypeASteinbergGroup r F) :
    (coordinateSteinbergPullback f σ n hn hA x).right = typeASteinbergProjection r F x := by
  let τ := σ.pullback (slCoordinateEmbedding f)
  exact DFunLike.congr_fun (typeASteinbergCoverHom_projection (q := projection τ) n
    (projection_surjective τ) hn τ.ker_projection_le_center (τ.ker_projection_pow n hA)) x

/-- The map to the large cover induced by the coordinate inclusion. -/
noncomputable def coordinateSteinbergHom : TypeASteinbergGroup r F →* σ.Extension :=
  (σ.pullbackExtensionMap (slCoordinateEmbedding f)).comp (coordinateSteinbergPullback f σ n hn hA)

@[simp]
theorem coordinateSteinbergHom_right (x : TypeASteinbergGroup r F) :
    (coordinateSteinbergHom f σ n hn hA x).right = slCoordinateEmbedding f (typeASteinbergProjection r F x) := by
  simp only [coordinateSteinbergHom, MonoidHom.comp_apply, CentralTwoCocycle.pullbackExtensionMap_right,
    coordinateSteinbergPullback_right]

/-- Under coordinate inclusion, the root generator gives precisely the canonical root lift
on the image pair. -/
theorem coordinateSteinbergHom_rootGenerator (α : TypeARoot (r + 1)) (t : F) :
    coordinateSteinbergHom f σ n hn hA (SteinbergGroup.rootGenerator (typeASteinbergData r) α t) =
      typeARootPowerLift n (projection_surjective σ) (typeARootCoordinate f α) t := by
  let j := slCoordinateEmbedding (R := F) f
  let τ := σ.pullback j
  let a := transvection α.property ((n : F)⁻¹ * t)
  let y := (projection_surjective τ a).choose
  let ψ := σ.pullbackExtensionMap j
  have hy : projection σ (ψ y) = transvection (f.injective.ne α.property) ((n : F)⁻¹ * t) := by
    change j (projection τ y) = _
    rw [(projection_surjective τ a).choose_spec, slCoordinateEmbedding_transvection]
  rw [coordinateSteinbergHom, MonoidHom.comp_apply, coordinateSteinbergPullback,
    typeASteinbergCoverHom_rootGenerator]
  change ψ (y ^ n) = transvectionPowerLift n (projection_surjective σ) (f.injective.ne α.property) t
  rw [map_pow, transvectionPowerLift_eq_pow n (projection_surjective σ) σ.ker_projection_le_center
    (σ.ker_projection_pow n hA) _ t _ hy]

private theorem coordinateSteinbergHom_weylWord (α : TypeARoot (r + 1)) (a : Fˣ) :
    coordinateSteinbergHom f σ n hn hA (SteinbergGroup.weylWord (typeASteinbergData r) α a) =
      rootWeylPowerLift n (projection_surjective σ) (f α.val.1) (f α.val.2) (f.injective.ne α.property) a := by
  simp only [SteinbergGroup.weylWord, SteinbergPresentationData.weylWord,
    map_mul, coordinateSteinbergHom_rootGenerator,
    typeARootPowerLift, rootWeylPowerLift, mul_assoc, Units.val_inv_eq_inv_val]
  rfl

private theorem coordinateSteinbergHom_torusWord (α : TypeARoot (r + 1)) (a : Fˣ) :
    coordinateSteinbergHom f σ n hn hA (SteinbergGroup.torusWord (typeASteinbergData r) α a) =
      rootCorootPowerLift n (projection_surjective σ) (f.injective.ne α.property) a := by
  change coordinateSteinbergHom f σ n hn hA (SteinbergGroup.weylWord (typeASteinbergData r) α a *
    SteinbergGroup.weylWord (typeASteinbergData r) α (-1)) = _
  rw [map_mul, coordinateSteinbergHom_weylWord, coordinateSteinbergHom_weylWord,
    rootWeylPowerLift_neg n (projection_surjective σ) hn σ.ker_projection_le_center (σ.ker_projection_pow n hA)]
  rfl

/-- A torus defect in the smaller presentation becomes the coroot defect on the two
included coordinates of the larger cover. -/
theorem coordinateSteinbergHom_torusDefect (α : TypeARoot (r + 1)) (a b : Fˣ) :
    coordinateSteinbergHom f σ n hn hA (typeASteinbergDefect α a b).val =
      (rootCorootPowerDefect n (projection_surjective σ) hn σ.ker_projection_le_center
        (σ.ker_projection_pow n hA) (f.injective.ne α.property) a b).val := by
  change coordinateSteinbergHom f σ n hn hA (SteinbergGroup.torusWord (typeASteinbergData r) α a *
    SteinbergGroup.torusWord (typeASteinbergData r) α b *
    (SteinbergGroup.torusWord (typeASteinbergData r) α (a * b))⁻¹) = _
  simp only [map_mul, map_inv, coordinateSteinbergHom_torusWord]
  rfl

end Langlands.KazhdanPatterson
