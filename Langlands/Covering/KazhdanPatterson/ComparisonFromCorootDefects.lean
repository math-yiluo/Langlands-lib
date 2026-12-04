import Langlands.Covering.KazhdanPatterson.SteinbergDefectTransport
import Langlands.Covering.KazhdanPatterson.CoordinateCoverMap

/-! # Comparison of special-linear covers by splitting their ratio -/

noncomputable section

namespace Langlands.CentralTwoCocycle

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe uG uA uW

variable {G : Type uG} [Group G] {A : Type uA} [CommGroup A]

/-- The pointwise ratio with the cocycle of the source in the denominator. -/
def comparisonRatio (σ τ : CentralTwoCocycle G A) : CentralTwoCocycle G A :=
  τ.pointwiseMul (σ.map invMonoidHom)

@[simp]
theorem comparisonRatio_apply (σ τ : CentralTwoCocycle G A) (x y : G) :
    comparisonRatio σ τ (x, y) = τ (x, y) / σ (x, y) :=
  (div_eq_mul_inv _ _).symm

/-- The difference of the coefficient coordinates of two lifts over the
same base map is a homomorphism to the ratio extension. -/
def comparisonRatioLift {W : Type uW} [Group W] (σ τ : CentralTwoCocycle G A)
    (f : W →* σ.Extension) (g : W →* τ.Extension)
    (h : ∀ w, projection σ (f w) = projection τ (g w)) :
    W →* (comparisonRatio σ τ).Extension where
  toFun w := ⟨(g w).left / (f w).left, (f w).right⟩
  map_one' := by
    rw [map_one f, map_one g]
    exact NormalizedTwoCocycle.Extension.ext (div_one _) rfl
  map_mul' x y := by
    apply NormalizedTwoCocycle.Extension.ext
    · rw [map_mul f, map_mul g]
      change ((g x).left * (g y).left * τ ((g x).right, (g y).right)) /
        ((f x).left * (f y).left * σ ((f x).right, (f y).right)) =
        ((g x).left / (f x).left) * ((g y).left / (f y).left) *
          comparisonRatio σ τ ((f x).right, (f y).right)
      rw [comparisonRatio_apply, ← show (f x).right = (g x).right from h x,
        ← show (f y).right = (g y).right from h y, div_mul_div_comm, div_mul_div_comm]
    · change (f (x * y)).right = (f x * f y).right
      exact congrArg (fun z : σ.Extension => z.right) (map_mul f x y)

/-- A homomorphic section of the ratio supplies a comparison cochain. -/
def comparisonMapDataOfRatioSection (σ τ : CentralTwoCocycle G A)
    (s : G →* (comparisonRatio σ τ).Extension) (hs : ∀ x, projection _ (s x) = x) :
    NormalizedTwoCocycle.MapData σ τ (MonoidHom.id A) (MonoidHom.id G) where
  cochain x := (s x).left
  equivariant _ _ := rfl
  compatible x y := by
    have h := congrArg NormalizedTwoCocycle.Extension.left (map_mul s x y)
    change (s (x * y)).left =
      (s x).left * (s y).left * comparisonRatio σ τ ((s x).right, (s y).right) at h
    have hx : (s x).right = x := hs x
    have hy : (s y).right = y := hs y
    change σ (x, y) * (s (x * y)).left = (s x).left * (s y).left * τ (x, y)
    rw [h, hx, hy, comparisonRatio_apply]
    simp [div_eq_mul_inv, mul_comm, mul_assoc]

end Langlands.CentralTwoCocycle

namespace Langlands.KazhdanPatterson

open Covering.BrylinskiDeligne Matrix CentralTwoCocycle
open NormalizedTwoCocycle.Extension (projection projection_surjective)

attribute [local instance] trivialCoefficientAction

universe u v

variable {F : Type u} [Field F] {A : Type v} [CommGroup A] {r n : ℕ}
  (hn : (n : F) ≠ 0) (hA : ∀ a : A, a ^ n = 1)
  (σ τ : CentralTwoCocycle (SpecialLinearGroup (Fin (r + 1)) F) A)

/-- When two lifts of the Steinberg projection agree on the coefficient
values of all torus defects, the ratio cover has trivial coroot defects. -/
theorem comparisonRatio_rootCorootPowerDefect
    (f : TypeASteinbergGroup r F →* σ.Extension) (g : TypeASteinbergGroup r F →* τ.Extension)
    (hf : (projection σ).comp f = typeASteinbergProjection r F)
    (hg : (projection τ).comp g = typeASteinbergProjection r F)
    (h : ∀ α x y, (f (typeASteinbergDefect α x y).val).left =
      (g (typeASteinbergDefect α x y).val).left)
    (α : TypeARoot (r + 1)) (x y : Fˣ) :
    let C := comparisonRatio σ τ
    (rootCorootPowerDefect n (projection_surjective C) hn C.ker_projection_le_center
      (C.ker_projection_pow n hA) α.property x y).val = 1 := by
  let C := comparisonRatio σ τ
  let k := typeASteinbergDefect α x y
  let L := comparisonRatioLift σ τ f g (fun w => (DFunLike.congr_fun hf w).trans
    (DFunLike.congr_fun hg w).symm)
  have hL : (projection C).comp L = typeASteinbergProjection r F := hf
  change (rootCorootPowerDefect n (projection_surjective C) hn C.ker_projection_le_center
    (C.ker_projection_pow n hA) α.property x y).val = (1 : C.Extension)
  trans L k.val
  · exact (typeASteinberg_map_defect_eq_rootCoroot n (projection_surjective C) hn
      C.ker_projection_le_center (C.ker_projection_pow n hA) L hL α x y).symm
  apply NormalizedTwoCocycle.Extension.ext
  · change (g k.val).left / (f k.val).left = 1
    rw [h, div_self']
  · exact (DFunLike.congr_fun hL k.val).trans (MonoidHom.mem_ker.mp k.property)

end Langlands.KazhdanPatterson
