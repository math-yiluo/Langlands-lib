import Langlands.Covering.KazhdanPatterson.ComparisonFromCorootDefects
import Langlands.Covering.KazhdanPatterson.TrivialDefectBruhatSplitting
import Langlands.Covering.KazhdanPatterson.DeterminantInsertion
import Langlands.Covering.KazhdanPatterson.IntervalPermutations

/-! # Coordinate comparison of covers with matching coroot symbols -/

noncomputable section

namespace Langlands.CentralTwoCocycle

open NormalizedTwoCocycle (MapData)

attribute [local instance] trivialCoefficientAction

variable {G H : Type*} [Group G] [Group H] {A : Type*} [CommGroup A]

/-- Invert a central comparison over the identity maps. -/
def reverseComparison (σ τ : CentralTwoCocycle G A)
    (m : MapData σ τ (MonoidHom.id A) (MonoidHom.id G)) :
    MapData τ σ (MonoidHom.id A) (MonoidHom.id G) where
  cochain x := (m.cochain x)⁻¹
  equivariant _ _ := rfl
  compatible x y := by
    have h : σ (x, y) * m.cochain (x * y) = m.cochain x * m.cochain y * τ (x, y) :=
      m.compatible x y
    change τ (x, y) * (m.cochain (x * y))⁻¹ = (m.cochain x)⁻¹ * (m.cochain y)⁻¹ * σ (x, y)
    have he : τ (x, y) = (m.cochain x)⁻¹ * (m.cochain y)⁻¹ * (σ (x, y) * m.cochain (x * y)) := by
      rw [h, ← mul_inv, inv_mul_cancel_left]
    rw [he]
    group

/-- Apply matching cocycle twists on the source and target of a central comparison. -/
def twistComparison {σ : CentralTwoCocycle G A} {τ : CentralTwoCocycle H A} {j : G →* H}
    (m : MapData σ τ (MonoidHom.id A) j)
    (b : CentralTwoCocycle G A) (d : CentralTwoCocycle H A)
    (hd : ∀ x y, b (x, y) = d (j x, j y)) :
    MapData (σ.pointwiseMul b) (τ.pointwiseMul d) (MonoidHom.id A) j where
  cochain := m.cochain
  equivariant _ _ := rfl
  compatible x y := by
    have h : σ (x, y) * m.cochain (x * y) = m.cochain x * m.cochain y * τ (j x, j y) :=
      m.compatible x y
    change (σ (x, y) * b (x, y)) * m.cochain (x * y) =
      m.cochain x * m.cochain y * (τ (j x, j y) * d (j x, j y))
    calc
      _ = (σ (x, y) * m.cochain (x * y)) * b (x, y) := by ac_rfl
      _ = _ := by rw [h, hd, mul_assoc (m.cochain x * m.cochain y)]

end Langlands.CentralTwoCocycle

namespace Langlands.KazhdanPatterson

open Covering.BrylinskiDeligne CentralTwoCocycle
open NormalizedTwoCocycle (MapData)
open NormalizedTwoCocycle.Extension (inl projection projection_surjective)
open GeneralLinear (determinant)

attribute [local instance] trivialCoefficientAction

universe u

variable {F A : Type u} [Field F] [CommGroup A] {r s : ℕ}
  (hr : 0 < r)
  (f : Fin (r + 1) ↪ Fin (s + 1))
  (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
  (hc' : (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
  (ρ : (typeASteinbergProjection r F).ker →* A)
  (ρ' : (typeASteinbergProjection s F).ker →* A)
  (n : ℕ) (hn : (n : F) ≠ 0) (hA : ∀ a : A, a ^ n = 1)

local notation "C" => steinbergPushoutCocycle hc ρ
local notation "D" => steinbergPushoutCocycle hc' ρ'

/-- Matching coroot symbols give a coordinate map of the finite-exponent Steinberg pushout covers. -/
def coordinatePushoutComparisonOfSymbols
    (hρ : ∀ α x y, ρ (typeASteinbergDefect α x y) = ρ' (typeASteinbergDefect (typeARootCoordinate f α) x y)) :
    MapData C D (MonoidHom.id A) (slCoordinateEmbedding f) := by
  let j := slCoordinateEmbedding (R := F) f
  let τ := (D).pullback j
  let q := typeASteinbergProjection r F
  let P := steinbergPushoutHom hc ρ
  let Q := coordinateSteinbergPullback f D n hn hA
  have hP : (projection C).comp P = q := rfl
  have hQ : (projection τ).comp Q = q := MonoidHom.ext (coordinateSteinbergPullback_right f D n hn hA)
  have heq (α : TypeARoot (r + 1)) (x y : Fˣ) :
      (P (typeASteinbergDefect α x y).val).left = (Q (typeASteinbergDefect α x y).val).left := by
    let k := typeASteinbergDefect α x y
    let β := typeARootCoordinate f α
    let k' := typeASteinbergDefect β x y
    let g := steinbergPushoutHom hc' ρ'
    have hg : (projection D).comp g = typeASteinbergProjection s F := rfl
    have h₁ : coordinateSteinbergHom f D n hn hA k.val = inl D (ρ' k') := by
      calc
        _ = (rootCorootPowerDefect n (projection_surjective D) hn (D).ker_projection_le_center
            ((D).ker_projection_pow n hA) β.property x y).val :=
          coordinateSteinbergHom_torusDefect f D n hn hA α x y
        _ = g k'.val := (typeASteinberg_map_defect_eq_rootCoroot n (projection_surjective D) hn
          (D).ker_projection_le_center ((D).ker_projection_pow n hA) g hg β x y).symm
        _ = _ := steinbergPushoutHom_kernel hc' ρ' k'
    have h₂ : (coordinateSteinbergHom f D n hn hA k.val).left = (Q k.val).left := by
      change ((Q k.val).left * 1 : A) = (Q k.val).left
      exact mul_one _
    calc
      (P k.val).left = ρ k := congrArg (fun z : (C).Extension => z.left) (steinbergPushoutHom_kernel hc ρ k)
      _ = ρ' k' := hρ α x y
      _ = (coordinateSteinbergHom f D n hn hA k.val).left :=
        (congrArg (fun z : (D).Extension => z.left) h₁).symm
      _ = _ := h₂
  let κ := comparisonRatio C τ
  have hd {i j : Fin (r + 1)} (hij : i ≠ j) (x y : Fˣ) :
      (rootCorootPowerDefect n (projection_surjective κ) hn κ.ker_projection_le_center
        (κ.ker_projection_pow n hA) hij x y).val = 1 :=
    comparisonRatio_rootCorootPowerDefect hn hA C τ P Q hP hQ heq ⟨(i, j), hij⟩ x y
  have hsplit := exists_splitSLOfTrivialDefects κ hn hA hd hr
  let m := comparisonMapDataOfRatioSection C τ hsplit.choose hsplit.choose_spec
  exact ⟨m.cochain, fun _ _ => rfl, m.compatible⟩

/-- Matching coroot symbols give a coordinate map in normalized KP coordinates, with the
same determinant parameter on both covers. -/
def kpCoordinateComparisonOfSymbols (a : ℕ) (ha : a + r ≤ s) (H : Fˣ →* Fˣ →* A) (c : ℤ)
    (hρ : ∀ α x y, ρ (typeASteinbergDefect α x y) =
      ρ' (typeASteinbergDefect (typeARootCoordinate (determinantCoordinateEmbedding
        (intervalCoordinateEmbedding a ha)) α) x y)) :
    MapData (steinbergKPCocycle hc ρ n hn hA H c) (steinbergKPCocycle hc' ρ' n hn hA H c)
      (MonoidHom.id A) (glCoordinateEmbedding (intervalCoordinateEmbedding a ha)) := by
  let I := intervalCoordinateEmbedding a ha
  let J := determinantCoordinateEmbedding I
  let j := glCoordinateEmbedding (R := F) I
  let m := coordinatePushoutComparisonOfSymbols hr J hc hc' ρ ρ' n hn hA hρ
  let S := (C).pullback (determinantEmbedding (R := F) (r := r))
  let U := (D).pullback (determinantEmbedding (R := F) (r := s))
  let m₀ : MapData S U (MonoidHom.id A) j :=
    { cochain := fun x => m.cochain (determinantEmbedding x)
      equivariant := fun _ _ => rfl
      compatible := fun x y => by
        have h := m.compatible (determinantEmbedding x) (determinantEmbedding y)
        rw [← map_mul determinantEmbedding, ← determinantEmbedding_glCoordinateEmbedding,
          ← determinantEmbedding_glCoordinateEmbedding] at h
        exact h }
  let m₁ : MapData (kpPullbackCocycle C H c) (kpPullbackCocycle D H c) (MonoidHom.id A) j :=
    twistComparison m₀ (determinantTwist H (c + 1)) (determinantTwist H (c + 1)) (fun x y => by
      simp only [determinantTwist_apply, j, glCoordinateEmbedding_determinant])
  let a₁ := steinbergKPCocycleMapData hc ρ n hn hA H c
  let a₂ := steinbergKPCocycleMapData hc' ρ' n hn hA H c
  exact (reverseComparison _ _ a₂).comp (m₁.comp a₁)

end Langlands.KazhdanPatterson
