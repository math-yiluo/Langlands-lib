import Langlands.Covering.KazhdanPatterson.BLSBlockRestrictionStatement
import Langlands.Covering.KazhdanPatterson.CoordinateCoverMap
import Langlands.Covering.KazhdanPatterson.IntervalBruhatSection

/-! # Proof of the cocycle restriction to a consecutive block -/

namespace Langlands.KazhdanPatterson

open Matrix (SpecialLinearGroup)
open GroupExtensionPushout (Section)
open NormalizedTwoCocycle.Extension (inl inl_injective projection projection_surjective)
open GeneralLinear (determinant)

attribute [local instance] trivialCoefficientAction

universe u

private theorem section_mul {G A : Type u} [Group G] [CommGroup A] (C : CentralTwoCocycle G A)
    (s : Section (projection C)) (x y : G) :
    s x * s y = inl C (s.centralCocycle C.kernelCoefficient C.ker_projection_le_center (x, y)) * s (x * y) := by
  rw [Section.centralCocycle_apply, C.inl_kernelCoefficient]
  change s x * s y = (s x * s y * (s (x * y))⁻¹) * s (x * y)
  rw [inv_mul_cancel_right]

private theorem cocycle_eq_of_sectionCharacter {G K X A : Type u}
    [Group G] [Group K] [Group X] [CommGroup A]
    (C : CentralTwoCocycle G A) (D : CentralTwoCocycle K A)
    (s : Section (projection C)) (t : Section (projection D)) (j : G →* K) (f : X →* G)
    (L : C.Extension →* D.Extension) (hL : ∀ a, L (inl C a) = inl D a)
    (χ : X →* A) (hS : ∀ x, t (j (f x)) = inl D (χ x) * L (s (f x))) (x y : X) :
    t.centralCocycle D.kernelCoefficient D.ker_projection_le_center (j (f x), j (f y)) =
      s.centralCocycle C.kernelCoefficient C.ker_projection_le_center (f x, f y) := by
  let c := s.centralCocycle C.kernelCoefficient C.ker_projection_le_center (f x, f y)
  let d := t.centralCocycle D.kernelCoefficient D.ker_projection_le_center (j (f x), j (f y))
  have hpair := section_mul D t (j (f x)) (j (f y))
  rw [← map_mul j, ← map_mul f, hS x, hS y, hS (x * y)] at hpair
  change (inl D (χ x) * L (s (f x))) * (inl D (χ y) * L (s (f y))) =
    inl D d * (inl D (χ (x * y)) * L (s (f (x * y)))) at hpair
  have hy : L (s (f x)) * inl D (χ y) = inl D (χ y) * L (s (f x)) :=
    Subgroup.mem_center_iff.mp (D.inl_mem_center _) _
  have hcalc : (inl D (χ x) * L (s (f x))) * (inl D (χ y) * L (s (f y))) =
      inl D (χ (x * y)) * (inl D c * L (s (f (x * y)))) := by
    calc
      _ = inl D (χ x) * (L (s (f x)) * inl D (χ y)) * L (s (f y)) := by simp only [mul_assoc]
      _ = (inl D (χ x) * inl D (χ y)) * L (s (f x) * s (f y)) := by rw [hy, map_mul]; simp only [mul_assoc]
      _ = _ := by
        rw [← map_mul (inl D), ← map_mul χ, section_mul C s, map_mul L, hL, ← map_mul f]
  have hd : inl D d * inl D (χ (x * y)) = inl D (χ (x * y)) * inl D d :=
    Subgroup.mem_center_iff.mp (D.inl_mem_center _) _
  have he := hpair.symm.trans hcalc
  rw [← mul_assoc (inl D d), hd, mul_assoc] at he
  exact inl_injective D (mul_right_cancel (mul_left_cancel he))

private theorem steinbergPushout_simpleDefect {r : ℕ} {F A : Type u} [Field F] [CommGroup A]
    (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
    (ρ : (typeASteinbergProjection r F).ker →* A) (n : ℕ) (hn : (n : F) ≠ 0)
    (hA : ∀ a : A, a ^ n = 1) (H : Fˣ →* Fˣ →* A)
    (hρ : ∀ α x y, ρ (typeASteinbergDefect α x y) = H⁻¹ x y) (i : Fin r) (x y : Fˣ) :
    let C := steinbergPushoutCocycle hc ρ
    ((powerMonomialLiftData n (projection_surjective C) hn).simpleCorootDefect i x y).val = inl C (H⁻¹ x y) := by
  let C := steinbergPushoutCocycle hc ρ
  let φ := steinbergPushoutHom hc ρ
  have hφ : (projection C).comp φ = typeASteinbergProjection r F := rfl
  change ((powerMonomialLiftData n (projection_surjective C) hn).simpleCorootDefect i x y).val = inl C (H⁻¹ x y)
  rw [← typeASteinberg_map_defect_eq_powerLift n (projection_surjective C) hn
    (C.ker_projection_le_center) (C.ker_projection_pow n hA) φ hφ i x y]
  rw [show φ = steinbergPushoutHom hc ρ from rfl, steinbergPushoutHom_kernel, hρ]

/-- The skipped-coordinate correction is a determinant character, so the two
normalized cocycles agree on the inserted block. -/
theorem blsBlockRestriction_of_finiteCoefficients :
  ∀ {F A : Type u} [Field F] [CommGroup A] {r s : ℕ} (a : ℕ) (_ : 0 < r) (ha : a + r ≤ s)
    (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
    (hc' : (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
    (ρ : (typeASteinbergProjection r F).ker →* A) (ρ' : (typeASteinbergProjection s F).ker →* A)
    (n : ℕ) (hn : (n : F) ≠ 0) (hA : ∀ x : A, x ^ n = 1) (H : Fˣ →* Fˣ →* A) (c : ℤ),
    (∀ x y, H x y * H y x = 1) →
    (∀ α x y, ρ (typeASteinbergDefect α x y) = H⁻¹ x y) →
    (∀ α x y, ρ' (typeASteinbergDefect α x y) = H⁻¹ x y) →
    ∀ g h : GeneralLinear r F,
      let j := glCoordinateEmbedding (intervalCoordinateEmbedding a ha)
      steinbergKPCocycle hc' ρ' n hn hA H c (j g, j h) =
        steinbergKPCocycle hc ρ n hn hA H c (g, h) := by
  intro F A _ _ r s a hr
  cases r with
  | zero => omega
  | succ r =>
    intro ha hc hc' ρ ρ' n hn hA H c hskew hρ hρ' g h
    let I := intervalCoordinateEmbedding a ha
    let J := determinantCoordinateEmbedding I
    let j : GeneralLinear (r + 1) F →* GeneralLinear s F := glCoordinateEmbedding I
    let C := steinbergPushoutCocycle hc ρ
    let D := steinbergPushoutCocycle hc' ρ'
    have hagree (α : TypeARoot (r + 2)) (x y : Fˣ) :
        ρ (typeASteinbergDefect α x y) = ρ' (typeASteinbergDefect (typeARootCoordinate J α) x y) := by
      rw [hρ, hρ']
    let M := coordinatePushoutMapDataOfDefects J hc hc' ρ ρ' n hn hA hagree
    let L := M.toMonoidHom
    have hL : (projection D).comp L = (slCoordinateEmbedding J).comp (projection C) := rfl
    have hI (b : A) : L (inl C b) = inl D b := M.toMonoidHom_inl b
    let P := powerBruhatLiftData n (projection_surjective C) hn C.ker_projection_le_center (C.ker_projection_pow n hA)
    let Q := powerBruhatLiftData n (projection_surjective D) hn D.ker_projection_le_center (D.ker_projection_pow n hA)
    let z (x : Fˣ) : (projection D).ker := ⟨inl D (H⁻¹ x x), rfl⟩
    have hz (i : Fin s) (x : Fˣ) :
        (powerMonomialLiftData n (projection_surjective D) hn).simpleCorootDefect i x x = z x :=
      Subtype.ext (steinbergPushout_simpleDefect hc' ρ' n hn hA H hρ' i x x)
    have hzlast (x : Fˣ) :
        L ((powerMonomialLiftData n (projection_surjective C) hn).simpleCorootDefect (Fin.last r) x x).val = (z x).val := by
      rw [steinbergPushout_simpleDefect hc ρ n hn hA H hρ, hI]
    have hskewInv (x y : Fˣ) : H⁻¹ x y * H⁻¹ y x = 1 := by
      change (H x y)⁻¹ * (H y x)⁻¹ = 1
      simpa only [mul_inv_rev, mul_comm, inv_one] using congrArg Inv.inv (hskew x y)
    let χ := intervalBruhatCorrection a (r + 1) s (diagonalSymbolCharacter H⁻¹ hskewInv)
    have hS (k : GeneralLinear (r + 1) F) :
        Q.sectionMap (slCoordinateEmbedding J (determinantEmbedding k)) =
          inl D (χ k) * L (P.sectionMap (determinantEmbedding k)) := by
      rw [← determinantEmbedding_glCoordinateEmbedding]
      change Q.sectionMap (determinantEmbedding (j k)) =
        inl D ((H⁻¹ (determinant k) (determinant k)) ^ (s - (a + (r + 1)))) * L (P.sectionMap (determinantEmbedding k))
      rw [map_pow]
      exact intervalBruhatSection_eq a ha L hL n hn (projection_surjective C) (projection_surjective D)
        C.ker_projection_le_center (C.ker_projection_pow n hA)
        D.ker_projection_le_center (D.ker_projection_pow n hA) z hz hzlast k
    have he := cocycle_eq_of_sectionCharacter C D P.sectionMap Q.sectionMap (slCoordinateEmbedding J)
      determinantEmbedding L hI χ hS g h
    rw [← determinantEmbedding_glCoordinateEmbedding, ← determinantEmbedding_glCoordinateEmbedding] at he
    change Q.sectionMap.centralCocycle D.kernelCoefficient D.ker_projection_le_center
        (determinantEmbedding (j g), determinantEmbedding (j h)) * determinantTwist H (c + 1) (j g, j h) =
      P.sectionMap.centralCocycle C.kernelCoefficient C.ker_projection_le_center
        (determinantEmbedding g, determinantEmbedding h) * determinantTwist H (c + 1) (g, h)
    rw [he]
    simp only [determinantTwist_apply, j, glCoordinateEmbedding_determinant]

/-- The normalized restriction with the torus quotient comparison supplied. -/
theorem blsBlockRestriction : BLSBlockRestrictionStatement.{u} := by
  intro F A _ _ r s a hr ha hc hc' ρ ρ' n hn hA H c _ hskew hρ hρ' g h
  exact blsBlockRestriction_of_finiteCoefficients a hr ha hc hc' ρ ρ' n hn hA H c hskew hρ hρ' g h

end Langlands.KazhdanPatterson
