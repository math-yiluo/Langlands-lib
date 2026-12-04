import Langlands.Covering.KazhdanPatterson.KPRankOneBruhat
import Langlands.Covering.KazhdanPatterson.KPRootPowerCharacterWeylTwist
import Langlands.Covering.KazhdanPatterson.SteinbergDefectTransport
import Langlands.Covering.KazhdanPatterson.DeterminantBruhatFactors

/-! # The coroot defect of the Steinberg Kazhdan–Patterson cocycle -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Matrix (SpecialLinearGroup)
open GroupExtensionPushout (Section)
open NormalizedTwoCocycle.Extension (inl inl_injective projection projection_surjective sectionMap)
open GeneralLinear.Iwasawa (diagonalUnits)

attribute [local instance] trivialCoefficientAction

universe u

/-- The determinant embedding sends a transvection of `GL_r` to the transvection of `SL_{r+1}`
in the same two coordinates. -/
theorem determinantEmbedding_transvectionUnit {R : Type*} [Field R] {r : ℕ} {i j : Fin r}
    (hij : i ≠ j) (a : R) :
    determinantEmbedding (GeneralLinear.transvectionUnit i j hij a) =
      Matrix.SpecialLinearGroup.transvection (Fin.castSuccEmb.injective.ne hij) a := by
  have h : GeneralLinear.transvectionUnit i j hij a =
      Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.transvection hij a) :=
    Units.ext rfl
  rw [h, determinantEmbedding_toGL, slCoordinateEmbedding_transvection]

variable {F : Type u} [Field F] {r n : ℕ}
  (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
  (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F) (hn : (n : F) ≠ 0)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)

/-- The normalized Bruhat section of the special-linear pushout that defines the Steinberg
Kazhdan–Patterson cocycle. -/
abbrev steinbergBruhatSection : Section (projection (steinbergPushoutCocycle (r := r) hc ψ)) :=
  (powerBruhatLiftData n (projection_surjective _) hn
    (steinbergPushoutCocycle (r := r) hc ψ).ker_projection_le_center
    ((steinbergPushoutCocycle (r := r) hc ψ).ker_projection_pow n hA)).sectionMap

/-- The Steinberg Kazhdan–Patterson cocycle is the factor set of the Bruhat section on the
determinant embedding, times the determinant twist of exponent `c + 1`. -/
theorem steinbergKPCocycle_apply_eq (g h : GeneralLinear r F) :
    steinbergKPCocycle hc ψ n hn hA H c (g, h) =
      (steinbergPushoutCocycle (r := r) hc ψ).kernelCoefficient
          ((steinbergBruhatSection hc ψ hn hA).factorKernel (determinantEmbedding g)
            (determinantEmbedding h)) *
        H (GeneralLinear.determinant g) (GeneralLinear.determinant h) ^ (c + 1) :=
  rfl

/-- On the part of the cover over determinant-one matrices, the Steinberg Kazhdan–Patterson
extension maps homomorphically to the special-linear pushout: the coefficient goes to the
centre and the matrix goes to the Bruhat section of its determinant embedding. -/
def steinbergDetOneMap : kpDetOnePreimage (steinbergKPCocycle hc ψ n hn hA H c) →*
    (steinbergPushoutCocycle (r := r) hc ψ).Extension where
  toFun x := inl _ x.val.left * steinbergBruhatSection hc ψ hn hA (determinantEmbedding x.val.right)
  map_one' := by
    change inl _ 1 * steinbergBruhatSection hc ψ hn hA (determinantEmbedding 1) = 1
    rw [map_one, map_one, Section.map_one, one_mul]
  map_mul' x y := by
    let σp := steinbergPushoutCocycle (r := r) hc ψ
    let s := steinbergBruhatSection hc ψ hn hA
    let ι := determinantEmbedding (R := F) (r := r)
    have hx : GeneralLinear.determinant x.val.right = 1 := MonoidHom.mem_ker.mp x.property
    have hy : GeneralLinear.determinant y.val.right = 1 := MonoidHom.mem_ker.mp y.property
    have hl : (x * y).val.left = x.val.left * y.val.left *
        σp.kernelCoefficient (s.factorKernel (ι x.val.right) (ι y.val.right)) := by
      change x.val.left * (x.val.right • y.val.left) *
        steinbergKPCocycle hc ψ n hn hA H c (x.val.right, y.val.right) = _
      rw [steinbergKPCocycle_apply_eq, hx, hy]
      simp only [map_one, one_zpow, mul_one]
      rfl
    have hr : (x * y).val.right = x.val.right * y.val.right := rfl
    have hz := σp.inl_kernelCoefficient (s.factorKernel (ι x.val.right) (ι y.val.right))
    have hcen := Subgroup.mem_center_iff.mp (σp.inl_mem_center y.val.left)
    change inl σp (x * y).val.left * s (ι (x * y).val.right) =
      inl σp x.val.left * s (ι x.val.right) * (inl σp y.val.left * s (ι y.val.right))
    rw [hl, hr, map_mul, map_mul, map_mul, hz]
    change inl σp x.val.left * inl σp y.val.left *
        (s (ι x.val.right) * s (ι y.val.right) * (s (ι x.val.right * ι y.val.right))⁻¹) *
        s (ι x.val.right * ι y.val.right) = _
    calc
      _ = inl σp x.val.left * inl σp y.val.left * s (ι x.val.right) * s (ι y.val.right) := by
        group
      _ = inl σp x.val.left * (s (ι x.val.right) * inl σp y.val.left) * s (ι y.val.right) := by
        rw [hcen (s (ι x.val.right))]
        group
      _ = _ := by group

theorem projection_steinbergDetOneMap (x : kpDetOnePreimage (steinbergKPCocycle hc ψ n hn hA H c)) :
    projection _ (steinbergDetOneMap hc ψ hn hA H c x) = determinantEmbedding x.val.right := by
  change projection _ (inl _ x.val.left *
    steinbergBruhatSection hc ψ hn hA (determinantEmbedding x.val.right)) = _
  rw [map_mul, NormalizedTwoCocycle.Extension.projection_inl, one_mul, Section.map_apply]

/-- The determinant-one map carries the canonical root lifts of the Kazhdan–Patterson cover to
the canonical root lifts of the special-linear pushout. -/
theorem steinbergDetOneMap_transvectionPowerLift {i j : Fin r} (hij : i ≠ j) (a : F) :
    steinbergDetOneMap hc ψ hn hA H c
        (transvectionPowerLift n (kpDetOneProjection_surjective _) hij a) =
      transvectionPowerLift n (projection_surjective (steinbergPushoutCocycle (r := r) hc ψ))
        (Fin.castSuccEmb.injective.ne hij) a := by
  let σ := steinbergKPCocycle hc ψ n hn hA H c
  let σp := steinbergPushoutCocycle (r := r) hc ψ
  let Φ := steinbergDetOneMap hc ψ hn hA H c
  let u := transvectionPowerHom n (kpDetOneProjection_surjective σ) (kpDetOneProjection_ker_le_center σ)
    (kpDetOneProjection_ker_pow σ) hn hij
  have hs (b : F) : projection σp ((Φ.comp u) (Multiplicative.ofAdd b)) =
      Matrix.SpecialLinearGroup.transvection (Fin.castSuccEmb.injective.ne hij) b := by
    rw [MonoidHom.comp_apply, projection_steinbergDetOneMap]
    have hp := projection_kpCanonicalRootLift σ hn hij b
    change determinantEmbedding (projection σ (kpCanonicalRootLift σ hij b)) = _
    rw [hp, determinantEmbedding_transvectionUnit]
  have h := transvectionPowerLift_eq_of_hom n (projection_surjective σp) σp.ker_projection_le_center
    (σp.ker_projection_pow n hA) hn (Fin.castSuccEmb.injective.ne hij) (Φ.comp u) hs a
  exact h.symm

/-- The determinant-one map carries the canonical coroot lifts of the Kazhdan–Patterson cover to
the canonical coroot lifts of the special-linear pushout. -/
theorem steinbergDetOneMap_rootCorootPowerLift {i j : Fin r} (hij : i ≠ j) (x : Fˣ) :
    steinbergDetOneMap hc ψ hn hA H c
        (rootCorootPowerLift n (kpDetOneProjection_surjective _) hij x) =
      rootCorootPowerLift n (projection_surjective (steinbergPushoutCocycle (r := r) hc ψ))
        (Fin.castSuccEmb.injective.ne hij) x := by
  simp only [rootCorootPowerLift, rootWeylPowerLift, map_mul, map_inv,
    steinbergDetOneMap_transvectionPowerLift]

include hn in
private theorem projection_kpCorootDefect (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    {i j : Fin r} (hij : i ≠ j) (x y : Fˣ) :
    projection σ (kpCorootLift σ hij x * kpCorootLift σ hij y * (kpCorootLift σ hij (x * y))⁻¹) =
      1 := by
  rw [map_mul, map_mul, map_inv, projection_kpCorootLift σ hn, projection_kpCorootLift σ hn,
    projection_kpCorootLift σ hn, ← map_mul diagonalUnits, ← map_mul (kpRootDiagonal i j),
    ← map_inv diagonalUnits, ← map_mul diagonalUnits, mul_inv_cancel, map_one]

/-- If `ψ` takes the value `H(x, y)⁻¹` on the Steinberg torus defect of every root (`hψ`), the
canonical coroot lift of the Steinberg Kazhdan–Patterson cover has the inverse symbol `H(x, y)⁻¹`
as its multiplicative defect. -/
theorem steinbergKPCocycle_kpCorootLift_mul
    (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) {i j : Fin r} (hij : i ≠ j)
    (x y : Fˣ) :
    kpCorootLift (steinbergKPCocycle hc ψ n hn hA H c) hij x *
        kpCorootLift (steinbergKPCocycle hc ψ n hn hA H c) hij y =
      inl _ (H⁻¹ x y) * kpCorootLift (steinbergKPCocycle hc ψ n hn hA H c) hij (x * y) := by
  let σ := steinbergKPCocycle hc ψ n hn hA H c
  let σp := steinbergPushoutCocycle (r := r) hc ψ
  let Φ := steinbergDetOneMap hc ψ hn hA H c
  let hq := kpDetOneProjection_surjective σ
  let hp := projection_surjective σp
  let hg := σp.ker_projection_le_center
  let hk := σp.ker_projection_pow n hA
  let h := rootCorootPowerLift n hq hij
  let D := h x * h y * (h (x * y))⁻¹
  change kpCorootLift σ hij x * kpCorootLift σ hij y = inl σ (H⁻¹ x y) * kpCorootLift σ hij (x * y)
  have hD : D.val = kpCorootLift σ hij x * kpCorootLift σ hij y * (kpCorootLift σ hij (x * y))⁻¹ :=
    rfl
  have hDr : D.val.right = 1 := by
    have h₀ := projection_kpCorootDefect hn σ hij x y
    rw [← hD] at h₀
    exact h₀
  -- the image of the defect is the Steinberg defect
  let α : TypeARoot (r + 1) := ⟨(i.castSucc, j.castSucc), Fin.castSuccEmb.injective.ne hij⟩
  let f := steinbergPushoutHom hc ψ
  have hf : (projection σp).comp f = typeASteinbergProjection r F := rfl
  have hΦD : Φ D = inl σp (H⁻¹ x y) := by
    have h₁ := typeASteinberg_map_defect_eq_rootCoroot n hp hn hg hk f hf α x y
    rw [steinbergPushoutHom_kernel, hψ] at h₁
    rw [h₁]
    change Φ (h x * h y * (h (x * y))⁻¹) = _
    rw [map_mul, map_mul, map_inv, steinbergDetOneMap_rootCorootPowerLift,
      steinbergDetOneMap_rootCorootPowerLift, steinbergDetOneMap_rootCorootPowerLift]
    rfl
  have hΦD' : Φ D = inl σp D.val.left := by
    change inl σp D.val.left * steinbergBruhatSection hc ψ hn hA (determinantEmbedding D.val.right) = _
    rw [hDr, map_one, Section.map_one, mul_one]
  have hleft : D.val.left = H⁻¹ x y := inl_injective σp (hΦD'.symm.trans hΦD)
  have hDinl : D.val = inl σ (H⁻¹ x y) :=
    NormalizedTwoCocycle.Extension.ext hleft hDr
  rw [hD] at hDinl
  rw [← hDinl, inv_mul_cancel_right]

/-- If `ψ` is `H⁻¹` on the Steinberg torus defects (`hψ`) and the Steinberg Kazhdan–Patterson
cocycle is `torusPairing H c` on the diagonal torus (`hσ`), the cocycle satisfies the coroot
section defect condition. -/
theorem steinbergKPCocycle_corootSectionDefect
    (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y)
    (hσ : ∀ t v : Fin r → Fˣ, steinbergKPCocycle hc ψ n hn hA H c (diagonalUnits t, diagonalUnits v) =
      torusPairing H c t v)
    {i j : Fin r} (hij : i ≠ j) :
    KPCorootSectionDefect (steinbergKPCocycle hc ψ n hn hA H c) hij := by
  intro x y
  rw [steinbergKPCocycle_kpCorootLift_mul hc ψ hn hA H c hψ hij, hσ,
    torusPairing_kpRootDiagonal H c hij, MonoidHom.inv_apply, MonoidHom.inv_apply]

end Langlands.KazhdanPatterson

end
