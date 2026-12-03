import Langlands.Shimura.Unitary.HarrisArchimedeanPair
import Langlands.Shimura.Unitary.UnitaryArchimedeanCoefficient

/-! # The norm-one pair of the Harris similitude group -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura

universe v

variable (n : ℕ) (I : Type v) [DecidableEq I] (d : I)

/-- The actual norm-one real group of the Harris matrix model. Its inclusion in the
similitude group identifies it with the kernel of the multiplier. -/
abbrev HarrisUnitaryGroup := (harrisArchimedeanInvolution n I d).unitary

/-- The subgroup `K_c = K_∞ ∩ G^1` in the norm-one group. -/
def harrisUnitaryCompact : Subgroup (HarrisUnitaryGroup n I d) :=
  (harrisKInfinity n I d).comap (harrisArchimedeanInvolution n I d).unitaryInclusion

/-- Include `K_c` into the actual Harris centralizer `K_∞`. -/
def harrisUnitaryCompactInclusion : harrisUnitaryCompact n I d →* harrisKInfinity n I d where
  toFun k := ⟨(harrisArchimedeanInvolution n I d).unitaryInclusion k.1, k.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

/-- Include the complexified Lie algebra of the norm-one group in the similitude Lie algebra
by setting the multiplier coordinate to zero. -/
def harrisUnitaryLieInclusion : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ HarrisLieAlgebra n I where
  toFun X := HarrisLieAlgebra.mk 0 X.matrices
  map_add' _ _ := by
    apply HarrisLieAlgebra.ext
    · change (0 : ℂ) = 0 + 0
      simp
    · rfl
  map_smul' c _ := by
    apply HarrisLieAlgebra.ext
    · change (0 : ℂ) = c • (0 : ℂ)
      simp
    · rfl
  map_lie' := by
    intro X Y
    apply HarrisLieAlgebra.ext
    · change (0 : ℂ) = 0 * 0 - 0 * 0
      simp
    · rfl

/-- The compact Lie algebra inside the complexified norm-one Lie algebra. -/
def harrisUnitaryCompactLie : LieSubalgebra ℂ (HarrisUnitaryLieAlgebra n I) :=
  (harrisKAlgebra n I d).comap (harrisUnitaryLieInclusion n I)

/-- The adjoint action of the norm-one group on its complexified Lie algebra. -/
def HarrisUnitaryGroup.adjoint : Representation ℂ (HarrisUnitaryGroup n I d) (HarrisUnitaryLieAlgebra n I) where
  toFun g :=
    let u : (HarrisUnitaryLieAlgebra n I)ˣ := g.1
    LinearMap.mulRight ℂ u⁻¹.val ∘ₗ LinearMap.mulLeft ℂ u.val
  map_one' := by
    apply LinearMap.ext
    intro x
    change 1 * x * 1 = x
    simp
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    let u : (HarrisUnitaryLieAlgebra n I)ˣ := g.1
    let v : (HarrisUnitaryLieAlgebra n I)ˣ := h.1
    change (u * v).val * x * ((u * v)⁻¹).val =
      u.val * (v.val * x * (v⁻¹).val) * (u⁻¹).val
    simp [mul_assoc]

/-- The coordinate formula for the norm-one adjoint action. -/
theorem HarrisUnitaryGroup.adjoint_apply (g : HarrisUnitaryGroup n I d) (X : HarrisUnitaryLieAlgebra n I) :
    let u : (HarrisUnitaryLieAlgebra n I)ˣ := g.1
    HarrisUnitaryGroup.adjoint n I d g X = u.val * X * (u⁻¹).val :=
  rfl

/-- The adjoint action of the norm-one group preserves the Lie bracket. -/
theorem HarrisUnitaryGroup.adjoint_lie (g : HarrisUnitaryGroup n I d) (X Y : HarrisUnitaryLieAlgebra n I) :
    HarrisUnitaryGroup.adjoint n I d g ⁅X, Y⁆ = ⁅HarrisUnitaryGroup.adjoint n I d g X, HarrisUnitaryGroup.adjoint n I d g Y⁆ := by
  let u : (HarrisUnitaryLieAlgebra n I)ˣ := g.1
  change u.val * ⁅X, Y⁆ * (u⁻¹).val =
    ⁅u.val * X * (u⁻¹).val, u.val * Y * (u⁻¹).val⁆
  simp only [HarrisUnitaryLieAlgebra.lie_def, mul_sub, sub_mul, mul_assoc,
    Units.inv_mul_cancel_left]

/-- The norm-one Lie inclusion intertwines the adjoint actions. -/
theorem harrisUnitaryLieInclusion_ad (g : HarrisUnitaryGroup n I d)
    (X : HarrisUnitaryLieAlgebra n I) :
    harrisUnitaryLieInclusion n I (HarrisUnitaryGroup.adjoint n I d g X) =
      harrisAd n I d ((harrisArchimedeanInvolution n I d).unitaryInclusion g)
        (harrisUnitaryLieInclusion n I X) := by
  apply HarrisLieAlgebra.ext
  · rw [harrisAd_apply]
    simp [harrisUnitaryLieInclusion]
  · simp only [matrices_harrisAd, ← map_inv, harrisUnitaryLieInclusion,
      LieHom.coe_mk, HarrisLieAlgebra.matrices_mk, HarrisUnitaryGroup.adjoint_apply,
      HarrisUnitaryLieAlgebra.matrices_mul]
    rfl

/-- The pair data `(𝔤¹, K_c)` using the entrywise norm-one tangent relation.
For finite `I`, these are the data of the norm-one real Lie group and its compact stabilizer. -/
def harrisUnitaryStabilizerPair : Archimedean.HarishChandraPair (harrisUnitaryCompact n I d)
    (HarrisUnitaryLieAlgebra n I) where
  kAlgebra := harrisUnitaryCompactLie n I d
  realForm := harrisUnitaryRealForm n I d
  ad := (HarrisUnitaryGroup.adjoint n I d).comp (harrisUnitaryCompact n I d).subtype
  ad_lie k X Y := HarrisUnitaryGroup.adjoint_lie n I d k.1 X Y
  ad_mem_kAlgebra k X hX := by
    change harrisUnitaryLieInclusion n I (HarrisUnitaryGroup.adjoint n I d k.1 X) ∈ harrisKAlgebra n I d
    rw [harrisUnitaryLieInclusion_ad]
    exact harrisAd_mem_kAlgebra n I d (harrisUnitaryCompactInclusion n I d k) _ hX
  IsTangent γ X := IsHarrisUnitaryTangent (fun t => (γ t : HarrisUnitaryGroup n I d)) X

/-- The coset space `G¹ / K_c`, realizing the positive symmetric space for a finite
Harris signature. -/
abbrev HarrisUnitaryDomain := HarrisUnitaryGroup n I d ⧸ harrisUnitaryCompact n I d

end Langlands.Shimura
