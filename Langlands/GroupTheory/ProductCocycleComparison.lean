import Langlands.GroupTheory.CentralCocycle
import Langlands.GroupTheory.CocycleMap
import Mathlib.GroupTheory.NoncommPiCoprod

/-! # Central cocycles on finite products from block restrictions and commutators -/

namespace Langlands.CentralTwoCocycle

open NormalizedTwoCocycle.Extension (inl projection sectionMap sectionMap_mul)

attribute [local instance] trivialCoefficientAction

variable {ι A : Type*} [CommGroup A]
  {M : ι → Type*} [∀ i, Group (M i)]

/-- The pointwise ratio of two central cocycles on a finite product. -/
def ratioCocycle (σ τ : CentralTwoCocycle (∀ i, M i) A) : CentralTwoCocycle (∀ i, M i) A :=
  σ.pointwiseMul (τ.map invMonoidHom)

@[simp]
theorem ratioCocycle_apply (σ τ : CentralTwoCocycle (∀ i, M i) A) (x y : ∀ i, M i) :
    ratioCocycle σ τ (x, y) = σ (x, y) / τ (x, y) :=
  (div_eq_mul_inv _ _).symm

variable [DecidableEq ι]

variable (σ τ : CentralTwoCocycle (∀ i, M i) A)
  (hsame : ∀ i (x y : M i), σ (Pi.mulSingle i x, Pi.mulSingle i y) =
    τ (Pi.mulSingle i x, Pi.mulSingle i y))

private def ratioBlockLift (i : ι) : M i →* (ratioCocycle σ τ).Extension where
  toFun x := sectionMap (ratioCocycle σ τ) (Pi.mulSingle i x)
  map_one' := by
    simp only [Pi.mulSingle_one]
    rfl
  map_mul' x y := by
    change sectionMap (ratioCocycle σ τ) (Pi.mulSingle i (x * y)) =
      sectionMap (ratioCocycle σ τ) (Pi.mulSingle i x) * sectionMap (ratioCocycle σ τ) (Pi.mulSingle i y)
    rw [sectionMap_mul, ratioCocycle_apply, hsame, div_self', map_one, one_mul]
    exact congrArg (sectionMap (ratioCocycle σ τ)) ((MonoidHom.mulSingle M i).map_mul x y)

variable (hcross : ∀ i j, i ≠ j → ∀ (x : M i) (y : M j),
  σ (Pi.mulSingle i x, Pi.mulSingle j y) / σ (Pi.mulSingle j y, Pi.mulSingle i x) =
    τ (Pi.mulSingle i x, Pi.mulSingle j y) / τ (Pi.mulSingle j y, Pi.mulSingle i x))

include hcross in
private theorem ratioBlockLift_commute :
    Pairwise fun i j => ∀ (x : M i) (y : M j),
      Commute (ratioBlockLift σ τ hsame i x) (ratioBlockLift σ τ hsame j y) := by
  intro i j hij x y
  let a := Pi.mulSingle i x
  let b := Pi.mulSingle j y
  let κ := ratioCocycle σ τ
  have hbase : Commute a b := Pi.mulSingle_commute hij x y
  have hκ : κ (a, b) = κ (b, a) := by
    rw [ratioCocycle_apply, ratioCocycle_apply]
    exact div_eq_div_iff_div_eq_div.mp (hcross i j hij x y)
  change sectionMap κ a * sectionMap κ b = sectionMap κ b * sectionMap κ a
  rw [sectionMap_mul, sectionMap_mul, hκ, hbase.eq]

variable [Fintype ι]

/-- If same-block cocycles and distinct-block commutators agree, the ratio extension splits. -/
def productRatioSplitting : (∀ i, M i) →* (ratioCocycle σ τ).Extension :=
  MonoidHom.noncommPiCoprod (ratioBlockLift σ τ hsame) (ratioBlockLift_commute σ τ hsame hcross)

@[simp]
theorem productRatioSplitting_mulSingle (i : ι) (x : M i) :
    productRatioSplitting σ τ hsame hcross (Pi.mulSingle i x) =
      sectionMap (ratioCocycle σ τ) (Pi.mulSingle i x) :=
  MonoidHom.noncommPiCoprod_mulSingle _ _ _

@[simp]
theorem productRatioSplitting_right (x : ∀ i, M i) :
    (productRatioSplitting σ τ hsame hcross x).right = x := by
  have h : (projection (ratioCocycle σ τ)).comp (productRatioSplitting σ τ hsame hcross) =
      MonoidHom.id (∀ i, M i) := by
    apply MonoidHom.pi_ext
    intro i y
    simp only [MonoidHom.comp_apply, productRatioSplitting_mulSingle,
      NormalizedTwoCocycle.Extension.projection_sectionMap, MonoidHom.id_apply]
  exact DFunLike.congr_fun h x

/-- The inverse coefficient of the ratio splitting is the comparison cochain. -/
def productComparisonMapData :
    NormalizedTwoCocycle.MapData σ τ (MonoidHom.id A) (MonoidHom.id (∀ i, M i)) where
  cochain x := (productRatioSplitting σ τ hsame hcross x).left⁻¹
  equivariant _ _ := rfl
  compatible x y := by
    let s := productRatioSplitting σ τ hsame hcross
    have h := congrArg NormalizedTwoCocycle.Extension.left (s.map_mul x y)
    change (s (x * y)).left = (s x).left * (s y).left * ratioCocycle σ τ ((s x).right, (s y).right) at h
    change σ (x, y) * (s (x * y)).left⁻¹ = (s x).left⁻¹ * (s y).left⁻¹ * τ (x, y)
    simp only [s, productRatioSplitting_right, ratioCocycle_apply] at h
    change (s (x * y)).left = (s x).left * (s y).left * (σ (x, y) / τ (x, y)) at h
    rw [h]
    simp [div_eq_mul_inv, mul_comm, mul_assoc]

@[simp]
theorem productComparisonMapData_cochain_mulSingle (i : ι) (x : M i) :
    (productComparisonMapData σ τ hsame hcross).cochain (Pi.mulSingle i x) = 1 := by
  simp [productComparisonMapData]

/-- The comparison fixes the coefficient group and preserves the base. -/
noncomputable def productCoverEquiv : σ.Extension ≃* τ.Extension :=
  (productComparisonMapData σ τ hsame hcross).toMulEquiv Function.bijective_id Function.bijective_id

@[simp]
theorem productCoverEquiv_right (x : σ.Extension) :
    (productCoverEquiv σ τ hsame hcross x).right = x.right := rfl

@[simp]
theorem productCoverEquiv_inl (a : A) :
    productCoverEquiv σ τ hsame hcross (inl σ a) = inl τ a :=
  (productComparisonMapData σ τ hsame hcross).toMonoidHom_inl a

end Langlands.CentralTwoCocycle
