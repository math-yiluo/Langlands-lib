import Langlands.Covering.KazhdanPatterson.BlockCocycle
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # The central product over the determinant-power block subgroup -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape determinant)
open NormalizedTwoCocycle.Extension (inl)

attribute [local instance] trivialCoefficientAction

universe uF uA

variable {F : Type uF} [Field F] {r : ℕ}

/-- The subgroup of matrices whose determinant is an `e`-th power in the field. -/
def determinantPowerSubgroup (e m : ℕ) (F : Type uF) [Field F] : Subgroup (GeneralLinear m F) :=
  (powMonoidHom (α := Fˣ) e).range.comap determinant

@[simp]
theorem mem_determinantPowerSubgroup (e m : ℕ) (g : GeneralLinear m F) :
    g ∈ determinantPowerSubgroup e m F ↔ ∃ a : Fˣ, a ^ e = determinant g := Iff.rfl

instance determinantPowerSubgroup_normal (e m : ℕ) : (determinantPowerSubgroup e m F).Normal :=
  inferInstanceAs (((powMonoidHom (α := Fˣ) e).range.comap determinant).Normal)

variable (B : BlockShape r) (e : ℕ)

/-- The blockwise determinant-power subgroup in product coordinates. -/
abbrev BlockPowerLevi (F : Type uF) [Field F] := ∀ i : Fin B.length, determinantPowerSubgroup e (B.size i) F

/-- Include the blockwise determinant-power matrices in the product Levi. -/
def blockPowerInclusion : BlockPowerLevi B e F →* B.Levi F where
  toFun x i := (x i).val
  map_one' := rfl
  map_mul' _ _ := rfl

theorem blockPowerInclusion_injective : Function.Injective (blockPowerInclusion (F := F) B e) :=
  fun _ _ h => funext fun i => Subtype.ext (congrFun h i)

variable {A : Type uA} [CommGroup A]
  (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) A)
  (H : Fˣ →* Fˣ →* A) (c : ℤ)

/-- The restriction of the full twisted block cocycle to the determinant-power Levi. -/
def blockPowerLeviCocycle : CentralTwoCocycle (BlockPowerLevi B e F) A :=
  (blockLeviCocycle B κ H c).pullback (blockPowerInclusion B e)

/-- The individual twisted block covers restricted over the determinant-power subgroups. -/
def blockPowerFactorCocycle (i : Fin B.length) :
    CentralTwoCocycle (determinantPowerSubgroup e (B.size i) F) A :=
  ((κ i).pointwiseMul (determinantTwist H c)).pullback (determinantPowerSubgroup e (B.size i) F).subtype

variable (hexp : ∀ a : A, a ^ e = 1)

include hexp in
private theorem hilbert_det_eq_one (i : Fin B.length) (x : determinantPowerSubgroup e (B.size i) F) (y : Fˣ) :
    H (determinant x.val) y = 1 := by
  obtain ⟨a, ha⟩ := x.property
  change a ^ e = determinant x.val at ha
  rw [← ha, map_pow, MonoidHom.pow_apply, hexp]

include hexp in
/-- The individual determinant twists vanish on the power subgroup. -/
theorem blockPowerFactorCocycle_apply (i : Fin B.length) (x y : determinantPowerSubgroup e (B.size i) F) :
    blockPowerFactorCocycle B e κ H c i (x, y) = κ i (x.val, y.val) := by
  simp only [blockPowerFactorCocycle, CentralTwoCocycle.pullback_apply,
    CentralTwoCocycle.pointwiseMul_apply, Subgroup.subtype_apply, determinantTwist_apply,
    hilbert_det_eq_one B e H hexp, one_zpow, mul_one]

include hexp in
/-- The mixed Hilbert factors and the total twist vanish on the blockwise power subgroup. -/
theorem blockPowerLeviCocycle_apply (x y : BlockPowerLevi B e F) :
    blockPowerLeviCocycle B e κ H c (x, y) = ∏ i, κ i ((x i).val, (y i).val) := by
  rw [blockPowerLeviCocycle, CentralTwoCocycle.pullback_apply, blockLeviCocycle_apply, torusPairing_apply]
  let a := blockDeterminants B (blockPowerInclusion B e x)
  let b := blockDeterminants B (blockPowerInclusion B e y)
  have ha (i : Fin B.length) (t : Fˣ) : H (a i) t = 1 := hilbert_det_eq_one B e H hexp i (x i) t
  have hp : (∏ ij ∈ (Finset.univ : Finset (Fin B.length × Fin B.length)).filter (fun ij => ij.1 < ij.2),
      H (a ij.1) (b ij.2)) = 1 := Finset.prod_eq_one (fun ij _ => ha ij.1 (b ij.2))
  have hd : H (diagonalDeterminant a) (diagonalDeterminant b) = 1 := by
    rw [diagonalDeterminant_apply, map_prod, MonoidHom.finsetProd_apply]
    exact Finset.prod_eq_one (fun i _ => ha i (diagonalDeterminant b))
  change (∏ i, κ i ((x i).val, (y i).val)) * (_ * _) = _
  simp only [diagonalDeterminant_apply] at hd
  rw [hp, hd, one_zpow, one_mul, mul_one]

local notation "E" => (NormalizedTwoCocycle.Extension (blockPowerLeviCocycle B e κ H c))
local notation "Eᵢ" => (fun i => NormalizedTwoCocycle.Extension (blockPowerFactorCocycle B e κ H c i))

include hexp in
/-- Multiply scalar coordinates and retain the full tuple of power-block matrices. -/
def blockPowerProductHom : (∀ i, Eᵢ i) →* E where
  toFun x := ⟨∏ i, (x i).left, fun i => (x i).right⟩
  map_one' := NormalizedTwoCocycle.Extension.ext (by simp) rfl
  map_mul' x y := by
    apply NormalizedTwoCocycle.Extension.ext
    · change (∏ i, (x i * y i).left) = (∏ i, (x i).left) * (∏ i, (y i).left) *
        blockPowerLeviCocycle B e κ H c ((fun i => (x i).right), (fun i => (y i).right))
      rw [blockPowerLeviCocycle_apply B e κ H c hexp, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      rw [NormalizedTwoCocycle.Extension.mul_left]
      change (x i).left * (y i).left * blockPowerFactorCocycle B e κ H c i ((x i).right, (y i).right) = _
      rw [blockPowerFactorCocycle_apply B e κ H c hexp]
    · rfl

/-- The block product surjects when the composition has at least one block. -/
theorem blockPowerProductHom_surjective (hB : 0 < B.length) :
    Function.Surjective (blockPowerProductHom B e κ H c hexp) := by
  intro x
  let i : Fin B.length := ⟨0, hB⟩
  refine ⟨fun j => ⟨(Pi.mulSingle i x.left : Fin B.length → A) j, x.right j⟩, ?_⟩
  apply NormalizedTwoCocycle.Extension.ext
  · exact Fintype.prod_pi_mulSingle' i x.left
  · rfl

/-- The product-one scalar subgroup of the separate factors. -/
def productOneCoefficients : Subgroup (Fin B.length → A) :=
  (diagonalDeterminant (r := B.length) (U := A)).ker

/-- The independent scalar inclusions into the separate covered blocks. -/
def blockPowerScalarProduct : (Fin B.length → A) →* (∀ i, Eᵢ i) where
  toFun a i := inl (blockPowerFactorCocycle B e κ H c i) (a i)
  map_one' := funext fun _ => map_one _
  map_mul' a b := funext fun i => map_mul _ (a i) (b i)

/-- The kernel of the block product consists precisely of the product-one scalar tuples. -/
theorem ker_blockPowerProductHom : (blockPowerProductHom B e κ H c hexp).ker =
    (productOneCoefficients (A := A) B).map (blockPowerScalarProduct B e κ H c) := by
  ext x
  constructor
  · intro hx
    refine ⟨fun i => (x i).left, ?_, ?_⟩
    · exact congrArg NormalizedTwoCocycle.Extension.left (MonoidHom.mem_ker.mp hx)
    · funext i
      apply NormalizedTwoCocycle.Extension.ext
      · rfl
      · exact (congrFun (congrArg NormalizedTwoCocycle.Extension.right (MonoidHom.mem_ker.mp hx)) i).symm
  · rintro ⟨a, ha, rfl⟩
    apply MonoidHom.mem_ker.mpr
    exact NormalizedTwoCocycle.Extension.ext (MonoidHom.mem_ker.mp ha) rfl

/-- The central product quotient of the separate covers over the power subgroup. -/
noncomputable def blockPowerCentralProductEquiv (hB : 0 < B.length) :
    (∀ i, Eᵢ i) ⧸ (blockPowerProductHom B e κ H c hexp).ker ≃* E :=
  QuotientGroup.quotientKerEquivOfSurjective (blockPowerProductHom B e κ H c hexp)
    (blockPowerProductHom_surjective B e κ H c hexp hB)

end Langlands.KazhdanPatterson
