import Langlands.Covering.KazhdanPatterson.BlockPowerComparison
import Langlands.Covering.KazhdanPatterson.CoveredLeviIndividualBlock
import Langlands.Covering.KazhdanPatterson.TwoBlockLeviNormalizer

/-! # The Weyl exchange on the covered Levi with two equal blocks -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection projection_surjective)
open Shahidi

attribute [local instance] trivialCoefficientAction

universe uF uA

private theorem coverHoms_eq_on_powerBlock
    {F : Type uF} [Field F] {A : Type uA} [CommGroup A] {r : ℕ}
    (B : BlockShape r) (e : ℕ) (he : (e : F) ≠ 0) (hexp : ∀ a : A, a ^ e = 1)
    {T : Type*} [Group T] {C : CentralTwoCocycle T A} (i : Fin B.length)
    {X : CentralTwoCocycle (GeneralLinear (B.size i) F) A}
    (f g : X.Extension →* C.Extension) (hproj : (projection C).comp f = (projection C).comp g)
    (hcoeff : ∀ a, f (inl X a) = g (inl X a))
    (x : X.Extension) (hx : projection X x ∈ determinantPowerSubgroup e (B.size i) F) :
    f x = g x := by
  have hr (y : X.Extension) : f y * (g y)⁻¹ ∈ (projection C).ker := by
    have heq : projection C (f y) = projection C (g y) := DFunLike.congr_fun hproj y
    rw [MonoidHom.mem_ker, map_mul, map_inv, heq, mul_inv_cancel]
  let d : X.Extension →* (projection C).ker :=
    { toFun := fun y => ⟨f y * (g y)⁻¹, hr y⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun y z => Subtype.ext (by
        have hcz := (Subgroup.mem_center_iff.mp (C.ker_projection_le_center (hr z)) (f y)).symm
        change f (y * z) * (g (y * z))⁻¹ = (f y * (g y)⁻¹) * (f z * (g z)⁻¹)
        simp only [map_mul, mul_inv_rev]
        calc
          _ = (f y * (f z * (g z)⁻¹)) * (g y)⁻¹ := by simp only [mul_assoc]
          _ = (f z * (g z)⁻¹) * (f y * (g y)⁻¹) := by
            rw [← hcz, mul_assoc]
          _ = _ := (Subgroup.mem_center_iff.mp (C.ker_projection_le_center (hr z)) _).symm) }
  let η := C.kernelCoefficient.comp d
  have hη : (projection X).ker ≤ η.ker := by
    intro y hy
    have hIy := X.inl_kernelCoefficient ⟨y, hy⟩
    have hfg : f y = g y := by
      change inl X (X.kernelCoefficient ⟨y, hy⟩) = y at hIy
      rw [← hIy, hcoeff]
    apply MonoidHom.mem_ker.mpr
    have hd : d y = 1 := Subtype.ext (by change f y * (g y)⁻¹ = 1; rw [hfg, mul_inv_cancel])
    change C.kernelCoefficient (d y) = 1
    rw [hd, map_one]
  let χ := (projection X).liftOfSurjective (projection_surjective X) ⟨η, hη⟩
  have hχ (y : X.Extension) : χ (projection X y) = η y := by
    simp only [χ, MonoidHom.liftOfRightInverse_comp_apply]
  let α := χ.comp (Pi.evalMonoidHom (fun j => GeneralLinear (B.size j) F) i)
  have heq := DFunLike.congr_fun (blockPowerInclusion_character_eq_one B e he hexp α)
    (Pi.mulSingle i ⟨projection X x, hx⟩)
  have h1 : χ (projection X x) = 1 := by
    change χ (((Pi.mulSingle i (⟨projection X x, hx⟩ :
      determinantPowerSubgroup e (B.size i) F) : BlockPowerLevi B e F) i).val) = 1 at heq
    simpa only [Pi.mulSingle_eq_same] using heq
  have hid := C.inl_kernelCoefficient (d x)
  change inl C (η x) = f x * (g x)⁻¹ at hid
  rw [← hχ x, h1, map_one] at hid
  exact eq_of_mul_inv_eq_one hid.symm

section Exchange

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {F : Type uF} [Field F] {A : Type uA} [CommGroup A] {r : ℕ} (h : 0 < r)

local notation "B" => (twoBlocks r r h h)
local notation "w" => (blockWeyl r r F)

variable (σ : CentralTwoCocycle (GeneralLinear (r + r) F) A) (v : σ.Extension)

private theorem projection_exchange_conj (hv : projection σ v = w⁻¹) (x : leviPreimage B σ) :
    projection σ (v * x.val * v⁻¹) =
      (B).leviEmbedding F (twoBlockLeviSwap h h F (coveredLeviBlockProjection B σ x)) := by
  calc
    _ = w⁻¹ * projection σ x.val * w := by simp only [map_mul, map_inv, hv, inv_inv]
    _ = w⁻¹ * (B).leviEmbedding F (coveredLeviBlockProjection B σ x) * w :=
      congrArg (fun y : GeneralLinear (r + r) F => w⁻¹ * y * w)
        (leviEmbedding_coveredLeviBlockProjection B σ x).symm
    _ = _ := blockWeyl_inv_conjugate_twoBlockLevi h _

private theorem projection_exchange_inv_conj (hv : projection σ v = w⁻¹) (x : leviPreimage B σ) :
    projection σ (v⁻¹ * x.val * v) =
      (B).leviEmbedding F (twoBlockLeviSwap h h F (coveredLeviBlockProjection B σ x)) := by
  calc
    _ = w * projection σ x.val * w⁻¹ := by simp only [map_mul, map_inv, hv, inv_inv]
    _ = w * (B).leviEmbedding F (coveredLeviBlockProjection B σ x) * w⁻¹ :=
      congrArg (fun y : GeneralLinear (r + r) F => w * y * w⁻¹)
        (leviEmbedding_coveredLeviBlockProjection B σ x).symm
    _ = _ := blockWeyl_conjugate_twoBlockLevi h _

/-- A lift of the inverse block permutation acts by conjugation on the covered Levi. -/
def coveredLeviTwoBlockConjugation (hv : projection σ v = w⁻¹) :
    leviPreimage B σ ≃* leviPreimage B σ where
  toFun x := ⟨v * x.val * v⁻¹, ⟨_, projection_exchange_conj h σ v hv x |>.symm⟩⟩
  invFun x := ⟨v⁻¹ * x.val * v, ⟨_, projection_exchange_inv_conj h σ v hv x |>.symm⟩⟩
  left_inv x := Subtype.ext (by change v⁻¹ * (v * x.val * v⁻¹) * v = x.val; group)
  right_inv x := Subtype.ext (by change v * (v⁻¹ * x.val * v) * v⁻¹ = x.val; group)
  map_mul' x y := Subtype.ext (by
    change v * (x.val * y.val) * v⁻¹ = (v * x.val * v⁻¹) * (v * y.val * v⁻¹)
    group)

/-- Conjugation by the Weyl lift preserves the coefficient inclusion. -/
theorem coveredLeviTwoBlockConjugation_coefficient (hv : projection σ v = w⁻¹) (a : A) :
    coveredLeviTwoBlockConjugation h σ v hv (leviPreimageCoefficientInclusion B σ a) =
      leviPreimageCoefficientInclusion B σ a := by
  apply Subtype.ext
  change v * inl σ a * v⁻¹ = inl σ a
  rw [Subgroup.mem_center_iff.mp (σ.inl_mem_center a) v, mul_assoc, mul_inv_cancel, mul_one]

/-- The exchange equivalence is continuous in the topology supplied by the local splitting. -/
def coveredLeviTwoBlockConjugationContinuous
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (hv : projection σ v = w⁻¹) (D : LocalSplitData (projection σ)) :
    letI : TopologicalSpace σ.Extension := D.topology
    leviPreimage B σ ≃ₜ* leviPreimage B σ := by
  letI : TopologicalSpace σ.Extension := D.topology
  letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  refine { toMulEquiv := coveredLeviTwoBlockConjugation h σ v hv
           continuous_toFun := ?_
           continuous_invFun := ?_ }
  · exact ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  · exact ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _

variable (κ : ∀ s, CentralTwoCocycle (GeneralLinear s F) A) (H : Fˣ →* Fˣ →* A) (c : ℤ)

local notation "Ks" => (fun i : Fin 2 => κ (BlockShape.size B i))
local notation "X" => (CentralTwoCocycle.pointwiseMul (κ r) (determinantTwist H c))
local notation "Comparison" => (NormalizedTwoCocycle.MapData (blockLeviCocycle B Ks H c)
  σ (MonoidHom.id A) (BlockShape.leviEmbedding B F))
local notation "j" => (coveredLeviBlockInclusion B σ Ks H c)

private theorem projection_blockInclusion (m : Comparison) (i : Fin 2)
    (x : (twistedBlockCocycle B Ks H c i).Extension) :
    projection σ (j m i x).val = (B).leviEmbedding F (leviBlockInclusion B i x.right) := rfl

private theorem blockInclusion_inl (m : Comparison) (i : Fin 2) (a : A) :
    (j m i (inl (twistedBlockCocycle B Ks H c i) a)).val = inl σ a := by
  change m.toMonoidHom (twistedBlockInclusion B Ks H c i
    (inl (twistedBlockCocycle B Ks H c i) a)) = _
  have hk : twistedBlockInclusion B Ks H c i (inl (twistedBlockCocycle B Ks H c i) a) =
      inl (blockLeviCocycle B Ks H c) a :=
    NormalizedTwoCocycle.Extension.ext rfl (map_one (leviBlockInclusion B i))
  rw [hk]
  exact m.toMonoidHom_inl a

private theorem swap_leviBlock_first (x : GeneralLinear r F) :
    twoBlockLeviSwap h h F (leviBlockInclusion B 0 x) = leviBlockInclusion B 1 x := by
  funext i
  fin_cases i
  · change (Pi.mulSingle (M := fun k => GeneralLinear ((B).size k) F) 0 x) 1 =
      (Pi.mulSingle (M := fun k => GeneralLinear ((B).size k) F) 1 x) 0
    erw [Pi.mulSingle_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  · change (Pi.mulSingle (M := fun k => GeneralLinear ((B).size k) F) 0 x) 0 =
      (Pi.mulSingle (M := fun k => GeneralLinear ((B).size k) F) 1 x) 1
    erw [Pi.mulSingle_eq_same]

private theorem swap_leviBlock_second (x : GeneralLinear r F) :
    twoBlockLeviSwap h h F (leviBlockInclusion B 1 x) = leviBlockInclusion B 0 x := by
  funext i
  fin_cases i
  · change (Pi.mulSingle (M := fun k => GeneralLinear ((B).size k) F) 1 x) 1 =
      (Pi.mulSingle (M := fun k => GeneralLinear ((B).size k) F) 0 x) 0
    erw [Pi.mulSingle_eq_same]
  · change (Pi.mulSingle (M := fun k => GeneralLinear ((B).size k) F) 1 x) 0 =
      (Pi.mulSingle (M := fun k => GeneralLinear ((B).size k) F) 0 x) 1
    erw [Pi.mulSingle_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)]

variable (e : ℕ) (he : (e : F) ≠ 0) (hexp : ∀ a : A, a ^ e = 1)

include he hexp in
/-- Conjugation by the Weyl lift identifies the first determinant-power block with the second. -/
theorem coveredLeviTwoBlockConjugation_first (hv : projection σ v = w⁻¹)
    (m : Comparison) (x : (X).Extension)
    (hx : projection X x ∈ determinantPowerSubgroup e r F) :
    coveredLeviTwoBlockConjugation h σ v hv (j m 0 x) = j m 1 x := by
  let f : (X).Extension →* σ.Extension := (MulAut.conj v).toMonoidHom.comp
    ((leviPreimage B σ).subtype.comp (j m 0))
  let g : (X).Extension →* σ.Extension := (leviPreimage B σ).subtype.comp (j m 1)
  apply Subtype.ext
  change f x = g x
  refine coverHoms_eq_on_powerBlock B e he hexp 0 f g ?_ ?_ x hx
  · apply MonoidHom.ext
    intro y
    change projection σ (v * (j m 0 y).val * v⁻¹) = projection σ (j m 1 y).val
    rw [map_mul, map_mul, map_inv, hv, inv_inv, projection_blockInclusion h,
      blockWeyl_inv_conjugate_twoBlockLevi h, swap_leviBlock_first h, projection_blockInclusion h]
  · intro a
    change v * (j m 0 (inl (twistedBlockCocycle B Ks H c 0) a)).val * v⁻¹ =
      (j m 1 (inl (twistedBlockCocycle B Ks H c 1) a)).val
    rw [blockInclusion_inl h σ κ H c m 0 a, blockInclusion_inl h σ κ H c m 1 a,
      Subgroup.mem_center_iff.mp (σ.inl_mem_center a) v, mul_assoc, mul_inv_cancel, mul_one]

include he hexp in
/-- Conjugation by the Weyl lift identifies the second determinant-power block with the first. -/
theorem coveredLeviTwoBlockConjugation_second (hv : projection σ v = w⁻¹)
    (m : Comparison) (x : (X).Extension)
    (hx : projection X x ∈ determinantPowerSubgroup e r F) :
    coveredLeviTwoBlockConjugation h σ v hv (j m 1 x) = j m 0 x := by
  let f : (X).Extension →* σ.Extension := (MulAut.conj v).toMonoidHom.comp
    ((leviPreimage B σ).subtype.comp (j m 1))
  let g : (X).Extension →* σ.Extension := (leviPreimage B σ).subtype.comp (j m 0)
  apply Subtype.ext
  change f x = g x
  refine coverHoms_eq_on_powerBlock B e he hexp 1 f g ?_ ?_ x hx
  · apply MonoidHom.ext
    intro y
    change projection σ (v * (j m 1 y).val * v⁻¹) = projection σ (j m 0 y).val
    rw [map_mul, map_mul, map_inv, hv, inv_inv, projection_blockInclusion h,
      blockWeyl_inv_conjugate_twoBlockLevi h, swap_leviBlock_second h, projection_blockInclusion h]
  · intro a
    change v * (j m 1 (inl (twistedBlockCocycle B Ks H c 1) a)).val * v⁻¹ =
      (j m 0 (inl (twistedBlockCocycle B Ks H c 0) a)).val
    rw [blockInclusion_inl h σ κ H c m 1 a, blockInclusion_inl h σ κ H c m 0 a,
      Subgroup.mem_center_iff.mp (σ.inl_mem_center a) v, mul_assoc, mul_inv_cancel, mul_one]

end Exchange

end Langlands.KazhdanPatterson
