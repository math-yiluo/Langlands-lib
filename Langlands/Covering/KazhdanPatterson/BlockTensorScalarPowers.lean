import Langlands.Covering.KazhdanPatterson.KPMultisegmentCentralCharacters
import Langlands.Covering.KazhdanPatterson.KPScalarPowerValues

/-! # Scalar power lifts on the restricted block tensor

For a standard block Levi of a cover of `GL_r`, the lift of a scalar `a ^ e I` lies in the
preimage of the determinant-power Levi. With an identity comparison cochain it is the product
of the corresponding block lifts, so it acts on the restricted block tensor by the product of
the block scalars. With these lifts and the coefficients, the compatible characters of the
ambient centre are described by their values on the two kinds of generators. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape determinant scalar)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl inl_mul_sectionMap projection sectionMap)

attribute [local instance] trivialCoefficientAction

universe uF uA uV uG

section Lifts

variable {F : Type uF} [Field F] {A : Type uA} [CommGroup A] {r : ℕ}
  (B : BlockShape r) (e : ℕ) (σ : CentralTwoCocycle (GeneralLinear r F) A)
  (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) A)
  (H : Fˣ →* Fˣ →* A) (c : ℤ)

/-- The blocks `a ^ e I` of a scalar `e`-th power, in the determinant-power Levi.
The determinant of the block of size `s` is `(a ^ s) ^ e`. -/
def scalarPowerBlocks (a : Fˣ) : BlockPowerLevi B e F := fun i =>
  ⟨scalar (a ^ e), (mem_determinantPowerSubgroup e (B.size i) _).mpr ⟨a ^ B.size i, by
    rw [Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin, ← pow_mul, ← pow_mul,
      Nat.mul_comm]⟩⟩

/-- The canonical lift of `a ^ e I` belongs to the determinant-power preimage
of every standard block Levi. -/
def coveredLeviScalarPowerLift (a : Fˣ) : powerLeviPreimage B e σ :=
  ⟨scalarPowerLift σ e a, scalarPowerBlocks B e a, B.leviEmbedding_diagonalScalar F (a ^ e)⟩

@[simp]
theorem coe_coveredLeviScalarPowerLift (a : Fˣ) :
    (coveredLeviScalarPowerLift B e σ a : σ.Extension) = scalarPowerLift σ e a := rfl

/-- The canonical lift of `a ^ e I` in the determinant-power preimage of a block. -/
def blockScalarPowerLift (i : Fin B.length) (a : Fˣ) : powerFactorPreimage B e κ H c i :=
  ⟨scalarPowerLift (twistedBlockCocycle B κ H c i) e a, (scalarPowerBlocks B e a i).property⟩

variable (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
    (MonoidHom.id A) (B.leviEmbedding F)) (hexp : ∀ a : A, a ^ e = 1) (hB : 0 < B.length)

/-- For an identity comparison cochain, the tensor projection sends the block lifts of
`a ^ e I` to the ambient lift. -/
theorem localAmbientPowerPresentation_projection_blockScalarPowerLift
    (hm : ∀ g, m.cochain g = 1) (a : Fˣ) :
    (localAmbientPowerPresentation B e κ H c σ m hexp hB).projection
      (fun i => blockScalarPowerLift B e κ H c i a) = coveredLeviScalarPowerLift B e σ a := by
  apply Subtype.ext
  apply NormalizedTwoCocycle.Extension.ext
  · change MonoidHom.id A (∏ _i : Fin B.length, (1 : A)) * m.cochain _ = 1
    rw [hm, mul_one, Finset.prod_const_one, map_one]
  · exact B.leviEmbedding_diagonalScalar F (a ^ e)

end Lifts

section BlockTensor

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : Type uA} [CommGroup A] {r : ℕ}
  (B : BlockShape r) (e : ℕ) (σ : CentralTwoCocycle (GeneralLinear r F) A)
  (he : (e : F) ≠ 0) (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter A)
  (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) A)
  (H : Fˣ →* Fˣ →* A) (c : ℤ)
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
    (MonoidHom.id A) (B.leviEmbedding F)) (hexp : ∀ a : A, a ^ e = 1)
  (Dᵢ : ∀ i : Fin B.length, LocalSplitData (projection (twistedBlockCocycle B κ H c i)))
  (hB : 0 < B.length)
  (π : ∀ i : Fin B.length,
    letI : TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := (Dᵢ i).topology
    GenuineSmoothRep.{uA, max uF uA, uV} (inl (twistedBlockCocycle B κ H c i)) ε)

local notation "Tensor" => coveredLeviBlockPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB π

/-- If each block lift of `a ^ e I` acts on the `i`-th factor by `b i`, then with an
identity comparison cochain the ambient lift acts on the restricted block tensor by the
product of the `b i`. -/
theorem coveredLeviBlockPowerTensor_scalarPowerLift (hm : ∀ g, m.cochain g = 1) (a : Fˣ)
    (b : Fin B.length → ℂ)
    (hb : ∀ i,
      letI : TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := (Dᵢ i).topology
      ∀ v : (π i).obj,
        (π i).obj.representation (scalarPowerLift (twistedBlockCocycle B κ H c i) e a) v =
          b i • v) :
    letI : TopologicalSpace σ.Extension := D.topology
    ∀ v : (Tensor).obj,
      (Tensor).obj.representation (coveredLeviPowerEquiv B e σ (coveredLeviScalarPowerLift B e σ a)) v =
        (∏ i, b i) • v := by
  let : TopologicalSpace σ.Extension := D.topology
  let : ∀ i : Fin B.length, TopologicalSpace (powerFactorPreimage B e κ H c i) :=
    fun i => powerFactorPreimageTopology B e κ H c i (Dᵢ i)
  intro v
  rw [← localAmbientPowerPresentation_projection_blockScalarPowerLift B e σ κ H c m hexp hB hm a]
  have h := coveredLeviPowerTensor_projection B e σ he D ε κ H c m hexp Dᵢ hB
    (fun i => (blockPowerRestriction B e ε κ H c Dᵢ i).obj (π i))
    (fun i => blockScalarPowerLift B e κ H c i a)
  refine (LinearMap.congr_fun h v).trans ?_
  exact FiniteTensor.external_apply_of_smul _ _ b hb v

variable (hr : 0 < r) (hskew : ∀ a b, H b a = (H a b)⁻¹)
  (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ u, u ^ e = a)
  (hσ : ∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)

set_option maxHeartbeats 1000000 in
include he hexp hr hskew hrad hσ in
/-- A nonzero genuine representation of the determinant-power subgroup of the covered Levi,
on which every lift of `a ^ e I` acts by a scalar `f a`. A character of the ambient centre is
compatible with it exactly when it is genuine and takes the value `f a` at each such lift. -/
theorem centralCharacterCompatible_iff_scalarPowerLift
    (τ : letI : TopologicalSpace σ.Extension := D.topology
      GenuineSmoothRep.{uA, max uF uA, uV} (coveredLeviPowerCoefficientInclusion B e σ) ε)
    (hτ : letI : TopologicalSpace σ.Extension := D.topology; Nontrivial τ.obj)
    (f : Fˣ → ℂ)
    (hf : letI : TopologicalSpace σ.Extension := D.topology
      ∀ (a : Fˣ) (v : τ.obj),
        τ.obj.representation (coveredLeviPowerEquiv B e σ (coveredLeviScalarPowerLift B e σ a)) v =
          f a • v)
    (ω : Subgroup.center σ.Extension →* ℂˣ) :
    letI : TopologicalSpace σ.Extension := D.topology
    CentralCharacterCompatible (coveredLeviAmbientCenter B σ) (coveredLeviPowerSubgroup B e σ)
      (coveredLeviCenterCharacter B σ ω) τ.obj.representation ↔
    (∀ a, ω ⟨inl σ a, σ.inl_mem_center a⟩ = ε.val a) ∧
      ∀ a : Fˣ, (ω ⟨scalarPowerLift σ e a, scalarPowerLift_mem_center σ e hexp a⟩ : ℂ) = f a := by
  let : TopologicalSpace σ.Extension := D.topology
  let : Nontrivial τ.obj := hτ
  constructor
  · intro hω
    refine ⟨genuine_of_centralCharacterCompatible B e σ ε ω τ hω, fun a => ?_⟩
    obtain ⟨v, hv⟩ := exists_ne (0 : τ.obj)
    let s : Subgroup.center σ.Extension :=
      ⟨scalarPowerLift σ e a, scalarPowerLift_mem_center σ e hexp a⟩
    let z' := (coveredLeviAmbientCenterEquiv B σ).symm s
    have hz' : z'.val ∈ coveredLeviPowerSubgroup B e σ :=
      (mem_coveredLeviPowerSubgroup_iff B e σ z'.val).mpr
        (coveredLeviScalarPowerLift B e σ a).property
    have heq : coveredLeviCenterCharacter B σ ω z' = ω s :=
      congrArg ω ((coveredLeviAmbientCenterEquiv B σ).apply_symm_apply s)
    have hel : (⟨z'.val, hz'⟩ : coveredLeviPowerSubgroup B e σ) =
        coveredLeviPowerEquiv B e σ (coveredLeviScalarPowerLift B e σ a) := rfl
    have hact := hω z' hz' v
    rw [hel, heq, hf a v] at hact
    exact smul_left_injective ℂ hv hact.symm
  · rintro ⟨hε, hω⟩ z hz v
    let s : Subgroup.center σ.Extension := coveredLeviAmbientCenterEquiv B σ z
    have hb : s.val ∈ powerLeviPreimage B e σ :=
      (mem_coveredLeviPowerSubgroup_iff B e σ z.val).mp hz
    obtain ⟨a, b, hza, hab⟩ := exists_scalar_power_of_mem_center_of_det e σ H c hσ hr hskew he
      hexp hrad s.property (powerLeviPreimage_le_determinantPowerPreimage B e σ hb)
    have hdecomp : inl σ s.val.left * scalarPowerLift σ e b = s.val := by
      have hzpow : s.val.right = scalar (b ^ e) := hza.trans (congrArg scalar hab.symm)
      rw [scalarPowerLift, ← hzpow]
      exact inl_mul_sectionMap σ s.val
    have hc : (⟨inl σ s.val.left, σ.inl_mem_center _⟩ : Subgroup.center σ.Extension) *
        ⟨scalarPowerLift σ e b, scalarPowerLift_mem_center σ e hexp b⟩ = s :=
      Subtype.ext hdecomp
    have hp : coveredLeviPowerCoefficientInclusion B e σ s.val.left *
        coveredLeviPowerEquiv B e σ (coveredLeviScalarPowerLift B e σ b) =
          (⟨z.val, hz⟩ : coveredLeviPowerSubgroup B e σ) :=
      Subtype.ext (Subtype.ext hdecomp)
    have hχ : (coveredLeviCenterCharacter B σ ω z : ℂ) = (ε.val s.val.left : ℂ) * f b := by
      change (ω s : ℂ) = _
      have h₂ : (ω s : ℂ) = (ω ⟨inl σ s.val.left, σ.inl_mem_center _⟩ : ℂ) *
          (ω ⟨scalarPowerLift σ e b, scalarPowerLift_mem_center σ e hexp b⟩ : ℂ) := by
        rw [← Units.val_mul, ← map_mul, hc]
      rw [h₂, hε, hω]
    rw [hχ, ← hp, map_mul, Module.End.mul_apply, hf b, map_smul, τ.property, smul_smul,
      mul_comm]

include hr hskew hrad hσ in
/-- For irreducible block factors whose block lifts of `a ^ e I` act by the scalars `b a i`,
and an identity comparison cochain, a character of the ambient centre is compatible with the
restricted block tensor exactly when it is genuine and its value at the ambient lift of
`a ^ e I` is the product of the `b a i`. -/
theorem coveredLeviBlockPowerTensor_compatible_iff_scalarPowerLift
    (hirr : ∀ i,
      letI : TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := (Dᵢ i).topology
      (π i).obj.IsIrreducible)
    (hm : ∀ g, m.cochain g = 1) (b : Fˣ → Fin B.length → ℂ)
    (hb : ∀ a i,
      letI : TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := (Dᵢ i).topology
      ∀ v : (π i).obj,
        (π i).obj.representation (scalarPowerLift (twistedBlockCocycle B κ H c i) e a) v =
          b a i • v)
    (ω : Subgroup.center σ.Extension →* ℂˣ) :
    letI : TopologicalSpace σ.Extension := D.topology
    CentralCharacterCompatible (coveredLeviAmbientCenter B σ) (coveredLeviPowerSubgroup B e σ)
      (coveredLeviCenterCharacter B σ ω) (Tensor).obj.representation ↔
    (∀ a, ω ⟨inl σ a, σ.inl_mem_center a⟩ = ε.val a) ∧
      ∀ a : Fˣ, (ω ⟨scalarPowerLift σ e a, scalarPowerLift_mem_center σ e hexp a⟩ : ℂ) =
        ∏ i, b a i :=
  centralCharacterCompatible_iff_scalarPowerLift B e σ he D ε H c hexp hr hskew hrad hσ (Tensor)
    (coveredLeviBlockPowerTensor_nontrivial B e σ he D ε κ H c m hexp Dᵢ hB π hirr)
    (fun a => ∏ i, b a i)
    (fun a => coveredLeviBlockPowerTensor_scalarPowerLift B e σ he D ε κ H c m hexp Dᵢ hB π hm a
      (b a) (hb a)) ω

end BlockTensor

end Langlands.KazhdanPatterson
