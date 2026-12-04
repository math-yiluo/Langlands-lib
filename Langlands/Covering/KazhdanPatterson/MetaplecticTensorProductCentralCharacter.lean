import Langlands.Covering.KazhdanPatterson.AmbientCentralCharacterTwist
import Langlands.Covering.KazhdanPatterson.GenuineMetaplecticTensorProduct
import Langlands.Covering.KazhdanPatterson.LocalSplitSigmaCompact

/-! # Comparing central characters of metaplectic tensor products -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape scalar)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection)
open scoped BigOperators

attribute [local instance] trivialCoefficientAction

universe uF uA uV uG

/-- An external tensor of scalar actions acts by the product of the scalars. -/
theorem FiniteTensor.external_apply_of_smul {k : ℕ} {Γ : Fin k → Type uG} [∀ i, Group (Γ i)]
    {V : Fin k → Type uV} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (ρ : ∀ i, Representation ℂ (Γ i) (V i)) (x : ∀ i, Γ i) (b : Fin k → ℂ)
    (hb : ∀ i v, ρ i (x i) v = b i • v) (v : PiTensorProduct ℂ V) :
    FiniteTensor.external ρ x v = (∏ i, b i) • v := by
  induction v using PiTensorProduct.induction_on with
  | smul_tprod t v =>
    simp only [map_smul, FiniteTensor.external_tprod]
    rw [show (fun i => ρ i (x i) (v i)) = (fun i => b i • v i) from funext (fun i => hb i (v i)),
      MultilinearMap.map_smul_univ]
    exact smul_comm _ _ _
  | add v w hv hw => simp only [map_add, hv, hw, smul_add]

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : Type uA} [CommGroup A] [Countable A] {r : ℕ}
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
  (hirr : ∀ i,
    letI : TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := (Dᵢ i).topology
    (π i).obj.IsIrreducible)
  (hr : 0 < r) (hskew : ∀ a b, H b a = (H a b)⁻¹)
  (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ u, u ^ e = a)
  (hσ : ∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
  (hκ : ∀ (i : Fin B.length) (t u : Fin (B.size i) → Fˣ),
    twistedBlockCocycle B κ H c i (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)

local notation "T" => coveredLeviBlockPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB π
local notation "IsProduct" => IsGenuineMetaplecticTensorProduct B e σ he D ε κ H c m hexp Dᵢ hB π

set_option maxHeartbeats 1000000 in
include hirr hr hskew hrad hσ hκ in
/-- The ambient centre on the determinant-power subgroup acts by scalars on the block tensor. -/
theorem exists_scalar_coveredLeviBlockPowerTensor (z : Subgroup.center σ.Extension)
    (hz : z.val ∈ powerLeviPreimage B e σ) :
    letI : TopologicalSpace σ.Extension := D.topology
    ∃ a : ℂ, ∀ v : (T).obj, (T).obj.representation (coveredLeviPowerEquiv B e σ ⟨z.val, hz⟩) v = a • v := by
  let : TopologicalSpace σ.Extension := D.topology
  let : ∀ i, TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := fun i => (Dᵢ i).topology
  let : ∀ i, TopologicalSpace (powerFactorPreimage B e κ H c i) :=
    fun i => powerFactorPreimageTopology B e κ H c i (Dᵢ i)
  obtain ⟨a, b, ha, hb⟩ := exists_scalar_power_of_mem_center_of_det e σ H c hσ hr hskew he hexp hrad
    z.property (powerLeviPreimage_le_determinantPowerPreimage B e σ hz)
  let p := localAmbientPowerPresentation B e κ H c σ m hexp hB
  obtain ⟨x, hx⟩ := p.surjective (⟨z.val, hz⟩ : powerLeviPreimage B e σ)
  have hpr := congrArg (fun y : powerLeviPreimage B e σ => y.val.right) hx
  change B.leviEmbedding F (fun i => (x i).val.right) = z.val.right at hpr
  rw [ha, ← B.leviEmbedding_diagonalScalar F a] at hpr
  have hcenter (i : Fin B.length) : (x i).val ∈ Subgroup.center (twistedBlockCocycle B κ H c i).Extension := by
    apply (cover_mem_center_iff_scalar_power _ H c (hκ i) (B.positive i) hskew e he hexp hrad _).mpr
    refine ⟨a, congrFun (B.leviEmbedding_injective F hpr) i,
      b ^ ((B.size i : ℤ) - 1 + 2 * B.size i * c), ?_⟩
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hb]
  have hχ (i : Fin B.length) := exists_centralCharacter_of_irreducible_localCover
    (twistedBlockCocycle B κ H c i) (Dᵢ i) (π i).obj (hirr i)
  choose χ hχ using hχ
  let V := fun i => (blockPowerRestriction B e ε κ H c Dᵢ i).obj (π i)
  let aᵢ (i : Fin B.length) : ℂ := χ i ⟨(x i).val, hcenter i⟩
  refine ⟨∏ i, aᵢ i, fun v => ?_⟩
  rw [← hx]
  change (coveredLeviPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB V).obj.representation
    (coveredLeviPowerEquiv B e σ (p.projection x)) v = _
  rw [coveredLeviPowerTensor_projection B e σ he D ε κ H c m hexp Dᵢ hB V x]
  exact FiniteTensor.external_apply_of_smul (fun i => (V i).obj.representation) x aᵢ
    (fun i w => hχ i ⟨(x i).val, hcenter i⟩ w) v

variable (ω ω' : Subgroup.center σ.Extension →* ℂˣ)
  (τ τ' : letI : TopologicalSpace σ.Extension := D.topology
    GenuineSmoothRep.{uA, max uF uA, uV} (leviPreimageCoefficientInclusion B σ) ε)

set_option maxHeartbeats 1000000 in
include hirr hr hskew hrad hσ hκ in
/-- Realizations of the same block tensor agree on the ambient centre meeting the power subgroup. -/
theorem centralCharacter_eq_of_tensor_products (hτ : IsProduct ω τ) (hτ' : IsProduct ω' τ')
    (z : Subgroup.center σ.Extension) (hz : z.val ∈ powerLeviPreimage B e σ) : ω z = ω' z := by
  let : TopologicalSpace σ.Extension := D.topology
  obtain ⟨a, ha⟩ := exists_scalar_coveredLeviBlockPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB π
    hirr hr hskew hrad hσ hκ z hz
  have eq_scalar (θ : Subgroup.center σ.Extension →* ℂˣ)
      (X : GenuineSmoothRep.{uA, max uF uA, uV} (leviPreimageCoefficientInclusion B σ) ε)
      (hX : IsProduct θ X) : (θ z : ℂ) = a := by
    obtain ⟨_, hθ, f, v, hv⟩ := hX
    have h := (SmoothRep.hom f).isIntertwining _ _ (coveredLeviPowerEquiv B e σ ⟨z.val, hz⟩) v
    rw [ha v, map_smul] at h
    let w : X.obj := SmoothRep.hom f v
    change a • w = X.obj.representation ⟨z.val, center_le_leviPreimage B σ z.property⟩ w at h
    exact smul_left_injective ℂ (show w ≠ 0 from hv) (h.trans (hθ z w)).symm
  exact Units.ext ((eq_scalar ω τ hτ).trans (eq_scalar ω' τ' hτ').symm)

include hirr hr hskew hrad hσ hκ in
/-- The ratio of the two realized central characters is supplied by a smooth ambient twist. -/
theorem exists_smoothCharacter_of_tensor_products (hτ : IsProduct ω τ) (hτ' : IsProduct ω' τ') :
    letI : TopologicalSpace σ.Extension := D.topology
    ∃ χ : Induction.SmoothCharacter ℂ σ.Extension,
      (∀ z : Subgroup.center σ.Extension, χ.toMonoidHom z * ω z = ω' z) ∧
      ∀ x ∈ determinantPowerPreimage σ e, χ.toMonoidHom x = 1 := by
  obtain ⟨χ, hχ, hpow⟩ := exists_smoothCharacter_extend_center_of_powerLevi
    B e σ H c hσ hr hskew he hexp hrad D (ω' / ω) (fun z hz => by
      rw [MonoidHom.div_apply, div_eq_one, centralCharacter_eq_of_tensor_products B e σ he D ε
        κ H c m hexp Dᵢ hB π hirr hr hskew hrad hσ hκ ω ω' τ τ' hτ hτ' z hz])
  exact ⟨χ, fun z => by rw [hχ z, MonoidHom.div_apply, div_mul_cancel], hpow⟩

end Langlands.KazhdanPatterson
