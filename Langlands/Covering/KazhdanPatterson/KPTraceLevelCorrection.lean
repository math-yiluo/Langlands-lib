import Langlands.Covering.KazhdanPatterson.AmbientCentralCharacterTwist
import Langlands.Covering.KazhdanPatterson.KPTameCanonicalExtension
import Langlands.Covering.KazhdanPatterson.KPScalarPowerValues
import Langlands.Representation.Category.CentralCharacterRegularity
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # Correcting the central character at a spherical place -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Langlands.KazhdanPatterson
open GeneralLinear GeneralLinear.Iwasawa
open NormalizedTwoCocycle.Extension (projection inl sectionMap)
open Subgroup (center)
attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} [NeZero n] (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ))
set_option quotPrecheck false
local notation "A" => rootsOfUnity n F
local notation "E" => σ.Extension
local notation "K" => GeneralLinearGroup.integralSubgroup (Fin r) (FML.ringOfIntegers F)

/-- A coefficient-valued character trivial on determinant powers, chosen to
cancel the covering character on the central part of the lifted level. -/
def IsLevelCorrection (ε : FaithfulCoefficientCharacter A) (Ω : center E →* ℂˣ) (δ : E →* A) : Prop :=
  letI := D.topology
  IsLocallyConstant δ ∧ (∀ g ∈ determinantPowerPreimage σ n, δ g = 1) ∧
    ∀ z : center E, z.val ∈ D.lift.range → ε.val (δ z.val) * Ω z = 1

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem coeff_surjective (hζ : (primitiveRoots n F).Nonempty)
    (ε : FaithfulCoefficientCharacter A) (b : ℂˣ) (hb : b ^ n = 1) : ∃ a : A, ε.val a = b := by
  let f : A → rootsOfUnity n ℂ := fun a => ⟨ε.val a, by
    rw [mem_rootsOfUnity, ← map_pow, show a ^ n = 1 from Subtype.ext a.property, map_one]⟩
  have he : Function.Bijective f := by
    apply (Nat.bijective_iff_injective_and_card f).mpr
    obtain ⟨a,ha⟩ := hζ
    exact ⟨fun _ _ h => ε.property (congrArg Subtype.val h),
      (isPrimitiveRoot_of_mem_primitiveRoots ha).card_rootsOfUnity.trans (Complex.card_rootsOfUnity n).symm⟩
  obtain ⟨a,ha⟩ := he.2 ⟨b,(mem_rootsOfUnity n b).mpr hb⟩
  exact ⟨a,congrArg Subtype.val ha⟩

variable (hn : (n : F) ≠ 0) (hD : IsKPNormalizedIntegralSplitData σ D hn)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (hσ : ∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
  (hr : 0 < r) (hsk : ∀ a b, H b a = (H a b)⁻¹)
  (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ u, u ^ n = a)

include hD hσ hr hsk hrad in
theorem level_central_power (z : center E) (hz : z.val ∈ D.lift.range)
    (hp : z.val ∈ determinantPowerPreimage σ n) :
    ∃ a : Fˣ, scalar a ∈ K ∧ z.val = scalarPowerLift σ n a := by
  obtain ⟨b,a,he,rfl⟩ := exists_scalar_power_of_mem_center_of_det n σ H c hσ hr hsk hn
    (fun a => Subtype.ext a.property) hrad z.property hp
  obtain ⟨k,hk⟩ := hz
  have he' : k.val = scalar (a ^ n) := (D.projects k).symm.trans
    ((congrArg (projection σ) hk).trans he)
  have hmem : scalar (a ^ n) ∈ K := by rw [← he',← hD.1]; exact k.property
  refine ⟨a,?_,?_⟩
  · rw [← diagonalUnits_const_eq_scalar, diagonalUnits_mem_integralSubgroup_iff] at hmem ⊢
    exact fun i => mem_unitGroup_of_pow_mem (NeZero.ne n) (hmem i)
  · rw [← hk, hD.2.1 k ⟨_, he'.trans (diagonalUnits_const_eq_scalar _).symm⟩,
      he', scalarPowerLift]

include hD hσ hr hsk hrad in
/-- The unramified linear scalar character suffices to correct the covering
character on the lifted level without changing it on determinant powers. -/
theorem exists_levelCorrection (hζ : (primitiveRoots n F).Nonempty)
    (ε : FaithfulCoefficientCharacter A) (Ω : center E →* ℂˣ)
    (hu : ∀ a : Fˣ, scalar a ∈ K → Ω ⟨_,scalarPowerLift_mem_center σ n
      (fun a => Subtype.ext a.property) a⟩ = 1) :
    ∃ δ, IsLevelCorrection σ D ε Ω δ := by
  classical
  let N := center E ⊓ D.lift.range
  let χ := (Ω⁻¹).comp (Subgroup.inclusion (show N ≤ center E from inf_le_left))
  have hχ (z : N) (hz : z.val ∈ determinantPowerPreimage σ n) : χ z = 1 := by
    obtain ⟨a,ha,he⟩ := level_central_power σ D hn hD H c hσ hr hsk hrad
      ⟨z.val,z.property.1⟩ z.property.2 hz
    change (Ω ⟨z.val,z.property.1⟩)⁻¹ = 1
    rw [inv_eq_one]
    exact (congrArg Ω (Subtype.ext he)).trans (hu a ha)
  let d := determinant.comp (projection σ)
  have hc (x y : E) : x * y * x⁻¹ * y⁻¹ ∈ determinantPowerPreimage σ n := by
    change d (x * y * x⁻¹ * y⁻¹) ∈ (powMonoidHom (α := Fˣ) n).range
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm (d x) (d y),
      mul_inv_cancel_right, mul_inv_cancel]
    exact Subgroup.one_mem _
  obtain ⟨ψ,hψ,hp⟩ := CommutatorTwistModel.exists_extend_character («E» := ℂ)
    (determinantPowerPreimage σ n) N hc χ hχ
  have hpow (x : E) : ψ x ^ n = 1 := by
    rw [← map_pow]
    apply hp
    change d (x ^ n) ∈ (powMonoidHom (α := Fˣ) n).range
    exact ⟨d x,(map_pow d x n).symm⟩
  choose f hf using fun x => coeff_surjective hζ ε (ψ x) (hpow x)
  let δ : E →* A := ⟨⟨f,ε.property ((hf 1).trans ((map_one ψ).trans (map_one ε.val).symm))⟩,
    fun x y => ε.property (by change ε.val (f (x*y)) = ε.val (f x * f y); rw [map_mul ε.val,hf,hf,hf,map_mul])⟩
  have he (x : E) : ε.val (δ x) = ψ x := hf x
  let := D.topology
  let := D.isTopologicalGroup
  refine ⟨δ,?_,fun x hx => ε.property ((he x).trans ((hp x hx).trans (map_one ε.val).symm)),?_⟩
  · have ho : IsOpen (ψ.ker : Set E) :=
      ψ.ker.isOpen_of_openSubgroup (U := determinantPowerPreimageOpenSubgroup n σ hn D)
        (fun x hx => MonoidHom.mem_ker.mpr (hp x hx))
    have hinv : Function.LeftInverse (Function.invFun ε.val) ε.val := Function.leftInverse_invFun ε.property
    have hδ : ⇑δ = Function.invFun ε.val ∘ ψ := funext fun x => by
      rw [Function.comp_apply, ← he]; exact (hinv _).symm
    rw [hδ]
    exact (isLocallyConstant_of_isOpen_character_ker ψ ho).comp _
  · intro z hz
    rw [he, hψ ⟨z.val,z.property,hz⟩]
    exact inv_mul_cancel (Ω z)

end Langlands.KazhdanPatterson
