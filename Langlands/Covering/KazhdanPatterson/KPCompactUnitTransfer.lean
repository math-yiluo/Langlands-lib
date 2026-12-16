import Langlands.Covering.KazhdanPatterson.KPTameUnitMatch
import Langlands.Covering.KazhdanPatterson.KPTemperedScalarExtension
import Langlands.Covering.KazhdanPatterson.KPSphericalBasisNormalization

/-! # Compact unit transfer from the spherical unit identity -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson
open GeneralLinear (scalar)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection inl_injective projection_inl)
open Conductor
attribute [local instance] trivialCoefficientAction

section Character
variable {G A : Type} [Group G] [TopologicalSpace G] [CommGroup A]
  (σ : CentralTwoCocycle G A) (D : LocalSplitData (projection σ)) (ε : A →* ℂˣ)

/-- Central characters that agree with the prescribed coefficient and are trivial on the
central elements of the splitting subgroup. -/
def KPUnramifiedCoefficientExtension (η : Subgroup.center σ.Extension →* ℂˣ) : Prop :=
  (∀ a, η ⟨inl σ a, σ.inl_mem_center a⟩ = ε a) ∧
    ∀ z : Subgroup.center σ.Extension, z.val ∈ D.lift.range → η z = 1

theorem exists_kpUnramifiedCoefficientExtension :
    ∃ η, KPUnramifiedCoefficientExtension σ D ε η := by
  let i : A →* Subgroup.center σ.Extension := (inl σ).codRestrict _ σ.inl_mem_center
  have hi : Function.Injective i := fun _ _ h => inl_injective σ (congrArg Subtype.val h)
  let e := MonoidHom.ofInjective hi
  let θ := ε.comp e.symm.toMonoidHom
  let U := D.lift.range.comap (Subgroup.center σ.Extension).subtype
  have hu (x y : Subgroup.center σ.Extension) : x * y * x⁻¹ * y⁻¹ ∈ U := by
    have he : x * y = y * x := Subtype.ext (Subgroup.mem_center_iff.mp y.property x.val)
    rw [he, mul_inv_cancel_right, mul_inv_cancel]
    exact U.one_mem
  have ht (z : i.range) (hz : z.val ∈ U) : θ z = 1 := by
    obtain ⟨a, rfl⟩ := e.surjective z
    obtain ⟨k, hk⟩ := (show inl σ a ∈ D.lift.range from hz)
    have hk1 : k = 1 := Subtype.ext (by
      change k.val = 1
      rw [← D.projects, hk, projection_inl])
    have ha : a = 1 := inl_injective σ (by rw [← hk, hk1, map_one, map_one])
    rw [ha, map_one, map_one]
  obtain ⟨η, hη, hU⟩ := CommutatorTwistModel.exists_extend_character U i.range hu θ ht
  refine ⟨η, fun a => (hη (e a)).trans ?_, fun z hz => hU z hz⟩
  change ε (e.symm (e a)) = ε a
  rw [e.symm_apply_apply]
end Character

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} [NeZero n] (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (hc : (typeASteinbergProjection (r+1) F).ker ≤ Subgroup.center (TypeASteinbergGroup (r+1) F))
  (ψ : (typeASteinbergProjection (r+1) F).ker →* rootsOfUnity n F)
local notation "κ" => steinbergKPCocycle hc ψ n hn hA H 0
local notation "σ" => (κ).pointwiseMul (determinantTwist H c)
local notation "K" => GeneralLinearGroup.integralSubgroup (Fin (r+1)) (FML.ringOfIntegers F)

/-- The unit identity with arbitrary tame degree implies matching of the compact unit
functions on the full groups, before any integration against a central character. -/
theorem kpCompactUnitTransfer
    (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y)
    (hσ : ∀ a b : Fin (r+1) → Fˣ, σ (diagonalUnits a, diagonalUnits b) = torusPairing H c a b)
    (D : LocalSplitData (projection σ)) (hD : IsKPNormalizedIntegralSplitData σ D hn)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (hunit : KPUnitHeckeComparison (r+1) hn H ε.val) : KPTameUnitMatch hn κ H c D ε.val := by
  obtain ⟨η, hε, hu⟩ := exists_kpUnramifiedCoefficientExtension σ D ε.val
  let χ := kpScalarPowerCharacter σ hA hσ η
  have hχ (a : Fˣ) : η ⟨scalarPowerLift σ n a, scalarPowerLift_mem_center σ n hA a⟩ = χ a := rfl
  have hz : ∀ z : Fˣ, ∀ g : GeneralLinear (r+1) F, Commute (scalar z) g := by
    intro z g
    have hm : scalar z ∈ Subgroup.center (GeneralLinear (r+1) F) := by
      rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]
      exact ⟨z, rfl⟩
    exact (Subgroup.mem_center_iff.mp hm g).symm
  obtain ⟨f,hf⟩ := sphericalCosetFunction_exists K χ hz 1 1 (by
    intro p hp q hq a he
    simp only [inv_one, one_mul, mul_one] at he
    rw [he] at hp
    apply kpSphericalLinearCharacter_unramified hD hA η χ hu hχ
    rw [integralSubgroup_eq_entrywise]
    exact ((K).mul_mem_cancel_right hq).mp hp)
  have hzt : ∀ z : Subgroup.center (σ).Extension, ∀ g, Commute ((Subgroup.center _).subtype z) g :=
    fun z g => (Subgroup.mem_center_iff.mp z.property g).symm
  obtain ⟨u,hu'⟩ := sphericalCosetFunction_exists D.lift.range η hzt 1 1 (by
    intro p hp q hq a he
    simp only [inv_one, one_mul, mul_one] at he
    rw [he] at hp
    exact hu a ((D.lift.range.mul_mem_cancel_right hq).mp hp))
  have h := hunit hA c hc ψ hψ
    D hD η χ hε hχ f u hf hu'
  apply kpTameUnitMatch_of_integral hn κ H c D ε.val hD.1
  intro x hx hr
  exact (kpHeckeIntegralIdentity_unit_iff_integralUnitFunctions σ D ε.val (Nat.succ_pos r)
    hn hD hε hf hu' hx (projection_kpTwistedStarMap hn κ H c x)).mp (h x hr)

end Langlands.KazhdanPatterson
