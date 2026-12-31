import Langlands.Endoscopy.TwistedAubert.WhittakerTest
import Langlands.Endoscopy.GenericIntertwining.BlockJacquetProof.CellSection
import Langlands.Endoscopy.PinnedTwist

/-! # Whittaker normalization from evaluation at the block reversal -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining.BlockModels
open GeneralLinear NormalizedIntertwining NormalizedIntertwining.Unnormalized
open HarmonicAnalysis Whittaker RankinSelberg.TwoBlockDeformation
universe u v z

attribute [local instance] fieldTopology fieldValuativeRel fieldLocal fieldTopologicalRing fieldT2
  glLocallyCompact glNonarchimedean

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {n : ℕ} (B : BlockShape n)
  (π : Blocks.{u,v} F.canonicalTopologicalData B)
  (ω : Module.Dual ℂ (BlockTensor F.canonicalTopologicalData B π))

local notation "V₀" => Parabolic.sections (standard F B) (leviAction F B π 0)
local notation "I₀" => Parabolic.ind (standard F B) (leviAction F B π 0)

/-- Apply the inducing functional to the value at the inverse signed
block reversal, at parameter zero. -/
def longCoefficient : V₀ →ₗ[ℂ] ℂ where
  toFun y := ω ((standard F B).eval (leviAction F B π 0) y (long F B)⁻¹)
  map_add' _ _ := map_add ω _ _
  map_smul' _ _ := map_smul ω _ _

variable (ψ : UnitaryAdditiveCharacter F.Carrier)

/-- A section whose coefficient is supported on the product of the
upper unipotent in the reversed Levi and a compact open radical subgroup. -/
theorem longCoefficient_testVector
    (hω : ω ∈ functionals (leviUpperUnipotent B) (leviWhittakerCharacter B ψ.complex)
      (leviTensor F.canonicalTopologicalData B π 0).representation)
    (hω₁ : ∃ v, ω v = 1) :
    ∃ y : V₀, longCoefficient F B π ω y = 1 ∧
      ∀ u : upperUnipotent n F.Carrier,
        longCoefficient F B π ω (I₀ u y) = 0 ∨
        longCoefficient F B π ω (I₀ u y) = entrywiseCharacter ψ.complex n u := by
  classical
  obtain ⟨v,hv⟩ := hω₁
  obtain ⟨y, hy⟩ := exists_cellSection F B ψ π v
  refine ⟨y, ?_, fun u => ?_⟩
  · change ω ((standard F B).eval (leviAction F B π 0) y (long F B)⁻¹) = 1
    have h := hy 1
    rw [Set.indicator_of_mem (cellSubgroup F B ψ).one_mem, OneMemClass.coe_one, mul_one] at h
    rw [h, hv]
  let a := reverseLeviUnipotent F B u
  have ha : (a : GeneralLinear n F.Carrier) ∈ B.reverse.leviSubgroup F.Carrier :=
    (reverseLeviPart F B u).2
  let r : B.reverse.unipotentSubgroup F.Carrier :=
    ⟨_, reverseRadicalPart_mem F B u⟩
  have hg : (long F B)⁻¹ * u.val =
      (longLevi F B a ha).val * ((long F B)⁻¹ * r.val) := by
    change _ = (long F B)⁻¹ * a.val * long F B * ((long F B)⁻¹ * (a.val⁻¹ * u.val))
    group
  have he : longCoefficient F B π ω (I₀ u y) =
      (entrywiseCharacter ψ.complex n a : ℂ) *
        ω ((cellSubgroup F B ψ : Set (B.reverse.unipotentSubgroup F.Carrier)).indicator
          (fun _ => v) r) := by
    change ω ((standard F B).eval (leviAction F B π 0) y ((long F B)⁻¹ * u.val)) = _
    rw [hg, eval_levi_mul F B π 0 y _ (longLevi_mem F B a ha),
      functional_leviAction F B π ψ.complex ω hω _ (longLevi_mem F B a ha),
      leviWhittakerCharacter_longLevi, hy]
  by_cases hr : r ∈ cellSubgroup F B ψ
  · right
    have hur : a * Subgroup.inclusion
        (B.reverse.unipotentSubgroup_le_upperUnipotent (F := F.Carrier)) r = u := by
      apply Subtype.ext
      change a.val * (a.val⁻¹ * u.val) = u.val
      group
    have hχ := congrArg (entrywiseCharacter ψ.complex n) hur
    rw [map_mul, entrywiseCharacter_of_mem_cellSubgroup F B ψ hr, mul_one] at hχ
    rw [he, Set.indicator_of_mem hr, hv, mul_one, hχ]
  · left
    rw [he, Set.indicator_of_notMem hr, map_zero, mul_zero]

set_option maxHeartbeats 600000 in
/-- A pinned intertwiner preserving a single long coefficient preserves
all Whittaker functionals when the Whittaker space is a line. -/
theorem fixes_of_longCoefficient {K : Type z} [Field K] [Algebra K F.Carrier]
    (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1)
    (hψ : ∀ x, ψ (c x) = ψ x)
    (hω : ω ∈ functionals (leviUpperUnipotent B) (leviWhittakerCharacter B ψ.complex)
      (leviTensor F.canonicalTopologicalData B π 0).representation)
    (hne : ω ≠ 0)
    (line : Nonempty (functionals (upperUnipotent n F.Carrier)
      (entrywiseCharacter ψ.complex n) I₀ ≃ₗ[ℂ] ℂ))
    (S : V₀ →ₗ[ℂ] V₀) (hS : ∀ g x, S (I₀ g x) = I₀ (glTwist c n hc g) (S x))
    (he : ∀ x, longCoefficient F B π ω (S x) = longCoefficient F B π ω x)
    (L : functionals (upperUnipotent n F.Carrier) (entrywiseCharacter ψ.complex n) I₀)
    (x : V₀) : L.val (S x) = L.val x := by
  have hω₁ : ∃ v, ω v = 1 := by
    have hex : ∃ v, ω v ≠ 0 := by
      by_contra! h
      exact hne (LinearMap.ext h)
    obtain ⟨v,hv⟩ := hex
    exact ⟨(ω v)⁻¹ • v, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv]⟩
  obtain ⟨v,hv,hf⟩ := longCoefficient_testVector F B π ω ψ hω hω₁
  have hχ := entrywiseCharacter_upperTwist (n := n) c hc ψ.complex
    (fun y => congrArg Subtype.val (hψ y))
  have ht : HasWhittakerTest I₀ (upperUnipotent n F.Carrier)
      (entrywiseCharacter ψ.complex n) S := by
    refine HasWhittakerTest.of_invariant (upperTwist c hc n)
      (fun u => Subtype.ext (glTwist_glTwist c n hc u.val)) hχ
      (longCoefficient F B π ω) ?_ v hv hf (map_one _)
    intro u y
    have hy := he (I₀ (glTwist c n hc u.val) y)
    rw [hS, glTwist_glTwist c n hc u.val] at hy
    exact hy
  refine ht.fixes (Induction.smoothInduced_smooth _ _)
    (isOpen_ker_entrywiseCharacter F ψ n) (unipotentExhaustion F n)
    (isCompact_unipotentExhaustion F n) (monotone_unipotentExhaustion F n)
    (exists_mem_unipotentExhaustion F n) line ?_ L x
  intro a u y
  change a.val (S (I₀ u y)) = (entrywiseCharacter ψ.complex n u : ℂ) * a.val (S y)
  rw [hS]
  have h := a.property (upperTwist c hc n u) (S y)
  rw [hχ] at h
  exact h

end Langlands.Endoscopy.GenericIntertwining.BlockModels
