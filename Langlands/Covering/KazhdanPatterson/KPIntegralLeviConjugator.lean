import Langlands.BaseChange.KappaOrbitalDescent
import Langlands.BaseChange.RegularSemisimpleLevi
import Langlands.BaseChange.TwistedVanDijk.Groups
import Langlands.Covering.KazhdanPatterson.KPTameCanonicalExtension
import Langlands.Covering.KazhdanPatterson.OrderedLeviAssembly
import Langlands.Covering.KazhdanPatterson.DeterminantPadding

/-! # A change of basis with determinant in the unit group for Levi descent -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape determinant)
open BaseChange BaseChange.TwistedVanDijk JacquetLanglands ValuativeRel
open ProductLeviChamber (twoBlock)

/-- The integral part of a nonelliptic regular centralizer can be conjugated
into integral Levi blocks by a matrix whose determinant is a unit. -/
def KPIntegralLeviConjugator (F : Type*) [Field F] [ValuativeRel F] (r : ℕ) : Prop :=
  0 < r → ∀ γ : GeneralLinear r F, IsRegularSemisimple γ → ¬ IsRegularElliptic γ →
    ∃ (B : BlockShape r) (t : GeneralLinear r F),
      (∀ i, B.size i < r) ∧ valuation F (determinant t : F) = 1 ∧
      ∀ y ∈ integralGL F r, Commute γ y → ∃ d : B.Levi F,
        t * y * t⁻¹ = B.leviEmbedding F d ∧ ∀ i, d i ∈ integralGL F (B.size i)

variable {F : Type*} [Field F] [ValuativeRel F] {r : ℕ}
local notation "G" => GeneralLinear r F

private theorem adjust_basis (B : BlockShape r) (x : G) :
    ∃ t : G, valuation F (determinant t : F) = 1 ∧
      ∀ y ∈ integralGL F r, x * y * x⁻¹ ∈ B.leviSubgroup F → ∃ d : B.Levi F,
        t * y * t⁻¹ = B.leviEmbedding F d ∧ ∀ i, d i ∈ integralGL F (B.size i) := by
  obtain ⟨p, hp, k, hk, hx⟩ := exists_parabolic_mul_integralGL B x
  let P : B.parabolic F := ⟨p, hp⟩
  let m := B.leviProjection F P
  let l := B.leviEmbedding F m
  refine ⟨l⁻¹ * x, ?_, ?_⟩
  · have hl : determinant l = determinant p := by
      change determinant (B.leviEmbedding F m) = determinant P.val
      rw [determinant_leviEmbedding_eq_prod, GeneralLinear.determinant_blockParabolic B P]
      rfl
    rw [map_mul, map_inv, hl, hx, map_mul, inv_mul_cancel_left]
    exact (mem_unitGroup_iff_valuation _).1 ((mem_unitGroup_iff_mem_ringOfIntegers _).2
      (determinant_mem_unitSubgroup _ hk))
  intro y hy hxy
  obtain ⟨a, ha⟩ := hxy
  let q := P⁻¹ * B.leviInParabolic F a * P
  have hq : q.val ∈ integralGL F r := by
    change p⁻¹ * B.leviEmbedding F a * p ∈ _
    simp only [ha, hx, mul_inv_rev, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
    exact mul_mem hk (mul_mem hy (inv_mem hk))
  refine ⟨B.leviProjection F q, ?_, leviProjection_mem_integralGL B q hq⟩
  dsimp only [q]
  simp only [map_mul, map_inv, BlockShape.leviProjection_section, ha]
  change l⁻¹ * x * y * (l⁻¹ * x)⁻¹ = l⁻¹ * (x * y * x⁻¹) * l
  simp only [mul_inv_rev, inv_inv, mul_assoc]

theorem kpIntegralLeviConjugator : KPIntegralLeviConjugator F r := by
  intro hr γ hγ hne
  obtain ⟨k, hk, hkr, a, m, ha, _⟩ :=
    exists_twoBlock_of_regularSemisimple_of_not_regularElliptic hr γ hγ hne
  let B := twoBlock r k hk hkr
  obtain ⟨t, ht, h⟩ := adjust_basis B a⁻¹
  refine ⟨B, t, ?_, ht, ?_⟩
  · intro i
    change Fin 2 at i
    fin_cases i
    · exact hkr
    · change r - k < r
      omega
  intro y hy hcomm
  apply h y hy
  have hm : IsRegularSemisimple (B.leviEmbedding F m) := by
    rw [← ha]
    exact (isRegularSemisimple_conj_iff _ _).mpr hγ
  apply glCentralizer_le_leviSubgroup_of_isRegularSemisimple B m hm
  rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff, ← ha]
  have he := (hcomm.map (MulAut.conj a⁻¹)).eq
  simpa only [MulAut.conj_apply, inv_inv] using he.symm

end Langlands.KazhdanPatterson
