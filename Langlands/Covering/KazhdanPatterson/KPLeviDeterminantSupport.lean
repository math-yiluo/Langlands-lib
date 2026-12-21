import Langlands.Covering.KazhdanPatterson.KPLeviCompactCorrection
import Langlands.Covering.KazhdanPatterson.BlockScalarCommutator
import Langlands.Covering.KazhdanPatterson.CoveredLeviPowerIndex

/-! # Support detected by integral block scalars in a tame Levi -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5000

namespace Langlands.KazhdanPatterson
open GeneralLinear GeneralLinear.Iwasawa ValuativeRel
open NormalizedTwoCocycle.Extension (projection)
open Langlands.ClassFieldTheory.Local (localUniformizer)
open Langlands.Covering.BrylinskiDeligne.LocalTorusCover
  (orderHom orderHom_localUniformizer hilbertPairing_unit_iff)
attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ} {B : BlockShape r}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}

/-- All the block scalar commutator characters vanish on integral units. -/
def KPBlockUnitSupport (B : BlockShape r) (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (g : B.Levi F) : Prop :=
  ∀ i, ∀ u ∈ FML.unitGroup F, H u (blockScalarCommutatorUnit B c i g) = 1

namespace KPBlockUnitSupport

variable {g : B.Levi F}

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem det (h : KPBlockUnitSupport B H c g) (h1 : KPMezoAssumptionOne n r c) (hr : 1 < r)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (i : Fin B.length) (u : Fˣ) (hu : u ∈ FML.unitGroup F) :
    H u (determinant (g i)) = 1 := by
  let a := H u (∏ j, determinant (g j))
  have hd (j : Fin B.length) : H u (determinant (g j)) = (a ^ (2*c+1)) ^ B.size j := by
    have hj := h j u hu
    rw [blockScalarCommutatorUnit_apply,map_div,map_zpow,div_eq_one] at hj
    rw [← hj,mul_comm,zpow_mul,zpow_natCast]
  have hp : a = (a ^ (2*c+1)) ^ r := by
    calc
      a = ∏ j, H u (determinant (g j)) := map_prod _ _ _
      _ = (a ^ (2*c+1)) ^ r := by
        rw [Finset.prod_congr rfl fun j _ => hd j, Finset.prod_pow_eq_pow_sum, B.sum_eq]
  let e := (r : ℤ) * (1+2*c) - 1
  have he : a ^ e = 1 := by
    rw [show e = (2*c+1) * r - 1 by unfold e; ring,zpow_sub_one,zpow_mul,zpow_natCast,← hp]
    exact mul_inv_cancel _
  have hb := Int.gcd_eq_gcd_ab (n : ℤ) e
  rw [show Int.gcd (n : ℤ) e = 1 from (h1 r hr le_rfl).2,Nat.cast_one] at hb
  have ha : a = 1 := by
    have hz := congrArg (fun d : ℤ => a ^ d) hb
    rw [zpow_one,zpow_add,zpow_mul,zpow_mul,zpow_natCast,hA,he,one_zpow,one_zpow,mul_one] at hz
    exact hz
  rw [hd,ha,one_zpow,one_pow]

variable [NeZero n] (hζ : (primitiveRoots n F).Nonempty)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)

include hH in
theorem det_power_unit (h : KPBlockUnitSupport B H c g) (h1 : KPMezoAssumptionOne n r c)
    (hr : 1 < r) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (hres : (n : 𝓀[F]) ≠ 0) (i : Fin B.length) :
    ∃ b : Fˣ, determinant (g i) * (b ^ n)⁻¹ ∈ FML.unitGroup F := by
  let a := determinant (g i)
  have hs : ∀ u ∈ (orderHom F).ker, KTheory.hilbertNormResiduePairing hζ a u = 1 := by
    rw [← unitGroup_eq_ker_orderHom_of_localField]
    intro u hu
    have he : H a u = 1 := by rw [hilbert_swap hζ hH,h.det h1 hr hA i u hu,inv_one]
    rcases hH with rfl | rfl
    · exact he
    · simpa only [MonoidHom.inv_apply,inv_eq_one] using he
  obtain ⟨k,hk⟩ := (hilbertPairing_unit_iff hζ hres a).mp hs
  refine ⟨localUniformizer F ^ k,?_⟩
  rw [unitGroup_eq_ker_orderHom_of_localField,MonoidHom.mem_ker,map_mul,map_inv,map_pow,
    map_zpow,orderHom_localUniformizer]
  apply Multiplicative.toAdd.injective
  change (orderHom F a * ((Multiplicative.ofAdd (1 : ℤ) ^ k) ^ n)⁻¹).toAdd = (1 : Multiplicative ℤ).toAdd
  rw [toAdd_mul,toAdd_inv,toAdd_pow,
    toAdd_zpow,toAdd_ofAdd,hk,toAdd_one,
    smul_eq_mul,mul_one,nsmul_eq_mul,add_neg_cancel]

variable {σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {hn : (n : F) ≠ 0}

include hH in
/-- Right translation by a split integral block scalar puts the lift into
the subgroup of blockwise determinant powers. -/
theorem correct (h1 : KPMezoAssumptionOne n r c) (hr : 1 < r)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (hres : (n : 𝓀[F]) ≠ 0)
    (hD : IsKPNormalizedIntegralSplitData σ D hn) (x : leviPreimage B σ)
    (h : KPBlockUnitSupport B H c (coveredLeviBlockProjection B σ x)) :
    ∃ u : leviPreimage B σ, u.val ∈ D.lift.range ∧ x * u⁻¹ ∈ coveredLeviPowerSubgroup B n σ := by
  let p := coveredLeviBlockProjection B σ
  choose b hb using h.det_power_unit hζ hH h1 hr hA hres
  let a := fun i => determinant (p x i) * (b i ^ n)⁻¹
  let t := fun i => a i ^ n.gcdB (B.size i)
  obtain ⟨u,hu⟩ := exists_kpLevelScalar B hD t (fun i => Subgroup.zpow_mem _ (hb i) _)
  have hproj : p u.val = B.blockScalarLevi F t := by
    apply B.leviEmbedding_injective F
    rw [leviEmbedding_scalar_diagonal,← hu]
    exact leviEmbedding_coveredLeviBlockProjection B σ u.val
  refine ⟨u.val,u.property.1,?_⟩
  change p (x * u.val⁻¹) ∈ (blockPowerQuotientMap B n).ker
  rw [map_mul,map_inv,hproj,mem_blockPowerQuotientMap_ker_iff]
  intro i
  rw [mem_determinantPowerSubgroup]
  refine ⟨b i * a i ^ n.gcdA (B.size i),?_⟩
  change _ = determinant (p x i * (scalar (t i))⁻¹)
  rw [mul_pow,IsKPLeviPowerMap.correction (IsKPLeviPowerMap.coprime h1 i),map_mul,map_inv,
    determinant_scalar_eq_pow,← mul_assoc]
  have hcancel : b i ^ n * a i = determinant (p x i) := by
    rw [show a i = determinant (p x i) * (b i ^ n)⁻¹ from rfl,← mul_assoc,mul_inv_cancel_comm]
  rw [hcancel]

end KPBlockUnitSupport
end Langlands.KazhdanPatterson
