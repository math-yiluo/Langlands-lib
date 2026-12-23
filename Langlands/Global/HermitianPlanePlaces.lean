import Langlands.Global.HermitianAdelicOrder
import Langlands.Global.HermitianPlaneLift
import Langlands.Global.RationalCompletionPrime

/-! # The summand at the rational primes dividing the level -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open Langlands.Shimura Langlands.Shimura.AlgebraInvolution Module Set NumberField
open scoped TensorProduct Classical

namespace Langlands.Global.WeilSiegel
local notation "V" => Langlands.Global.FinitePlace ℚ
local notation "Af" => FiniteAdeles ℚ
local notation "Zf" => integralFiniteAdeles ℚ
local notation "P" => Rat.HeightOneSpectrum.natGenerator

private theorem prime_injective : Function.Injective (fun v : V => P v) :=
  Subtype.val_injective.comp Rat.HeightOneSpectrum.primesEquiv.injective

/-- Places over the prime divisors of a nonzero scalar level, empty at zero. -/
def planeLevelPlaces (n : ℕ) : Finset V :=
  ((n.primeFactors.finite_toSet).preimage prime_injective.injOn).toFinset

theorem mem_planeLevelPlaces {n : ℕ} (hn : n ≠ 0) (v : V) : v ∈ planeLevelPlaces n ↔ P v ∣ n := by
  simp only [planeLevelPlaces,Set.Finite.mem_toFinset,mem_preimage,Finset.mem_coe,
    Nat.mem_primeFactors,Rat.HeightOneSpectrum.prime_natGenerator,true_and]
  exact ⟨And.left,fun hp => ⟨hp,hn⟩⟩

theorem subset_planeLevelPlaces {n : ℕ} (hn : n ≠ 0) {S : Finset V} (hd : framePlaceModulus S ∣ n) :
    S ⊆ planeLevelPlaces n := fun v hv =>
  (mem_planeLevelPlaces hn v).mpr ((Finset.dvd_prod_of_mem P hv).trans hd)

theorem planeLevelPlaces_dvd {n : ℕ} (hn : n ≠ 0) (h : 4 ∣ n) :
    2 * framePlaceModulus (planeLevelPlaces n) ∣ n := by
  obtain ⟨k,rfl⟩ := h
  have hk : 2*k ≠ 0 := by omega
  let S := planeLevelPlaces (4*k)
  have hs : S.image P ⊆ (2*k).primeFactors := by
    intro p hp
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hp
    have hv' := (mem_planeLevelPlaces hn v).mp hv
    have hpr := Rat.HeightOneSpectrum.prime_natGenerator v
    refine Nat.mem_primeFactors.mpr ⟨hpr,?_,hk⟩
    rw [show 4*k = 2*(2*k) by ring] at hv'
    exact (hpr.dvd_mul.mp hv').elim (fun h₂ => dvd_mul_of_dvd_left h₂ k) id
  have hd : framePlaceModulus S ∣ 2*k := by
    have he : (∏ i ∈ S.image P, i) = framePlaceModulus S := Finset.prod_image prime_injective.injOn
    rw [← he]
    exact (Finset.prod_dvd_prod_of_subset _ _ _ hs).trans (Nat.prod_primeFactors_dvd _)
  exact (mul_dvd_mul_left 2 hd).trans (by rw [← mul_assoc]; exact dvd_refl _)

theorem planeLevelPlaces_complement {n : ℕ} (hn : n ≠ 0) :
    1 - framePlaceProjector (planeLevelPlaces n) ∈ frameScaledOrder Zf n := by
  let S := planeLevelPlaces n
  have h (v : V) : ∃ a : v.adicCompletionIntegers ℚ, n • a = 1 - (if v ∈ S then 1 else 0) := by
    by_cases hv : v ∈ S
    · exact ⟨0,by simp [hv]⟩
    have hp : ¬ P v ∣ n := (mem_planeLevelPlaces hn v).not.mp hv
    have hu : IsUnit (n : v.adicCompletionIntegers ℚ) := by
      apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
      intro hz
      have he := congrArg (CompletionResidue.adicResidueZModEquiv v) hz
      rw [map_natCast,map_natCast,map_zero] at he
      exact hp ((ZMod.natCast_eq_zero_iff _ _).mp he)
    obtain ⟨a,ha⟩ := hu.exists_right_inv
    exact ⟨a,by rw [nsmul_eq_mul,ha,ite_eq_right hv,sub_zero]⟩
  choose a ha using h
  let E := integralFiniteAdelesProductEquiv ℚ
  refine mem_frameScaledOrder.mpr ⟨E a,(E a).property,?_⟩
  have he : n • E a = 1 - E (fun v => if v ∈ S then 1 else 0) := by
    rw [← map_nsmul,← E.map_one,← map_sub]
    exact congrArg E (funext ha)
  exact congrArg (fun x : Zf => (x : Af)) he

open RationalLattice
variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
local notation "Bf" => (Af ⊗[ℚ] B)
local notation "c₂" => algebraMap ℚ Af (2:ℚ)⁻¹
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsModuleTopology Af Bf := ⟨rfl⟩
private local instance : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf
private local instance : ContinuousSMul Af Bf := IsModuleTopology.toContinuousSMul Af Bf
private local instance : T2Space Af := Langlands.Shimura.t2Space_finiteAdeles ℚ
private local instance : T2Space Bf :=
  (coordinateEquiv Af (Module.finBasis ℚ B)).toHomeomorph.isEmbedding.t2Space

variable {σ : AlgebraInvolution ℚ B} {Λ : Subring B} {n : ℕ}
local notation "e" => framePlaceProjector (planeLevelPlaces n)
local notation "O" => finiteAdelicOrder Λ

theorem complement_smul_planeLevel (hΛ : σ.IsStableOrder Λ) (hn : n ≠ 0) {x : Bf} (hx : x ∈ O) :
    (1-e) • x ∈ adelicFrameOrder Λ n := by
  obtain ⟨a,ha,he⟩ := mem_frameScaledOrder.mp (planeLevelPlaces_complement hn)
  exact mem_frameScaledOrder.mpr ⟨a • x,integral_smul_mem_frameOrder hΛ ha hx,
    by rw [← smul_assoc,he]⟩

theorem planeLevel_pivot (hΛ : σ.IsStableOrder Λ) (hn : n ≠ 0) (hd : 4 ∣ n) :
    HasPlanePivot e (adelicFrameOrder Λ n) := by
  let S := planeLevelPlaces n
  let N := framePlaceModulus S
  have hi {x : Bf} (hx : x ∈ adelicFrameOrder Λ n) : e • x ∈ adelicFrameOrder Λ n :=
    smul_mem_frameScaledOrder hx (integral_smul_mem_frameOrder hΛ (framePlaceProjector_integral S))
  have hhalf : c₂ + c₂ = 1 := by rw [← _root_.map_add]; norm_num
  have h₁ : IsFrameOrderLevel (σ.baseChange Af) 1 c₂ (N : Af) (adelicFrameOrder Λ n) :=
    frameOrderLevel_of_dvd (σ.baseChange Af).map_one hhalf (involution_mem_frameOrder hΛ)
      (d := 1) (by simp) (by rw [mul_one]; exact planeLevelPlaces_dvd hn hd)
  exact (h₁.filtration (framePlaceProjector_idem S) hi (adelicFrameOrder_compact_open hΛ hn).1
    (tendsto_framePlaceProjector_pow S (dvd_refl N))).planePivot

end Langlands.Global.WeilSiegel
