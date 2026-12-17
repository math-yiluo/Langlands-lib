import Langlands.Global.HermitianOrderFactor
import Langlands.Global.HermitianScaledOrder
import Langlands.Global.SimilitudeFiniteLieIndex
import Langlands.Shimura.Unitary.FiniteAdelicCompactOpenLevels

/-! # A common weighted level over the finite adeles -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

open Langlands.Shimura Langlands.Shimura.AlgebraInvolution Module Set
open scoped TensorProduct Pointwise

namespace Langlands.Global.WeilSiegel
open RationalLattice

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => (Af ⊗[ℚ] B)
local notation "c₂" => algebraMap ℚ Af (2:ℚ)⁻¹
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsModuleTopology Af Bf := ⟨rfl⟩
private local instance : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf
private local instance : ContinuousSMul Af Bf := IsModuleTopology.toContinuousSMul Af Bf
private local instance : T2Space Af := Langlands.Shimura.t2Space_finiteAdeles ℚ
private local instance : T2Space Bf :=
  (coordinateEquiv Af (Module.finBasis ℚ B)).toHomeomorph.isEmbedding.t2Space

/-- A common additive level for the coefficients `a` and `1` over the finite adeles. -/
def adelicFrameOrder (Λ : Subring B) (M : ℕ) : AddSubgroup Bf :=
  frameScaledOrder (finiteAdelicOrder Λ) M

variable {σ : AlgebraInvolution ℚ B} {Λ : Subring B} {M : ℕ}
local notation "W" => σ.baseChange Af

theorem adelicFrameOrder_eq (Λ : Subring B) (hM : M ≠ 0) :
    (adelicFrameOrder Λ M : Set Bf) = finiteAdelicClosure (scaledLattice Λ M : Set B) := by
  rw [finiteAdelicClosure_scaledLattice Λ hM]
  ext x
  simp only [SetLike.mem_coe,adelicFrameOrder,mem_frameScaledOrder,Set.mem_smul_set,
    Nat.cast_smul_eq_nsmul]

theorem adelicFrameOrder_compact_open (hΛ : σ.IsStableOrder Λ) (hM : M ≠ 0) :
    IsCompact (adelicFrameOrder Λ M : Set Bf) ∧ IsOpen (adelicFrameOrder Λ M : Set Bf) := by
  obtain ⟨b,hb⟩ := exists_order_basis_span Λ hΛ.fg hΛ.span
  rw [adelicFrameOrder_eq Λ hM]
  refine ⟨?_,isOpen_finiteAdelicClosure_scaledLattice hb hM⟩
  rw [finiteAdelicClosure_scaledLattice Λ hM]
  have horder : IsCompact (finiteAdelicOrder Λ : Set Bf) := by
    rw [coe_finiteAdelicOrder, ← show (Λ.toAddSubgroup.toIntSubmodule : Set B) = (Λ : Set B)
      from rfl, ← hb, finiteAdelicClosure, closure_intSpan_diagonal, adelicIntegralSpan]
    exact (isCompact_univ_pi fun _ => isCompact_integralFiniteAdeles ℚ).image
      (IsModuleTopology.continuous_of_linearMap _)
  exact horder.image (continuous_const_smul _)

theorem integral_smul_mem_frameOrder (hΛ : σ.IsStableOrder Λ) {r : Af}
    (hr : r ∈ integralFiniteAdeles ℚ) {x : Bf} (hx : x ∈ finiteAdelicOrder Λ) :
    r • x ∈ finiteAdelicOrder Λ := by
  obtain ⟨b,hb⟩ := exists_order_basis_span Λ hΛ.fg hΛ.span
  refine (mem_finiteAdelicOrder hb _).mpr fun i => ?_
  rw [map_smul,Finsupp.smul_apply,smul_eq_mul]
  exact (integralFiniteAdeles ℚ).mul_mem hr ((mem_finiteAdelicOrder hb x).mp hx i)

theorem involution_mem_frameOrder (hΛ : σ.IsStableOrder Λ) {x : Bf}
    (hx : x ∈ finiteAdelicOrder Λ) : W x ∈ finiteAdelicOrder Λ := by
  change x ∈ finiteAdelicClosure (Λ : Set B) at hx
  change W x ∈ finiteAdelicClosure (Λ : Set B)
  have hW : Continuous W := IsModuleTopology.continuous_of_linearMap (W).linear
  apply map_mem_closure hW hx
  rintro _ ⟨y,hy,rfl⟩
  exact ⟨σ y,hΛ.stable y hy,rfl⟩

private theorem finite_inverse_mem {a : Bˣ} {u : Bfˣ} (hu : u.val = (1 : Af) ⊗ₜ[ℚ] a.val)
    {d : ℕ} (hd : d • (↑a⁻¹ : B) ∈ Λ) : d • (↑u⁻¹ : Bf) ∈ finiteAdelicOrder Λ := by
  let j : B →ₐ[ℚ] Bf := Algebra.TensorProduct.includeRight
  have he : u = Units.map j.toMonoidHom a := Units.ext hu
  rw [he]
  change d • j (↑a⁻¹ : B) ∈ finiteAdelicClosure (Λ : Set B)
  rw [← map_nsmul]
  exact subset_closure ⟨_,hd,rfl⟩

/-- The two unprojected half-product conditions, with a complementary
isometry and deep filtrations on the remaining summand. -/
def HasAdelicFrameComparison (σ : AlgebraInvolution ℚ B) (u : Bfˣ) (I : AddSubgroup Bf) : Prop :=
  ∃ (N e : Af) (w : Bfˣ) (J : ℕ → AddSubgroup Bf),
    IsFrameOrderLevel (σ.baseChange Af) u c₂ N I ∧
    IsFrameOrderLevel (σ.baseChange Af) 1 c₂ N I ∧
    IsComplementFrameTwist (σ.baseChange Af) u 1 w e I ∧
    IsFrameFiltrationAt (σ.baseChange Af) u c₂ e I J ∧
    IsFrameFiltrationAt (σ.baseChange Af) 1 c₂ e I J

/-- A single divisibility condition supplies a common level for comparison
of a rational symmetric unit with the identity. -/
theorem exists_adelicFrameComparison [IsSimpleRing B] (hσ : σ.IsSecondKind)
    (hΛ : σ.IsStableOrder Λ) (a : Bˣ) (ha : σ a.val = a.val) (u : Bfˣ)
    (hu : u.val = (1 : Af) ⊗ₜ[ℚ] a.val) :
    ∃ L : ℕ, 0 < L ∧ ∀ M : ℕ, M ≠ 0 → L ∣ M →
      HasAdelicFrameComparison σ u (adelicFrameOrder Λ M) := by
  obtain ⟨S,hS⟩ := exists_integralFrameFactor σ hσ a ha Λ hΛ.fg hΛ.span
  obtain ⟨w,hw⟩ := hS S (Finset.Subset.refl _)
  obtain ⟨d,hd,hd'⟩ := exists_nsmul_mem_order hΛ.span (↑a⁻¹ : B)
  let N := framePlaceModulus S
  let e := framePlaceProjector S
  have hn : 0 < N := framePlaceModulus_pos S
  refine ⟨2*N*d,by positivity,fun M hM hdM => ?_⟩
  let I := adelicFrameOrder Λ M
  have hc := (adelicFrameOrder_compact_open hΛ hM).1
  have hp {x : Bf} (hx : x ∈ finiteAdelicOrder Λ) : e • x ∈ finiteAdelicOrder Λ :=
    integral_smul_mem_frameOrder hΛ (framePlaceProjector_integral S) hx
  have hi {x : Bf} (hx : x ∈ I) : e • x ∈ I := smul_mem_frameScaledOrder hx hp
  have he := framePlaceProjector_idem S
  have ht := tendsto_framePlaceProjector_pow S (dvd_refl N)
  have hhalf : c₂ + c₂ = 1 := by rw [← _root_.map_add]; norm_num
  have hsym : W u.val = u.val := by rw [hu,baseChange_tmul,ha]
  have h₁ : IsFrameOrderLevel W u c₂ (N : Af) I := frameOrderLevel_of_dvd hsym hhalf
    (involution_mem_frameOrder hΛ) (finite_inverse_mem hu hd') hdM
  have h₂ : IsFrameOrderLevel W 1 c₂ (N : Af) I := frameOrderLevel_of_dvd (W).map_one hhalf
    (involution_mem_frameOrder hΛ) (by simp) hdM
  refine ⟨N,e,w,_,h₁,h₂,?_,h₁.filtration he hi hc ht,h₂.filtration he hi hc ht⟩
  apply complementFrameTwist_scaledOrder he hp hw.integral hw.integralInv
  rw [hu,Units.val_one,mul_one]
  exact hw.factor

end Langlands.Global.WeilSiegel
