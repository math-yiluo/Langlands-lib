import Langlands.Geometry.FormalGroup.DieudonneCovectorGraph
import Langlands.Algebra.WittSemilinearRange
import Mathlib.RingTheory.Length

/-! # Length of the Verschiebung layers of primitive covectors -/

noncomputable section

namespace Langlands.FiniteDieudonneModule

open WittCovector DieudonneCovectors WittSemilinear GroupScheme.Cartier.FiniteDual Function
open Module (finrank)

universe u

private theorem length_semilinear {R S X Y : Type*} [Ring R] [Ring S]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module S Y]
    {σ : R →+* S} [RingHomSurjective σ] (f : X →ₛₗ[σ] Y) (hf : Bijective f) :
    Module.length R X = Module.length S Y := by
  rw [Module.length,Module.length,WithBot.unbot_inj,
    Order.krullDim_eq_of_orderIso (Submodule.orderIsoMapComapOfBijective f hf)]

private theorem length_ker_add {R X Y : Type*} [Ring R]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    {σ : R →+* R} [RingHomSurjective σ] (f : X →ₛₗ[σ] Y) (hf : Surjective f) :
    Module.length R X = Module.length R (LinearMap.ker f) + Module.length R Y := by
  let K := LinearMap.ker f
  have he : Bijective (K.liftQ f le_rfl) := by
    constructor
    · rw [← LinearMap.ker_eq_bot]; exact K.ker_liftQ_eq_bot _ _ le_rfl
    · intro y
      obtain ⟨x,rfl⟩ := hf y
      exact ⟨K.mkQ x,rfl⟩
  rw [← length_semilinear _ he]
  exact Module.length_eq_add_of_exact K.subtype K.mkQ K.subtype_injective K.mkQ_surjective
    (LinearMap.exact_subtype_mkQ K)

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]
  (A : Type u) [CommRing A]

local notation "W" => WittVector p k
local notation "σ" => WittVector.frobeniusEquiv p k
local notation "V" => DieudonneCovectors.verschiebung p k A
local notation "M" => primitives p k A

local instance invSurjective : RingHomSurjective (σ).symm.toRingHom :=
  ⟨(WittVector.frobeniusEquiv p k).symm.surjective⟩

local instance residueSurjective : RingHomSurjective (WittVector.constantCoeff : W →+* k) :=
  ⟨fun a => ⟨WittVector.mk p (fun _ => a),rfl⟩⟩

section Layers
variable [Bialgebra k A] [CharP A p]

/-- The submodule of primitive covectors admitting `n` lifts through the shift. -/
def shifted (n : ℕ) : Submodule W M := OrderDual.ofDual (images V n)

local notation "S" => shifted p k A

/-- The surjection to the next Verschiebung image. -/
def shiftStep (n : ℕ) : S n →ₛₗ[(σ).symm.toRingHom] S (n+1) :=
  ((V).comp (S n).subtype).codRestrict _ (fun x => by
    obtain ⟨y,hy⟩ := (mem_images V n x.val).mp x.property
    exact (mem_images V _ _).mpr ⟨y,by rw [iterate_succ_apply',hy]; rfl⟩)

theorem shiftStep_surjective (n : ℕ) : Surjective (shiftStep p k A n) := by
  intro x
  obtain ⟨y,hy⟩ := (mem_images V (n+1) x.val).mp x.property
  rw [iterate_succ_apply'] at hy
  exact ⟨⟨_,(mem_images V n _).mpr ⟨y,rfl⟩⟩,Subtype.ext hy⟩

attribute [local instance] Full.residueModule


variable (n : ℕ)

private theorem single_of_step (x : LinearMap.ker (shiftStep p k A n)) :
    Full.single p k A (x.val.val.val.coeff 0) = x.val.val.val := by
  have h : V x.val.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp x.property)
  apply Full.ext
  rintro (_|i)
  · simp
  · rw [Full.single_coeff,ite_eq_right (Nat.succ_ne_zero i)]
    exact (congrArg (fun z : M => z.val.coeff i) h).symm

/-- The initial coordinate identifies a shift kernel with its last-coordinate space. -/
def shiftKernelEntry : LinearMap.ker (shiftStep p k A n) →ₛₗ[(WittVector.constantCoeff : W →+* k)]
    lastCoordinates p k A n where
  toFun x := ⟨x.val.val.val.coeff 0,by
    obtain ⟨y,hy⟩ := (mem_images V n _).mp x.val.property
    exact ⟨y,by rw [hy,single_of_step]⟩⟩
  map_add' x y := by
    apply Subtype.ext
    apply Full.single_injective p k A
    change Full.single p k A _ = Full.single p k A (x.val.val.val.coeff 0 + y.val.val.val.coeff 0)
    rw [map_add,single_of_step,single_of_step,single_of_step]
    rfl
  map_smul' a x := by
    apply Subtype.ext
    apply Full.single_injective p k A
    change Full.single p k A _ = Full.single p k A (a • x.val.val.val.coeff 0)
    rw [map_smul,single_of_step,single_of_step]
    rfl

theorem shiftKernelEntry_bijective : Bijective (shiftKernelEntry p k A n) := by
  constructor
  · intro x y he
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    rw [← single_of_step p k A n x,← single_of_step p k A n y]
    exact congrArg (Full.single p k A) (congrArg Subtype.val he)
  · rintro ⟨a,y,hy⟩
    let x : S n := ⟨V^[n] y,(mem_images V n _).mpr ⟨y,rfl⟩⟩
    have hx : x ∈ LinearMap.ker (shiftStep p k A n) := by
      apply LinearMap.mem_ker.mpr
      apply Subtype.ext
      apply Subtype.ext
      apply Full.ext
      intro i
      change (V^[n] y).val.coeff (i+1) = 0
      rw [hy,Full.single_coeff,ite_eq_right (Nat.succ_ne_zero i)]
    refine ⟨⟨x,hx⟩,Subtype.ext ?_⟩
    change (V^[n] y).val.coeff 0 = a
    rw [hy,Full.single_coeff,ite_eq_left rfl]

theorem length_shifted [Module.Finite k A] :
    Module.length W M = (∑ i ∈ Finset.range n, finrank k (lastCoordinates p k A i) : ℕ) +
      Module.length W (S n) := by
  induction n with
  | zero =>
    rw [Finset.range_zero,Finset.sum_empty,Nat.cast_zero,zero_add]
    exact (Module.length_top (R := W) («M» := ↥M)).symm
  | succ n ih =>
    rw [ih,length_ker_add _ (shiftStep_surjective p k A n),
      length_semilinear _ (shiftKernelEntry_bijective p k A n),Module.length_eq_finrank,
      Finset.sum_range_succ,Nat.cast_add,add_assoc]

end Layers

variable [HopfAlgebra k A] [CharP A p] [Coalgebra.IsCocomm k A] [Module.Finite k A]

/-- The order formula when the dual augmentation ideal consists of nilpotents. -/
theorem order_of_dual_nil (hnil : ∀ ξ : Dual k A, ξ 1 = 0 → IsNilpotent ξ) :
    finrank k A = p ^ (Module.length W M).toNat := by
  obtain ⟨n,hn⟩ := dual_exists_pow_zero p k A hnil
  obtain ⟨hl,hz⟩ := lastCoordinates_bound p k n hn
  have hs : shifted p k A n = ⊥ := by
    apply bot_unique
    intro x hx
    obtain ⟨y,rfl⟩ := (mem_images V n _).mp hx
    exact hz y
  have hlen := length_shifted p k A n
  rw [hs,Module.length_bot,add_zero] at hlen
  rw [hlen,ENat.toNat_natCast]
  refine le_antisymm ?_ hl
  let g : M →ₗ[W] Full p A := (M).subtype
  obtain ⟨hfin,hb⟩ := graphAlgebra_bound p k g (fun _ => rfl) (fun _ => rfl) n
  let S := graphAlgebra p k g n
  let f := (AlgHom.fst k A A).comp S.val
  have hf : Surjective f := by
    have he : ⊤ ≤ f.range := by
      rw [← covectorAlgebra_eq_top p k A hnil]
      apply Algebra.adjoin_le
      rintro _ ⟨x,rfl⟩
      exact ⟨⟨_,graphEntry_mem p k g n x (hz x)⟩,rfl⟩
    exact fun a => he (show a ∈ (⊤ : Subalgebra k A) from trivial)
  exact (LinearMap.finrank_le_finrank_of_surjective (show Surjective f.toLinearMap from hf)).trans hb

end Langlands.FiniteDieudonneModule
