import Langlands.Covering.KazhdanPatterson.KPTraceLiftedTranspose
import Langlands.Covering.KazhdanPatterson.KPTraceSpinPolar
import Langlands.Covering.KazhdanPatterson.KPTraceRealRadialPair

/-! # Cartan decomposition and transpose symmetry for spin radial functions -/

noncomputable section
set_option maxHeartbeats 600000
namespace Langlands.KazhdanPatterson.RealSpinCover
open Matrix KPArchRadial Langlands.Global.RankinSelbergGlobal.RealIwasawa
open scoped Matrix.Norms.Operator

variable {m : ℕ} {G : Type*} [Group G] [TopologicalSpace G] (C : RealSpinCover m G)
local notation "A" => (Fin m → ℝ)
local notation "K" => (C.orthogonal)
local notation "τ" => (C.transposeLift C.covering)

/-- Canonical lifts of the positive diagonal subgroup. -/
def diagonalSet : Set G := Set.range (fun t : A => C.lift (t,1))

theorem positive_mul_comm (g h : G) : g*h ∈ C.positive ↔ h*g ∈ C.positive := by
  rw [mem_positive, mem_positive, map_mul, map_mul, Units.val_mul, Units.val_mul, det_mul,
    det_mul, mul_comm]

theorem diag_mem_positive : C.diagonalSet ⊆ C.positive := by
  rintro _ ⟨t,rfl⟩
  exact C.lift_mem_positive _

theorem cartan (g : G) : ∃ k ∈ K, ∃ a ∈ C.diagonalSet, ∃ l ∈ K,
    g = k * a * l ∧ (g ∈ C.positive → k*l ∈ C.positive) := by
  obtain ⟨x,hx,hs⟩ := exists_pos_singularSquares (complexifyRealGL (C.proj g)).isUnit
  let u := fun i => Real.sqrt (x i)
  have hu : ∀ i, 0 < u i := fun i => Real.sqrt_pos.mpr (hx i)
  have he : u ^ 2 = x := funext fun i => Real.sq_sqrt (hx i).le
  obtain ⟨L,R,h⟩ := exists_realSingularFrames (H := (C.proj g).val) hu (he.symm ▸ hs)
  let r : Langlands.GeneralLinear m ℝ := ⟨R,Rᵀ,mul_eq_one_comm.mp h.right,h.right⟩
  obtain ⟨b,hb⟩ := C.surjective r
  have hbo : b ∈ K := by rw [C.mem_orthogonal, hb]; exact h.right
  let t := fun i => Real.log (u i)
  let a := C.lift (t,1)
  have ha : (C.proj a).val = diagonal u := by
    simp only [a, C.proj_lift, Subgroup.coe_one, mul_one, torus_val, t, Real.exp_log (hu _)]
  let k := g * b * a⁻¹
  have hk : (C.proj k).val = L := by
    apply (C.proj a).isUnit.mul_right_cancel
    rw [← Units.val_mul, ← map_mul, show k*a = g*b from inv_mul_cancel_right _ _,
      map_mul, Units.val_mul, ha, hb]
    exact h.mul
  refine ⟨k, by rw [C.mem_orthogonal, hk]; exact h.left, a, ⟨t,rfl⟩, b⁻¹, (K).inv_mem hbo, ?_, ?_⟩
  · rw [show k*a = g*b from inv_mul_cancel_right _ _, mul_inv_cancel_right]
  · intro hg
    rw [C.positive_mul_comm]
    change b⁻¹ * (g * b * a⁻¹) ∈ C.positive
    rw [← mul_assoc, ← mul_assoc]
    apply C.positive.mul_mem _ (C.positive.inv_mem (C.lift_mem_positive (t,1)))
    rwa [C.positive_mul_comm, mul_inv_cancel_left]

theorem orthogonal_reflection {d : G} {i : Fin m} (hd : C.proj d = realReflectionGL i) : d ∈ K := by
  rw [C.mem_orthogonal, hd]
  change (realSpinReflection i)ᵀ * realSpinReflection i = 1
  rw [show (realSpinReflection i)ᵀ = realSpinReflection i from diagonal_transpose _,realSpinReflection_sq]

theorem det_reflection {d : G} {i : Fin m} (hd : C.proj d = realReflectionGL i) :
    (C.proj d).val.det = -1 := by
  rw [hd]
  change (realSpinReflection i).det = -1
  rw [realSpinReflection, det_diagonal, Fintype.prod_ite_eq]

variable [IsTopologicalGroup G]

theorem orthogonal_positive {k : G} (hk : k ∈ K) (hp : k ∈ C.positive) : C.j (C.spin k) = k := by
  rw [C.j_spin hp, C.polarLift_of_mem C.covering hk]

theorem orthogonal_negative {k : G} (hk : k ∈ K) (hp : k ∉ C.positive)
    {d : G} {i : Fin m} (hd : C.proj d = realReflectionGL i) :
    ∃ s, k = C.j s * d := by
  have hn : (C.proj k).val.det < 0 := lt_of_le_of_ne (le_of_not_gt hp) (GeneralLinearGroup.det_ne_zero _)
  have h : k*d⁻¹ ∈ C.positive := by
    rw [C.mem_positive, map_mul, Units.val_mul, det_mul, C.proj_inv_of_mem (C.orthogonal_reflection hd),
      det_transpose, C.det_reflection hd, mul_neg_one]
    exact neg_pos.mpr hn
  exact ⟨C.spin (k*d⁻¹), by rw [C.orthogonal_positive ((K).mul_mem hk
    ((K).inv_mem (C.orthogonal_reflection hd))) h, inv_mul_cancel_right]⟩

variable {F : G → ℂ} (hF : C.IsSpinRadial C.j F)

include hF in
theorem radial_orthogonal [NeZero m] {k : G} (hk : k ∈ K) (g : G) : F (k*g) = F (g*k) := by
  by_cases hp : k ∈ C.positive
  · simpa only [C.orthogonal_positive hk hp] using hF.rotate (C.spin k) g
  · obtain ⟨d,hd⟩ := C.surjective (realReflectionGL (0 : Fin m))
    obtain ⟨s,rfl⟩ := C.orthogonal_negative hk hp hd
    rw [mul_assoc, hF.rotate, mul_assoc, hF.reflect _ _ hd, mul_assoc]

include hF in
theorem radial_transpose [NeZero m] (hs : ∀ x ∉ C.positive, F x = 0) (g : G) : F (τ g) = F g := by
  by_cases hp : g ∈ C.positive
  · obtain ⟨k,hk,_,⟨t,rfl⟩,l,hl,rfl,hkl⟩ := C.cartan g
    have ho := (K).mul_mem hl hk
    have h := C.orthogonal_positive ho ((C.positive_mul_comm k l).mp (hkl hp))
    rw [C.transposeLift_mul, C.transposeLift_mul, C.transposeLift_diagonal,
      C.transposeLift_of_mem C.covering hk, C.transposeLift_of_mem C.covering hl,
      ← mul_assoc l⁻¹, ← C.radial_orthogonal hF ((K).inv_mem hk), ← C.radial_orthogonal hF hl,
      ← mul_assoc, ← mul_assoc,
      ← _root_.mul_inv_rev, ← h, ← map_inv, hF.diagonal C.reflections, hF.diagonal C.reflections,
      realSpinTrace_inv]
  · have hn : τ g ∉ C.positive := by
      rwa [C.mem_positive, C.proj_transposeLift, det_transpose]
    rw [hs _ hn, hs _ hp]

end Langlands.KazhdanPatterson.RealSpinCover
