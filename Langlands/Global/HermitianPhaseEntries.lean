import Langlands.Global.HermitianPhaseWords

/-! # Entry bounds for rank one Hermitian reduction -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open MeasureTheory Module Langlands.Shimura Set Filter
open scoped TensorProduct Classical

namespace Langlands.Global.WeilSiegel

open RankinSelbergGlobal.SchwartzBruhatProof Langlands.Automorphic.CuspidalWhittaker
variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "X" => (A × A × A)
local notation "Xf" => (Bf × Bf × Bf)
local notation "Z" => (X × Xf)
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsModuleTopology Af Bf := ⟨rfl⟩
private local instance : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf
local notation "H" => FramePhasePerm (B := B)
variable (σ : AlgebraInvolution ℚ B) [IsSimpleRing B] {r : ℕ}
    (c : Basis (Fin r) ℚ (rationalLevels σ))

/-- Bounds on the four entries after acting by a rational matrix and removing
the cusp dilation. At finite places the rational entries lie in one compact set. -/
def HasFrameEntryReduction : Prop :=
  ∃ (C : ℝ) (K : Set Bf), 1 ≤ C ∧ IsCompact K ∧
    ∀ t : ℝ, 0 < t → ∀ z : A, σ.baseChange ℝ z = z →
      ∃ (s : ℝ) (p q v w : B), 1 ≤ s ∧ IsFramePhaseWord σ c p q v w ∧
        (1 ⊗ₜ[ℚ] p : Bf) ∈ K ∧ (1 ⊗ₜ[ℚ] q : Bf) ∈ K ∧
        (1 ⊗ₜ[ℚ] v : Bf) ∈ K ∧ (1 ⊗ₜ[ℚ] w : Bf) ∈ K ∧
        ‖s • t⁻¹ • ((1 ⊗ₜ[ℚ] p : A) + z * (1 ⊗ₜ[ℚ] v))‖ ≤ C ∧
        ‖s • t • (1 ⊗ₜ[ℚ] v : A)‖ ≤ C ∧
        ‖s⁻¹ • t⁻¹ • ((1 ⊗ₜ[ℚ] q : A) + z * (1 ⊗ₜ[ℚ] w))‖ ≤ C ∧
        ‖s⁻¹ • t • (1 ⊗ₜ[ℚ] w : A)‖ ≤ C

private def entryBlock (C : ℝ) (K : Set Bf) : Set H :=
  {M | ∀ x y : Z,
    ‖((M (x,y)).1.1,(M (x,y)).2.1)‖ ≤ (C+C) * ‖(x.1,y.1)‖ ∧
    ∃ p ∈ K, ∃ q ∈ K, ∃ v ∈ K, ∃ w ∈ K,
      ((M (x,y)).1.2,(M (x,y)).2.2) =
        (frameRight p x.2 + frameRight v y.2,frameRight q x.2 + frameRight w y.2)}

omit [IsSimpleRing B] in
private theorem bounds_entryBlock {C : ℝ} {K : Set Bf} (hC : 1 ≤ C) (hK : IsCompact K) :
    HasFramePhaseBounds (entryBlock C K) := by
  refine ⟨⟨C+C,by linarith,fun M hM p => (hM p.1 p.2).1⟩,?_⟩
  intro L hL
  let T : (Xf × Xf) × (Bf × Bf) × (Bf × Bf) → Xf × Xf := fun z =>
    (frameRight z.2.1.1 z.1.1 + frameRight z.2.2.1 z.1.2,
     frameRight z.2.1.2 z.1.1 + frameRight z.2.2.2 z.1.2)
  have h := hL.prod ((hK.prod hK).prod (hK.prod hK))
  refine ⟨_,h.image (show Continuous T by unfold T frameRight; fun_prop),?_⟩
  intro M hM a ha
  obtain ⟨p,hp,q,hq,v,hv,w,hw,he⟩ := (hM a.1 a.2).2
  exact ⟨((a.1.2,a.2.2),(p,q),(v,w)),⟨ha,⟨hp,hq⟩,hv,hw⟩,he.symm⟩

omit [IsSimpleRing B] in
private theorem right_bound (p : A) (x : X) : ‖frameRight p x‖ ≤ ‖x‖ * ‖p‖ := by
  rw [frameRight,Prod.norm_def,Prod.norm_def,Prod.norm_def (x := x)]
  refine max_le ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) ?_
  rw [Prod.norm_def (x := x.2)]
  exact max_le ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
    ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _)))
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
    ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _)))

omit [IsSimpleRing B] in
private theorem row_bound {p v : A} {C : ℝ} (hp : ‖p‖ ≤ C) (hv : ‖v‖ ≤ C) (x y : X) :
    ‖frameRight p x + frameRight v y‖ ≤ (C+C) * ‖(x,y)‖ := by
  rw [add_mul,mul_comm C,Prod.norm_def]
  exact (norm_add_le _ _).trans (add_le_add
    ((right_bound p x).trans (mul_le_mul (le_max_left _ _) hp (norm_nonneg _) (by positivity)))
    ((right_bound v y).trans (mul_le_mul (le_max_right _ _) hv (norm_nonneg _) (by positivity))))

omit [IsSimpleRing B] [Module.Finite ℚ B] in
private theorem row_scale (s t : ℝ) (z p v : A) (x y : X) :
    s • (frameRight p (t⁻¹ • x) + frameRight v (t • y + frameRight z (t⁻¹ • x))) =
      frameRight (s • t⁻¹ • (p + z * v)) x + frameRight (s • t • v) y := by
  simp [frameRight,mul_add,add_mul,mul_assoc,smul_add,← add_assoc,add_right_comm]

set_option maxHeartbeats 1200000 in
theorem HasFrameEntryReduction.phase (h : HasFrameEntryReduction σ c) : HasFramePhaseReduction σ c := by
  obtain ⟨C,K,hC,hK,hred⟩ := h
  refine ⟨entryBlock C K,bounds_entryBlock hC hK,?_⟩
  intro t ht u
  let z := frameModulationParameter σ c ℝ u
  obtain ⟨s,p,q,v,w,hs,⟨γ,hγ,he⟩,hp,hq,hv,hw,hp',hv',hq',hw'⟩ :=
    hred t ht z (frameModulationParameter_symmetric σ c ℝ u)
  let D := framePhaseShear (frameModulationShift σ c u 0) * framePhaseScale t ht
  let T : H := framePhaseScale s (zero_lt_one.trans_le hs)
  refine ⟨γ⁻¹, inv_mem hγ, s, hs, T⁻¹ * (γ * D), ?_, by unfold T D; simp⟩
  intro x y
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  let x' := frameStretch t⁻¹ x
  let y' := frameStretch t y + frameModulationShift σ c u 0 x'
  have hd : D (x,y) = (x',y') := rfl
  rw [hd,he]
  have hy : y'.2 = y.2 := by
    change y.2 + frameRight (frameModulationParameter σ c Af 0) x'.2 = _
    simp [frameModulationParameter,frameRight]
  constructor
  · change ‖(s • (frameRight (1 ⊗ₜ[ℚ] p) (t⁻¹ • x.1) +
        frameRight (1 ⊗ₜ[ℚ] v) (t • y.1 + frameRight z (t⁻¹ • x.1))),
        s⁻¹ • (frameRight (1 ⊗ₜ[ℚ] q) (t⁻¹ • x.1) +
        frameRight (1 ⊗ₜ[ℚ] w) (t • y.1 + frameRight z (t⁻¹ • x.1))))‖ ≤ _
    rw [row_scale,row_scale,Prod.norm_def]
    exact max_le (row_bound hp' hv' _ _) (row_bound hq' hw' _ _)
  · refine ⟨_,hp,_,hq,_,hv,_,hw,?_⟩
    rw [← hy]
    rfl

end Langlands.Global.WeilSiegel
