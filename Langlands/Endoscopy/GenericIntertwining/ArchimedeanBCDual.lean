import Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointParameter
import Langlands.Endoscopy.GenericIntertwining.SplitBCTorusProof
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComplexLeviAssembly

/-! # Block coordinates of the split symplectic and odd orthogonal dual Levi

The block embedding for the dual family preserves the form and determinant,
and is block diagonal for the restricted weights of the original Levi.
-/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalAdjoint

open ClassicalTits ClassicalWeight CentralBlocks MatrixWeight BC.Intervals
open SplitBC (Family Index blockPos cutLabel cutLabel_monotone cutLabel_isSelfDual)
open SplitBC.LeviBlocks SelfDualBlocks
open scoped _root_.Matrix Classical

variable (b : Family) {n : ℕ} (c : EvenOrthogonal.Cuts n)

private theorem residual_restrict {i : Fin n} (hi : c.last ≤ i.val) :
    restrict (BC.level b c) (axis i) = 0 := by
  have hz : coord (BC.level b c) i = 0 := by
    by_contra h
    obtain ⟨k, hk⟩ := GLBlocks.inside_of_nonzero h
    exact hi.not_gt hk.lt_last
  funext x
  change (if x ∈ (BC.level b c).splitCenter then dotProduct (axis i) x else 0) = 0
  split
  · rename_i hx
    simp only [axis, single_dotProduct, one_mul]
    exact congrFun hz ⟨x, hx⟩
  · rfl

private def signedAxis {N : ℕ} (i : Fin N) : Lattice n :=
  if h : i.val < n then axis ⟨i.val, h⟩
  else if h' : i.rev.val < n then -axis ⟨i.rev.val, h'⟩ else 0

variable {d : Family}

private theorem restrict_key (i : Index d n) {k : c.ends} (hi : cutLabel d c i = key c k) :
    restrict (BC.level b c) (signedAxis i) = restrict (BC.level b c) (axis (first c k)) := by
  obtain ⟨j, rfl⟩ := exists_blockPos_of_cutLabel c hi
  have h := (blockPos_lt_last (b := d) c k j).trans_le (SplitBC.last_le c)
  rw [signedAxis, dite_eq_left h]
  exact GLBlocks.restrict_axis_eq b (GLBlocks.slot_inside c k j) (first_mem c k)

private theorem restrict_neg_key (i : Index d n) {k : c.ends} (hi : cutLabel d c i = -key c k) :
    restrict (BC.level b c) (signedAxis i) = -restrict (BC.level b c) (axis (first c k)) := by
  have hr : cutLabel d c i.rev = key c k := by rw [cutLabel_isSelfDual c, hi, neg_neg]
  have ht := SplitBC.two_mul_le_size d n
  have hs : i.rev.val < n := SplitBC.lt_of_cutLabel_neg (hr.trans_lt (key_neg c k.property))
  have hn : ¬i.val < n := by rw [Fin.val_rev] at hs; omega
  rw [signedAxis, dite_eq_right hn, dite_eq_left hs, map_neg]
  have h := restrict_key b c i.rev hr
  rw [signedAxis, dite_eq_left hs] at h
  exact congrArg Neg.neg h

private theorem restrict_middle (i : Index d n) (hi : cutLabel d c i = 0) :
    restrict (BC.level b c) (signedAxis i) = 0 := by
  obtain ⟨j, rfl⟩ := exists_middlePos_of_cutLabel c hi
  have he := size_eq d (SplitBC.last_le c)
  have hj := j.isLt
  unfold signedAxis
  split
  · apply residual_restrict
    simp [middlePos_val]
  split
  · rw [map_neg, neg_eq_zero]
    apply residual_restrict
    simp only [Fin.val_rev, middlePos_val]
    omega
  exact map_zero _

private theorem restrict_eq_of_label (i j : Index d n) (h : cutLabel d c i = cutLabel d c j) :
    restrict (BC.level b c) (signedAxis i) = restrict (BC.level b c) (signedAxis j) := by
  rcases lt_trichotomy (cutLabel d c i) 0 with hi | hi | hi
  · obtain ⟨k, u, hu⟩ := exists_blockPos c (x := i) (SplitBC.lt_last_of_cutLabel_neg hi)
    have he : cutLabel d c i = key c k := by rw [← hu, cutLabel_blockPos]
    rw [restrict_key b c i he, restrict_key b c j (h.symm.trans he)]
  · rw [restrict_middle b c i hi, restrict_middle b c j (h.symm.trans hi)]
  · obtain ⟨k, u, hu⟩ := exists_blockPos c (x := i.rev) (SplitBC.rev_lt_last_of_cutLabel_pos hi)
    have he : cutLabel d c i = -key c k := by
      rw [← cutLabel_blockPos (b := d) c k u, hu, cutLabel_isSelfDual c, neg_neg]
    rw [restrict_neg_key b c i he, restrict_neg_key b c j (h.symm.trans he)]

/-- Embedding of the labelled matrix blocks, using the contragredients on the
opposite side in the reversed basis. The middle matrix is arbitrary here. -/
def bcDualMatrix : c.Blocks ℂ × GL (Fin (size (BC.kind b) (n - c.last))) ℂ →*
    GL (Fin (size (BC.kind b) n)) ℂ := by
  cases b
  · exact leviHom .oddSO c ℂ
  · exact leviHom .sp c ℂ

theorem continuous_bcDualMatrix : Continuous (bcDualMatrix b c) := by
  cases b
  · exact continuous_leviHom (b := .oddSO) c
  · exact continuous_leviHom (b := .sp) c

theorem bcDualMatrix_injective : Function.Injective (bcDualMatrix b c) := by
  cases b
  · exact leviHom_injective (b := .oddSO) c
  · exact leviHom_injective (b := .sp) c

private theorem blocks_aux (a : c.Blocks ℂ) (g : GL (Index d (n - c.last)) ℂ) :
    Blocks (fun i => restrict (BC.level b c) (signedAxis i)) false (leviHom d c ℂ (a,g)).val := by
  have hm := (mem_leviSubgroup_iff ℂ (cutLabel_monotone c) _).mp
    (leviHom_mem_leviSubgroup c a g)
  intro i j hij
  exact restrict_eq_of_label b c i j (by by_contra h; exact hij (hm i j h))

theorem bcDualMatrix_blocks (a : c.Blocks ℂ) (g : GL (Fin (size (BC.kind b) (n - c.last))) ℂ) :
    Blocks (fun i => restrict (BC.level b c) (weight (BC.kind b) n i)) false
      (bcDualMatrix b c (a, g)).val := by
  cases b
  · exact blocks_aux .sp c (d := .oddSO) a g
  · exact blocks_aux .oddSO c (d := .sp) a g

theorem gram_odd_eq_sp (m : ℕ) : gram (BC.kind .oddSO) m = SplitBC.gram .sp m ℂ := by
  ext i j
  simp [gram, BC.kind, SplitBC.gram]
  rfl

theorem bcDualMatrix_dual (a : c.Blocks ℂ) {g : GL (Fin (size (BC.kind b) (n - c.last))) ℂ}
    (hg : g ∈ group (BC.kind b) (n - c.last)) :
    bcDualMatrix b c (a, g) ∈ group (BC.kind b) n := by
  obtain ⟨hf, hd⟩ := hg (by cases b <;> decide)
  intro _
  cases b
  · have hp := (leviHom_mem_points_iff (b := .oddSO) c a g).mpr
      (ComplexClassical.mem_points_of .oddSO g hf (fun _ => hd))
    exact ⟨hp.1, (det_leviHom (b := .oddSO) c a g).trans hd⟩
  · rw [gram_odd_eq_sp] at hf ⊢
    have hp := (leviHom_mem_points_iff (b := .sp) c a g).mpr
      (ComplexClassical.mem_points_of .sp g hf (fun _ => hd))
    exact ⟨hp.1, (det_leviHom (b := .sp) c a g).trans hd⟩


variable {G : Type}

/-- Compact closures of all coordinates suffice for boundedness after continuous
assembly. There is no compactness hypothesis on the source. -/
theorem compactClosure_blocks {ι : Type*} {A : ι → Type*} {B C : Type*}
    [∀ i, TopologicalSpace (A i)] [TopologicalSpace B] [TopologicalSpace C] [T2Space C]
    {f : ∀ i, G → A i} {g : G → B} {e : (∀ i, A i) × B → C}
    (hf : ∀ i, IsCompact (closure (Set.range (f i))))
    (hg : IsCompact (closure (Set.range g))) (he : Continuous e) :
    IsCompact (closure (Set.range fun w => e (fun i => f i w, g w))) := by
  have h := ((isCompact_univ_pi hf).prod hg).image he
  refine h.of_isClosed_subset isClosed_closure (closure_minimal ?_ h.isClosed)
  rintro _ ⟨w, rfl⟩
  exact ⟨(fun i => f i w, g w), ⟨fun i _ => subset_closure ⟨w, rfl⟩,
    subset_closure ⟨w, rfl⟩⟩, rfl⟩

variable [Group G] [TopologicalSpace G] (η : G →ₜ* ℂˣ)
    (φ : ∀ i : c.ends, G →* GL (Fin (c.width i)) ℂ)
    (ψ : G →* GL (Fin (size (BC.kind b) (n - c.last))) ℂ)
    (hφ : ∀ i, Continuous (φ i)) (hψ : Continuous ψ)
    (hdual : ∀ w, ψ w ∈ group (BC.kind b) (n - c.last))

/-- The dual Levi cocycle in the standard representation for split types B and C.
The split action makes this independent of the choice of the auxiliary character. -/
def bcAssembly : Parameter (BC.level b c) .split η where
  toFun w := bcDualMatrix b c (fun i => φ i w, ψ w)
  continuous := (continuous_bcDualMatrix b c).comp ((continuous_pi hφ).prodMk hψ)
  dual w := bcDualMatrix_dual b c _ (hdual w)
  levi w := bcDualMatrix_blocks b c _ _
  cocycle w v := by
    have h : (fun i => φ i (w * v), ψ (w * v)) =
        (fun i => φ i w, ψ w) * (fun i => φ i v, ψ v) :=
      Prod.ext (funext fun i => map_mul (φ i) w v) (map_mul ψ w v)
    rw [h, map_mul, Units.val_mul]
    simp [twistGroup]

theorem bcAssembly_bounded (hφb : ∀ i, IsCompact (closure (Set.range (φ i))))
    (hψb : IsCompact (closure (Set.range ψ))) :
    (bcAssembly b c η φ ψ hφ hψ hdual).Bounded :=
  compactClosure_blocks (f := fun i => φ i) hφb hψb (continuous_bcDualMatrix b c)

/-- All labelled coordinates are recoverable, even if the same irreducible
summand occurs several times. -/
theorem bcAssembly_eq_iff (w : G) (a : c.Blocks ℂ)
    (g : GL (Fin (size (BC.kind b) (n - c.last))) ℂ) :
    (bcAssembly b c η φ ψ hφ hψ hdual).toFun w = bcDualMatrix b c (a, g) ↔
      (∀ i, φ i w = a i) ∧ ψ w = g := by
  unfold bcAssembly
  rw [show bcDualMatrix b c (fun i => φ i w, ψ w) = bcDualMatrix b c (a, g) ↔ _ from
    (bcDualMatrix_injective b c).eq_iff, Prod.mk.injEq, funext_iff]

/-- Conjugating all inputs independently gives one conjugation in the dual Levi. -/
theorem bcAssembly_conjugate
    (φ' : ∀ i : c.ends, G →* GL (Fin (c.width i)) ℂ)
    (ψ' : G →* GL (Fin (size (BC.kind b) (n - c.last))) ℂ)
    (hφ' : ∀ i, Continuous (φ' i)) (hψ' : Continuous ψ')
    (hdual' : ∀ w, ψ' w ∈ group (BC.kind b) (n - c.last))
    (a : c.Blocks ℂ) (g : GL (Fin (size (BC.kind b) (n - c.last))) ℂ)
    (hg : g ∈ group (BC.kind b) (n - c.last))
    (ha : ∀ i w, φ' i w = a i * φ i w * (a i)⁻¹) (he : ∀ w, ψ' w = g * ψ w * g⁻¹) :
    ∃ u ∈ group (BC.kind b) n,
      Blocks (fun i => restrict (BC.level b c) (weight (BC.kind b) n i)) false u.val ∧
      ∀ w, (bcAssembly b c η φ' ψ' hφ' hψ' hdual').toFun w =
        u * (bcAssembly b c η φ ψ hφ hψ hdual).toFun w * u⁻¹ := by
  refine ⟨_, bcDualMatrix_dual b c a hg, bcDualMatrix_blocks b c a g, fun w => ?_⟩
  change bcDualMatrix b c (fun i => φ' i w, ψ' w) =
    bcDualMatrix b c (a,g) * bcDualMatrix b c (fun i => φ i w, ψ w) * (bcDualMatrix b c (a,g))⁻¹
  rw [← map_inv, ← map_mul, ← map_mul]
  exact congrArg _ (Prod.ext (funext fun i => ha i w) (he w))

end Langlands.Endoscopy.GenericIntertwining.ClassicalAdjoint
