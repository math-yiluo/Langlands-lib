import Langlands.Endoscopy.Weighted.OriginIwasawa
import Langlands.Endoscopy.Weighted.LeadingAbsoluteShift
import Langlands.Endoscopy.Weighted.PinnedRoots
import Langlands.Endoscopy.Weighted.FacetDenominatorProof
import Langlands.Endoscopy.Weighted.FacetHyperspecialFixer
import Langlands.Endoscopy.Weighted.FacetStrictLatticeBracketProof
import Langlands.GroupScheme.Lie.BracketBaseChange
import Langlands.GroupScheme.Lie.WeightSpaceBracket

/-! # Weight filtrations of chart coordinates and root elements -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj GeometricLie Langlands.GroupScheme.Lie.FieldLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} (C : Chart R P)

local notation "K" => SeparableClosure F
local notation "ord" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)

attribute [local instance] affineBaseChange rootsFinite

/-- A toral vector of the chart has weight zero. -/
theorem Chart.hasWeight_toral (T : ToralPoint D K) : C.HasWeight 0 (C.expand (T, 0)) := by
  refine ⟨fun h => absurd rfl h, fun b _ => ?_⟩
  simp

/-- A chart root vector has the weight of its root. -/
theorem Chart.hasWeight_root (b : R) : C.HasWeight (D.datum.root b) (C.root b) := by
  classical
  refine ⟨fun _ => by rw [Denominator.expand_symm_root], fun c hc => ?_⟩
  rw [Denominator.expand_symm_root]
  exact Pi.single_eq_of_ne (fun h => hc (by rw [h])) _

/-- Vectors whose chart coordinates vanish in `θ`-degrees below `j`. -/
def Chart.above (θ : D.X →ₗ[ℤ] ℤ) (j : ℤ) : Submodule K (Additive (lieKernel C.G K)) where
  carrier := {X | (0 < j → (C.expand.symm X).1 = 0) ∧
    ∀ b : R, θ (D.datum.root b) < j → (C.expand.symm X).2 b = 0}
  add_mem' := by
    rintro X Y ⟨hX1, hX2⟩ ⟨hY1, hY2⟩
    refine ⟨fun h => ?_, fun b hb => ?_⟩
    · rw [map_add, Prod.fst_add, hX1 h, hY1 h, add_zero]
    · rw [map_add, Prod.snd_add, Pi.add_apply, hX2 b hb, hY2 b hb, add_zero]
  zero_mem' := ⟨fun _ => by simp, fun b _ => by simp⟩
  smul_mem' := by
    rintro c X ⟨hX1, hX2⟩
    refine ⟨fun h => ?_, fun b hb => ?_⟩
    · rw [map_smul, Prod.smul_fst, hX1 h, smul_zero]
    · rw [map_smul, Prod.smul_snd, Pi.smul_apply, hX2 b hb, smul_zero]

/-- Vectors whose chart coordinates are concentrated in `θ`-degree `j`. -/
def Chart.deg (θ : D.X →ₗ[ℤ] ℤ) (j : ℤ) : Submodule K (Additive (lieKernel C.G K)) where
  carrier := {X | (j ≠ 0 → (C.expand.symm X).1 = 0) ∧
    ∀ b : R, θ (D.datum.root b) ≠ j → (C.expand.symm X).2 b = 0}
  add_mem' := by
    rintro X Y ⟨hX1, hX2⟩ ⟨hY1, hY2⟩
    refine ⟨fun h => ?_, fun b hb => ?_⟩
    · rw [map_add, Prod.fst_add, hX1 h, hY1 h, add_zero]
    · rw [map_add, Prod.snd_add, Pi.add_apply, hX2 b hb, hY2 b hb, add_zero]
  zero_mem' := ⟨fun _ => by simp, fun b _ => by simp⟩
  smul_mem' := by
    rintro c X ⟨hX1, hX2⟩
    refine ⟨fun h => ?_, fun b hb => ?_⟩
    · rw [map_smul, Prod.smul_fst, hX1 h, smul_zero]
    · rw [map_smul, Prod.smul_snd, Pi.smul_apply, hX2 b hb, smul_zero]

variable {C}

theorem Chart.deg_le_above {θ : D.X →ₗ[ℤ] ℤ} {j m : ℤ} (h : j ≤ m) : C.deg θ m ≤ C.above θ j := by
  rintro X ⟨hX1, hX2⟩
  exact ⟨fun hj => hX1 (by omega), fun b hb => hX2 b (by omega)⟩

theorem Chart.above_mono {θ : D.X →ₗ[ℤ] ℤ} {j j' : ℤ} (h : j ≤ j') : C.above θ j' ≤ C.above θ j := by
  rintro X ⟨hX1, hX2⟩
  exact ⟨fun hj => hX1 (by omega), fun b hb => hX2 b (by omega)⟩

theorem Chart.HasWeight.mem_deg {θ : D.X →ₗ[ℤ] ℤ} {wt : D.X} {X : Additive (lieKernel C.G K)}
    (h : C.HasWeight wt X) : X ∈ C.deg θ (θ wt) := by
  refine ⟨fun hj => h.1 fun hw => hj (by rw [hw, map_zero]), fun b hb => h.2 b ?_⟩
  rintro rfl
  exact hb rfl

/-- The coefficients of the root elements raise the `θ`-filtration by multiples of the degree of
the root. -/
theorem Chart.RootElements.coeff_above (e : C.RootElements) {θ : D.X →ₗ[ℤ] ℤ} {j : ℤ} (a : R)
    (n : ℕ) {X : Additive (lieKernel C.G K)} (hX : X ∈ C.above θ j) :
    e.coeff a n X ∈ C.above θ (j + n * θ (D.datum.root a)) := by
  obtain ⟨hX1, hX2⟩ := hX
  rw [C.expand_parts X, map_add, map_sum]
  refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun b _ => ?_)
  · by_cases hj : 0 < j
    · rw [hX1 hj, Prod.mk_zero_zero, map_zero, map_zero]
      exact Submodule.zero_mem _
    · have hw := (e.weight a n (C.hasWeight_toral (C.expand.symm X).1)).mem_deg (θ := θ)
      refine Chart.deg_le_above ?_ hw
      rw [zero_add, map_nsmul, nsmul_eq_mul]
      omega
  · rw [map_smul]
    by_cases hb : θ (D.datum.root b) < j
    · rw [hX2 b hb, zero_smul]
      exact Submodule.zero_mem _
    · refine Submodule.smul_mem _ _ (Chart.deg_le_above ?_
        ((e.weight a n (C.hasWeight_root b)).mem_deg (θ := θ)))
      rw [map_add, map_nsmul, nsmul_eq_mul]
      omega

/-- The coefficients of the root elements shift the `θ`-degree by multiples of the degree of the
root. -/
theorem Chart.RootElements.coeff_deg (e : C.RootElements) {θ : D.X →ₗ[ℤ] ℤ} {j : ℤ} (a : R)
    (n : ℕ) {X : Additive (lieKernel C.G K)} (hX : X ∈ C.deg θ j) :
    e.coeff a n X ∈ C.deg θ (j + n * θ (D.datum.root a)) := by
  obtain ⟨hX1, hX2⟩ := hX
  rw [C.expand_parts X, map_add, map_sum]
  refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun b _ => ?_)
  · by_cases hj : j ≠ 0
    · rw [hX1 hj, Prod.mk_zero_zero, map_zero, map_zero]
      exact Submodule.zero_mem _
    · have hw := (e.weight a n (C.hasWeight_toral (C.expand.symm X).1)).mem_deg (θ := θ)
      rw [zero_add, map_nsmul, nsmul_eq_mul] at hw
      rw [not_not.mp hj, zero_add]
      exact hw
  · rw [map_smul]
    by_cases hb : θ (D.datum.root b) ≠ j
    · rw [hX2 b hb, zero_smul]
      exact Submodule.zero_mem _
    · have hw := (e.weight a n (C.hasWeight_root b)).mem_deg (θ := θ)
      rw [map_add, map_nsmul, nsmul_eq_mul, not_not.mp hb] at hw
      exact Submodule.smul_mem _ _ hw

/-- A root element of nonnegative degree moves a vector of the filtration by a vector deeper by
the degree of its root. -/
theorem Chart.RootElements.adjoint_sub_mem_above (e : C.RootElements) {θ : D.X →ₗ[ℤ] ℤ} {j : ℤ}
    {a : R} (ha : 0 ≤ θ (D.datum.root a)) (s : K) {X : Additive (lieKernel C.G K)}
    (hX : X ∈ C.above θ j) :
    adjoint C.G K (e.elem a (Multiplicative.ofAdd s)) X - X ∈
      C.above θ (j + θ (D.datum.root a)) := by
  rw [e.expansion, Finset.sum_range_succ', pow_zero, one_smul, e.coeff_zero,
    Module.End.one_apply, add_sub_cancel_right]
  refine Submodule.sum_mem _ fun n _ =>
    Submodule.smul_mem _ _ (Chart.above_mono ?_ (e.coeff_above a (n + 1) hX))
  push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℤ) n) ha]

/-- A root element of degree zero preserves each `θ`-degree. -/
theorem Chart.RootElements.adjoint_mem_deg (e : C.RootElements) {θ : D.X →ₗ[ℤ] ℤ} {j : ℤ}
    {a : R} (ha : θ (D.datum.root a) = 0) (s : K) {X : Additive (lieKernel C.G K)}
    (hX : X ∈ C.deg θ j) :
    adjoint C.G K (e.elem a (Multiplicative.ofAdd s)) X ∈ C.deg θ j := by
  rw [e.expansion]
  refine Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ ?_
  have h := e.coeff_deg a n hX
  rwa [ha, mul_zero, add_zero] at h

/-- The inverse of an ordered product of root elements. -/
theorem Chart.RootElements.prod_inv (e : C.RootElements) (σ : R → K) (l : List R) :
    ((l.map fun a => e.elem a (Multiplicative.ofAdd (σ a))).prod)⁻¹ =
      (l.reverse.map fun a => e.elem a (Multiplicative.ofAdd (-σ a))).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, mul_inv_rev, ofAdd_neg, map_inv]

/-- An ordered product of root elements of degrees at least `m ≥ 0` moves a vector of the
filtration by a vector deeper by `m`. -/
theorem Chart.RootElements.prod_sub_mem_above (e : C.RootElements) {θ : D.X →ₗ[ℤ] ℤ} {m : ℤ}
    (hm : 0 ≤ m) (σ : R → K) :
    ∀ l : List R, (∀ a ∈ l, m ≤ θ (D.datum.root a)) →
      ∀ {j : ℤ} {X : Additive (lieKernel C.G K)}, X ∈ C.above θ j →
        adjoint C.G K (l.map fun a => e.elem a (Multiplicative.ofAdd (σ a))).prod X - X ∈
          C.above θ (j + m)
  | [], _, j, X, _ => by simp
  | a :: l, hl, j, X, hX => by
    have ih := prod_sub_mem_above e hm σ l (fun b hb => hl b (List.mem_cons_of_mem a hb)) hX
    have ha := hl a List.mem_cons_self
    set V := adjoint C.G K (l.map fun a => e.elem a (Multiplicative.ofAdd (σ a))).prod X with hVdef
    have hV : V ∈ C.above θ j := by
      have h := Submodule.add_mem _ (Chart.above_mono (j := j) (j' := j + m) (by omega) ih) hX
      rwa [sub_add_cancel] at h
    have h1 := e.adjoint_sub_mem_above (a := a) (by omega) (σ a) hV
    rw [List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply, ← hVdef]
    have hsplit : adjoint C.G K (e.elem a (Multiplicative.ofAdd (σ a))) V - X =
        (adjoint C.G K (e.elem a (Multiplicative.ofAdd (σ a))) V - V) + (V - X) := by abel
    rw [hsplit]
    exact Submodule.add_mem _
      (Chart.above_mono (j := j + m) (j' := j + θ (D.datum.root a)) (by omega) h1) ih

/-- An ordered product of root elements of degree zero preserves each `θ`-degree. -/
theorem Chart.RootElements.prod_mem_deg (e : C.RootElements) {θ : D.X →ₗ[ℤ] ℤ} (σ : R → K) :
    ∀ l : List R, (∀ a ∈ l, θ (D.datum.root a) = 0) →
      ∀ {j : ℤ} {X : Additive (lieKernel C.G K)}, X ∈ C.deg θ j →
        adjoint C.G K (l.map fun a => e.elem a (Multiplicative.ofAdd (σ a))).prod X ∈ C.deg θ j
  | [], _, j, X, hX => by simpa using hX
  | a :: l, hl, j, X, hX => by
    rw [List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply]
    exact e.adjoint_mem_deg (hl a List.mem_cons_self) (σ a)
      (prod_mem_deg e σ l (fun b hb => hl b (List.mem_cons_of_mem a hb)) hX)

/-- An element whose adjoint action and that of its inverse preserve the integral vectors lies
in the stabilizer of the bounds at the origin. -/
theorem Chart.mem_splitStabilizer_zero {g : GeometricLie.Points K C.G}
    (h1 : ∀ X, C.splitBound 0 0 X → C.splitBound 0 0 (adjoint C.G K g X))
    (h2 : ∀ X, C.splitBound 0 0 X → C.splitBound 0 0 (adjoint C.G K g⁻¹ X)) :
    g ∈ C.splitStabilizer 0 := by
  intro d X
  refine ⟨fun hX => ?_, fun hX => C.splitBound_map_of_zero (adjoint C.G K g) h1 hX⟩
  have h := C.splitBound_map_of_zero (adjoint C.G K g⁻¹) h2 hX
  rwa [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at h

/-- A root element with integral parameter preserves the integral vectors. -/
theorem Chart.RootElements.splitBound_adjoint (e : C.RootElements) (a : R) {s : K}
    (hs : 0 ≤ ord s) {X : Additive (lieKernel C.G K)} (hX : C.splitBound 0 0 X) :
    C.splitBound 0 0 (adjoint C.G K (e.elem a (Multiplicative.ofAdd s)) X) := by
  rw [e.expansion]
  refine C.splitBound_sum _ _ fun n _ => C.splitBound_smul ?_ (e.integral a n hX)
  rw [AddValuation.map_pow]
  simpa using nsmul_nonneg hs n

/-- A root element with integral parameter lies in the stabilizer of the bounds at the
origin. -/
theorem Chart.RootElements.elem_mem (e : C.RootElements) (a : R) {s : K} (hs : 0 ≤ ord s) :
    e.elem a (Multiplicative.ofAdd s) ∈ C.splitStabilizer 0 := by
  refine Chart.mem_splitStabilizer_zero (fun X hX => e.splitBound_adjoint a hs hX)
    (fun X hX => ?_)
  rw [← map_inv, ← ofAdd_neg]
  exact e.splitBound_adjoint a (by rwa [AddValuation.map_neg]) hX

/-- Positive multiples of a root are never roots except the root itself. -/
theorem Chart.root_ne_nsmul (C : Chart R P) {n : ℕ} (hn : 2 ≤ n) (a b : R) :
    D.datum.root b ≠ n • D.datum.root a ∧ n • D.datum.root a ≠ 0 := by
  obtain ⟨⟨_, _⟩, _, _⟩ := C.lattices
  have := C.p.toSplitPinning.isReduced
  set Q := C.p.toSplitPinning.rootDatum
  have hw (c : R) : C.L.weight (D.datum.root c) = Q.root (C.L.index.symm c) := by
    rw [← C.L.root, Equiv.apply_symm_apply]
  have hr := Q.ne_zero (C.L.index.symm a)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' : Q.root (C.L.index.symm b) = (n : ℤ) • Q.root (C.L.index.symm a) := by
      rw [← hw, ← hw, h, map_nsmul, natCast_zsmul]
    have hdep : ¬ LinearIndependent ℤ ![Q.root (C.L.index.symm b), Q.root (C.L.index.symm a)] := by
      rw [LinearIndependent.pair_iff]
      intro hli
      have h0 := hli 1 (-(n : ℤ)) (by rw [h', one_smul, neg_smul, add_neg_cancel])
      exact one_ne_zero h0.1
    rcases RootPairing.IsReduced.eq_or_eq_neg (P := Q) _ _ hdep with h2 | h2
    · rw [h'] at h2
      have h3 : ((n : ℤ) - 1) • Q.root (C.L.index.symm a) = 0 := by
        rw [sub_smul, h2, one_smul, sub_self]
      rcases smul_eq_zero.mp h3 with h0 | h0
      · omega
      · exact hr h0
    · rw [h'] at h2
      have h3 : ((n : ℤ) + 1) • Q.root (C.L.index.symm a) = 0 := by
        rw [add_smul, h2, one_smul, neg_add_cancel]
      rcases smul_eq_zero.mp h3 with h0 | h0
      · omega
      · exact hr h0
  · have h3 : (n : ℤ) • Q.root (C.L.index.symm a) = 0 := by
      rw [← hw, ← map_zsmul, natCast_zsmul, h, map_zero]
    rcases smul_eq_zero.mp h3 with h0 | h0
    · omega
    · exact hr h0

/-- A vector whose weight is a multiple at least two of a root vanishes. -/
theorem Chart.eq_zero_of_hasWeight_nsmul {n : ℕ} (hn : 2 ≤ n) (a : R)
    {X : Additive (lieKernel C.G K)} (h : C.HasWeight (n • D.datum.root a) X) : X = 0 := by
  rw [C.expand_parts X, h.1 (C.root_ne_nsmul hn a a).2]
  simp [h.2 _ (C.root_ne_nsmul hn a _).1]

/-- A root element of a root vanishing on a toral vector fixes it. -/
theorem Chart.RootElements.adjoint_toral (e : C.RootElements) {a : R} {T : ToralPoint D K}
    (hT : T (D.datum.root a) = 0) (s : K) :
    adjoint C.G K (e.elem a (Multiplicative.ofAdd s)) (C.expand (T, 0)) = C.expand (T, 0) := by
  rw [e.expansion, Finset.sum_eq_single 0]
  · rw [pow_zero, one_smul, e.coeff_zero, Module.End.one_apply]
  · intro n _ hn
    rcases n with _ | _ | n
    · exact absurd rfl hn
    · rw [e.coeff_one, ← lie_skew, C.lie_expand_toral_root, hT, zero_smul, neg_zero, smul_zero]
    · have hw := e.weight a (n + 2) (C.hasWeight_toral T)
      rw [zero_add] at hw
      rw [Chart.eq_zero_of_hasWeight_nsmul (by omega) a hw, smul_zero]
  · intro h
    simp at h

end Langlands.Endoscopy.Weighted.Facet
