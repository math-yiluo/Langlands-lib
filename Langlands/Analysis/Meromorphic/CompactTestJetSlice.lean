import Langlands.Analysis.ClosedSubmoduleSmoothness
import Langlands.Analysis.Meromorphic.CompactSliceSmoothness
import Langlands.Analysis.Meromorphic.CompactTestJets
import Mathlib.Analysis.Normed.Group.Submodule

/-! # Smooth families of compactly supported jets -/

noncomputable section

open Set TopologicalSpace
open scoped BoundedContinuousFunction ContDiff Distributions Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 10000
set_option maxHeartbeats 1200000

namespace Langlands.Analysis

universe u v w

variable {V : Type u} {W : Type v} {F : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedSpace ℂ F] [SMulCommClass ℝ ℂ F]

omit [NormedSpace ℂ F] [SMulCommClass ℝ ℂ F] in
private theorem contDiff_slice_right {f : V × W → F} {s : Set V} {x : V} {m : ℕ∞ω}
    (hf : ContDiffOn ℝ m f (s ×ˢ univ)) (hx : x ∈ s) :
    ContDiff ℝ m (fun y => f (x, y)) := by
  rw [← contDiffOn_univ]
  have he : ContDiff ℝ m (fun y : W => (x, y)) := contDiff_const.prodMk contDiff_id
  exact hf.comp he.contDiffOn (fun y _ => ⟨hx, mem_univ y⟩)

/-- The finite jet of a slice of a finitely differentiable function,
set to zero outside the parameter domain. -/
def compactTestJetSliceFinite (K : Compacts W) (n : ℕ) {s : Set V} {f : V × W → F}
    (hf : ContDiffOn ℝ n f (s ×ˢ univ))
    (hK : ∀ x ∈ s, EqOn (fun y => f (x, y)) 0 (K : Set W)ᶜ) (x : V) :
    compactTestJetSpace (F := F) K n := by
  classical
  exact if hx : x ∈ s then
    compactTestJet K n ⟨fun y => f (x, y), contDiff_slice_right hf hx, hK x hx⟩
    else 0

@[simp]
theorem compactTestJetEval_sliceFinite (K : Compacts W) (n : ℕ) {s : Set V} {f : V × W → F}
    (hf : ContDiffOn ℝ n f (s ×ˢ univ))
    (hK : ∀ x ∈ s, EqOn (fun y => f (x, y)) 0 (K : Set W)ᶜ) {x : V} (hx : x ∈ s) (y : W) :
    compactTestJetEval K n y (compactTestJetSliceFinite K n hf hK x) = f (x, y) := by
  simp [compactTestJetSliceFinite, hx]
  rfl

/-- The finite jet of a slice, set to zero outside the parameter domain. -/
def compactTestJetSlice (K : Compacts W) (n : ℕ) {s : Set V} {f : V × W → F}
    (hf : ContDiffOn ℝ ∞ f (s ×ˢ univ))
    (hK : ∀ x ∈ s, EqOn (fun y => f (x, y)) 0 (K : Set W)ᶜ) (x : V) :
    compactTestJetSpace (F := F) K n := by
  classical
  exact if hx : x ∈ s then
    compactTestJet K n ⟨fun y => f (x, y), (contDiff_slice_right hf hx).of_le (by simp), hK x hx⟩
    else 0

@[simp]
theorem compactTestJetEval_slice (K : Compacts W) (n : ℕ) {s : Set V} {f : V × W → F}
    (hf : ContDiffOn ℝ ∞ f (s ×ˢ univ))
    (hK : ∀ x ∈ s, EqOn (fun y => f (x, y)) 0 (K : Set W)ᶜ) {x : V} (hx : x ∈ s) (y : W) :
    compactTestJetEval K n y (compactTestJetSlice K n hf hK x) = f (x, y) := by
  simp [compactTestJetSlice, hx]
  rfl

omit [NormedSpace ℂ F] [SMulCommClass ℝ ℂ F] in
private theorem contDiffOn_iteratedFDeriv_slice_right {s : Set V} (hs : IsOpen s)
    {f : V × W → F} {m n : ℕ∞ω} (hf : ContDiffOn ℝ n f (s ×ˢ univ))
    (i : ℕ) (hmi : m + i ≤ n) :
    ContDiffOn ℝ m (fun p : V × W => iteratedFDeriv ℝ i (fun y => f (p.1, y)) p.2)
      (s ×ˢ univ) := by
  let inr := ContinuousLinearMap.inr ℝ V W
  let restrict := ContinuousMultilinearMap.compContinuousLinearMapL (F := F)
    (fun _ : Fin i => inr)
  have hopen : IsOpen (s ×ˢ (univ : Set W)) := hs.prod isOpen_univ
  have hD : ContDiffOn ℝ m (iteratedFDeriv ℝ i f) (s ×ˢ univ) :=
    fun p hp => ((hf p hp).contDiffAt (hopen.mem_nhds hp)).iteratedFDeriv_right hmi
      |>.contDiffWithinAt
  have hc : ContDiff ℝ m (⇑restrict) := restrict.contDiff
  apply (hc.comp_contDiffOn hD).congr
  rintro ⟨x, y⟩ hp
  let a : V × W := (x, 0)
  let shift (p : V × W) := a + p
  let u := shift ⁻¹' (s ×ˢ (univ : Set W))
  have hu : IsOpen u := hopen.preimage (continuous_const.add continuous_id)
  have hpre : inr ⁻¹' u = univ := by
    ext z
    simp [u, shift, a, inr, hp.1]
  have hin : inr y ∈ u := by
    change y ∈ inr ⁻¹' u
    rw [hpre]
    trivial
  have hshift : ContDiffOn ℝ n (fun p => f (a + p)) u :=
    hf.comp (contDiff_const.add contDiff_id).contDiffOn (mapsTo_preimage _ _)
  have huniq : UniqueDiffOn ℝ (inr ⁻¹' u) := hpre.symm ▸ uniqueDiffOn_univ
  have hi : (i : ℕ∞ω) ≤ n := (le_add_of_nonneg_left bot_le).trans hmi
  have hcomp := inr.iteratedFDerivWithin_comp_right hshift hu.uniqueDiffOn huniq hin (i := i)
    hi
  rw [hpre, iteratedFDerivWithin_univ, iteratedFDerivWithin_of_isOpen i hu hin,
    iteratedFDeriv_comp_add_left] at hcomp
  simpa [a, inr, restrict, Function.comp_def] using hcomp

private abbrev CompactJetRestrictions (K : Compacts W) (n : ℕ) :=
  ∀ i : Fin (n + 1), C(K, W [×i.val]→L[ℝ] F)

instance (K : Compacts W) (n : ℕ) : NormedAddCommGroup (compactTestJetSpace (F := F) K n) := by
  let : AddCommGroup (CompactTestJetCoordinates W F n) := Pi.addCommGroup
  let p := compactTestJetSpace (F := F) K n
  let : AddCommGroup p := Submodule.addCommGroup p
  exact NormedAddCommGroup.induced p (CompactTestJetCoordinates W F n) p.subtype.toAddMonoidHom
    Subtype.val_injective

instance (K : Compacts W) (n : ℕ) : NormedSpace ℂ (compactTestJetSpace (F := F) K n) where
  toModule := (compactTestJetSpace K n).module
  norm_smul_le c j := norm_smul_le c j.val

variable [IsScalarTower ℝ ℂ F]

instance (K : Compacts W) (n : ℕ) : NormedSpace ℝ (compactTestJetSpace (F := F) K n) where
  norm_smul_le c j := norm_smul_le c j.val

private def compactTestJetRestrict (K : Compacts W) (n : ℕ) [CompactSpace K] :
    compactTestJetSpace (F := F) K n →ₗᵢ[ℝ] CompactJetRestrictions (F := F) K n where
  toFun j i := (j.val i).toContinuousMap.restrict K
  map_add' j l := funext fun i => ContinuousMap.ext fun y => rfl
  map_smul' c j := funext fun i => ContinuousMap.ext fun y => by
    change (↑(c • j) : CompactTestJetCoordinates W F n) i y = c • j.val i y
    rw [Submodule.coe_smul_of_tower]
    rfl
  norm_map' j := by
    change ‖fun i => (j.val i).toContinuousMap.restrict (K : Set W)‖ = ‖j.val‖
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      intro i
      apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
      intro y
      exact (BoundedContinuousFunction.norm_coe_le_norm (j.val i) y).trans
        (norm_le_pi_norm j.val i)
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      intro i
      apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
      intro y
      by_cases hy : y ∈ (K : Set W)
      · exact (ContinuousMap.norm_coe_le_norm ((j.val i).toContinuousMap.restrict K) ⟨y, hy⟩).trans
          (norm_le_pi_norm (fun k => (j.val k).toContinuousMap.restrict K) i)
      · obtain ⟨φ, hφ⟩ := j.property
        change compactTestJetCoordinates K n φ = j.val at hφ
        rw [← hφ]
        change ‖(compactTestJetCoordinates K n φ i : W → _) y‖ ≤ _
        rw [compactTestJetCoordinates_apply, φ.iteratedFDeriv_zero_on_compl hy, Pi.zero_apply, norm_zero]
        positivity

/-- Joint regularity of order `m + n` gives order `m` regularity in the
norm of the order `n` jets of the second-variable slices. -/
theorem contDiffOn_compactTestJetSliceFinite [CompleteSpace F] (K : Compacts W) (m n : ℕ)
    {s : Set V} (hs : IsOpen s) {f : V × W → F} (hf : ContDiffOn ℝ (m + n : ℕ) f (s ×ˢ univ))
    (hK : ∀ x ∈ s, EqOn (fun y => f (x, y)) 0 (K : Set W)ᶜ) :
    ContDiffOn ℝ m (compactTestJetSliceFinite K n
      (hf.of_le (by exact_mod_cast Nat.le_add_left n m)) hK) s := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp K.isCompact
  let r := compactTestJetRestrict (F := F) K n
  let J := compactTestJetSliceFinite K n (hf.of_le (by exact_mod_cast Nat.le_add_left n m)) hK
  have hComplete : CompleteSpace (compactTestJetSpace (F := F) K n) :=
    (isClosed_compactTestJetSpace (F := F) K n).isComplete.completeSpace_coe
  have hrestr : ContDiffOn ℝ m (fun x => r (J x)) s := by
    apply contDiffOn_pi.mpr
    intro i
    let g (p : V × W) := iteratedFDeriv ℝ i.val (fun y => f (p.1, y)) p.2
    have hg : ContDiffOn ℝ m g (s ×ˢ univ) :=
      contDiffOn_iteratedFDeriv_slice_right hs hf i.val (by
        exact_mod_cast Nat.add_le_add_left (Nat.le_of_lt_succ i.isLt) m)
    apply (contDiffOn_compactSlice m hs isOpen_univ (subset_univ (K : Set W)) hg).congr
    intro x hx
    refine ContinuousMap.ext fun y => ?_
    rw [compactSlice_apply (subset_univ (K : Set W)) hg.continuousOn hx]
    simp only [J, compactTestJetSliceFinite, dite_eq_left hx]
    change (compactTestJetCoordinates K n _ i : W → _) y = _
    rw [compactTestJetCoordinates_apply]
    rfl
  -- The closed submodule smoothness lemma uses one universe for both spaces.
  let e : ULift.{max v w} V ≃ₗᵢ[ℝ] V := LinearIsometryEquiv.ulift ℝ V
  let B := ULift.{u} (CompactJetRestrictions (F := F) K n)
  let : NormedAddCommGroup B := ULift.normedAddCommGroup
  let : NormedSpace ℝ B := ULift.normedSpace
  let b : B ≃ₗᵢ[ℝ] CompactJetRestrictions (F := F) K n := LinearIsometryEquiv.ulift ℝ _
  let rLift := b.symm.toLinearIsometry.comp r
  let p := rLift.toLinearMap.range
  have hp : IsClosed (p : Set B) := by
    change IsClosed (range rLift)
    exact ((completeSpace_iff_isComplete_range rLift.isometry.isUniformInducing).mp hComplete).isClosed
  let : NormedSpace ℝ p :=
    { toModule := p.module
      norm_smul_le := fun c j => norm_smul_le c j.val }
  let φ (x : ULift.{max v w} V) : p := rLift.equivRange (J (e x))
  have hφ : ContDiffOn ℝ m φ (e ⁻¹' s) := by
    apply contDiffOn_nat_of_closedSubmodule (F := B) (p := p) (f := φ) hp (hs.preimage e.continuous)
    change ContDiffOn ℝ m (⇑b.symm ∘ (fun x => r (J x)) ∘ ⇑e) _
    exact b.symm.contDiff.comp_contDiffOn (hrestr.comp e.contDiff.contDiffOn (mapsTo_preimage _ _))
  have hLift := rLift.equivRange.symm.contDiff.comp_contDiffOn hφ
  have hMaps : MapsTo e.symm s (e ⁻¹' s) := fun x hx => by simpa using hx
  simpa only [Function.comp_def, φ, LinearIsometryEquiv.symm_apply_apply,
    LinearIsometryEquiv.apply_symm_apply, J] using hLift.comp e.symm.contDiff.contDiffOn hMaps

/-- A jointly smooth amplitude with fixed compact support in the second variable
is smooth as a family of finite jets of the second-variable slices. -/
theorem contDiffOn_compactTestJetSlice [CompleteSpace F] (K : Compacts W) (n : ℕ)
    {s : Set V} (hs : IsOpen s) {f : V × W → F} (hf : ContDiffOn ℝ ∞ f (s ×ˢ univ))
    (hK : ∀ x ∈ s, EqOn (fun y => f (x, y)) 0 (K : Set W)ᶜ) :
    ContDiffOn ℝ ∞ (compactTestJetSlice K n hf hK) s :=
  contDiffOn_infty.mpr fun m => contDiffOn_compactTestJetSliceFinite K m n hs
    (hf.of_le (by simp)) hK

end Langlands.Analysis
