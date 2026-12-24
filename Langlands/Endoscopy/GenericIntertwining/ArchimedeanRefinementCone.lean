import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWeylHolomorphic
import Langlands.Representation.RealReductive.ParabolicRefinementRho
import Langlands.Representation.RealReductive.IwasawaHeightFlow

/-! # Simultaneous convergence chambers for a parabolic and its refinement -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive.ParabolicPair

open Filter Set

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  (P : ParabolicPair R) (Q : ParabolicPair P.zeroLevi)

/-- Restriction of a refined weight to the inner split part. -/
def refinementInnerRoot (α : Module.Dual ℝ (P.refinement Q).splitPart) : Module.Dual ℝ Q.splitPart :=
  α.comp ((P.refinementSplitEquiv Q).toLinearMap.comp (LinearMap.inl ℝ _ _))

/-- Restriction of a refined weight to the outer split part. -/
def refinementOuterRoot (α : Module.Dual ℝ (P.refinement Q).splitPart) : Module.Dual ℝ P.splitPart :=
  α.comp ((P.refinementSplitEquiv Q).toLinearMap.comp (LinearMap.inr ℝ _ _))

private theorem refinement_orthogonal (X : Q.splitPart) (Y : P.splitPart) :
    traceForm (X : 𝔸) (Y : 𝔸) = 0 := by
  obtain ⟨hX, h⟩ := P.mem_zeroLevi_lieAlgebra.mp (Q.splitPart_le X.property)
  exact ((P.mem_zeroLeviLieAlgebra _).mp h Y Y.property).2

variable {α : Module.Dual ℝ (P.refinement Q).splitPart}

theorem refinement_traceDual {X : Q.splitPart} {Y : P.splitPart}
    (h : (P.refinement Q).IsTraceDual α (P.refinementSplitEquiv Q (X, Y))) :
    Q.IsTraceDual (P.refinementInnerRoot Q α) X ∧ P.IsTraceDual (P.refinementOuterRoot Q α) Y := by
  constructor
  · intro Z
    have e := h (P.refinementSplitEquiv Q (Z, 0))
    rw [P.coe_refinementSplitEquiv, P.coe_refinementSplitEquiv, Submodule.coe_zero,
      add_zero, traceForm_add_left, traceForm_comm (Y : 𝔸), P.refinement_orthogonal Q, add_zero] at e
    exact e
  · intro Z
    have e := h (P.refinementSplitEquiv Q (0, Z))
    rw [P.coe_refinementSplitEquiv, P.coe_refinementSplitEquiv, Submodule.coe_zero,
      zero_add, traceForm_add_left, P.refinement_orthogonal Q, zero_add] at e
    exact e

/-- Positive refined roots either restrict to a positive outer root or vanish
on the outer part and restrict to a positive inner root. -/
theorem positiveRoot_refinement_cases (hα : α ∈ (P.refinement Q).positiveRoots) :
    P.refinementOuterRoot Q α ∈ P.positiveRoots ∨
    P.refinementOuterRoot Q α = 0 ∧ P.refinementInnerRoot Q α ∈ Q.positiveRoots := by
  obtain ⟨T, hT, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα.1.2
  obtain ⟨hTg, hTa⟩ := (P.refinement Q).mem_rootSpace.mp hT
  have hTout : T ∈ P.rootSpace (P.refinementOuterRoot Q α) := by
    refine P.mem_rootSpace.mpr ⟨hTg, fun Y => ?_⟩
    change _ = α (P.refinementSplitEquiv Q (0, Y)) • T
    simpa only [P.coe_refinementSplitEquiv, Submodule.coe_zero, zero_add] using
      hTa (P.refinementSplitEquiv Q (0, Y))
  have hnon : P.rootSpace (P.refinementOuterRoot Q α) ≠ ⊥ :=
    (P.rootSpace (P.refinementOuterRoot Q α)).ne_bot_iff.mpr ⟨T, hTout, hne⟩
  rcases (P.pos_regularElement_refinement_iff Q hα.1.2).mp hα.2 with h | ⟨h, h'⟩
  · change 0 < P.refinementOuterRoot Q α P.regularElement at h
    exact Or.inl ⟨⟨fun e => by rw [e, LinearMap.zero_apply] at h; exact lt_irrefl _ h, hnon⟩, h⟩
  · have hz : P.refinementOuterRoot Q α = 0 := by
      by_contra hn
      exact P.isRoot_apply_regularElement_ne_zero ⟨hn, hnon⟩ h
    have hTm : T ∈ P.zeroLevi.lieAlgebra := by
      refine P.mem_zeroLevi_lieAlgebra.mpr ⟨hTg, (P.mem_zeroLeviLieAlgebra _).mpr fun Y hY => ?_⟩
      have he := (P.mem_rootSpace.mp hTout).2 ⟨Y, hY⟩
      rw [hz, LinearMap.zero_apply, zero_smul, sub_eq_zero] at he
      refine ⟨he.symm, ?_⟩
      simpa only [P.coe_refinementSplitEquiv, Submodule.coe_zero, zero_add] using
        (P.refinement Q).traceForm_eq_zero_of_mem_rootSpace' hα.1.1 hT
          (P.refinementSplitEquiv Q (0, ⟨Y, hY⟩))
    have hTin : T ∈ Q.rootSpace (P.refinementInnerRoot Q α) := by
      refine Q.mem_rootSpace.mpr ⟨hTm, fun X => ?_⟩
      change _ = α (P.refinementSplitEquiv Q (X, 0)) • T
      simpa only [P.coe_refinementSplitEquiv, Submodule.coe_zero, add_zero] using
        hTa (P.refinementSplitEquiv Q (X, 0))
    change 0 < P.refinementInnerRoot Q α Q.regularElement at h'
    refine Or.inr ⟨hz, ⟨?_, (Q.rootSpace (P.refinementInnerRoot Q α)).ne_bot_iff.mpr ⟨T, hTin, hne⟩⟩, h'⟩
    intro e
    rw [e, LinearMap.zero_apply] at h'
    exact lt_irrefl _ h'

/-- With the inner exponent fixed in the translated cone, a sufficiently
deep outer cone maps entirely into the translated refined cone. -/
theorem eventually_refinement_positive {d : ℝ} {x : Q.ComplexDual}
    (hx : x ∈ Q.positiveConeTranslate d) :
    ∀ᶠ b : ℝ in atTop, ∀ y ∈ P.positiveConeTranslate b,
      P.parabolicRefinementParameter Q x y ∈ (P.refinement Q).positiveConeTranslate d := by
  have hev : ∀ᶠ b : ℝ in atTop, ∀ α ∈ (P.refinement Q).positiveRoots,
      ∀ H, (P.refinement Q).IsTraceDual α H → ∀ y ∈ P.positiveConeTranslate b,
        d < (P.parabolicRefinementParameter Q x y H).re := by
    refine (eventually_all_finite (P.refinement Q).positiveRoots_finite).mpr fun α hα => ?_
    obtain ⟨D, hD⟩ := (P.refinement Q).exists_isTraceDual_of_linearForm α
    obtain ⟨⟨X, Y⟩, rfl⟩ := (P.refinementSplitEquiv Q).surjective D
    obtain ⟨hX, hY⟩ := P.refinement_traceDual Q hD
    filter_upwards [eventually_ge_atTop (d - (x X).re)] with b hb H hH y hy
    rw [hH.unique hD, P.parabolicRefinementParameter_apply, Complex.add_re]
    rcases P.positiveRoot_refinement_cases Q hα with ho | ⟨h0, hi⟩
    · exact sub_lt_iff_lt_add'.mp (hb.trans_lt (hy _ ho Y hY))
    · have e : Y = 0 := hY.unique (by
        intro Z
        rw [h0, LinearMap.zero_apply, Submodule.coe_zero, traceForm_zero_left])
      rw [e, map_zero, Complex.zero_re, add_zero]
      exact hx _ hi X hX
  exact hev.mono fun _ hb y hy α hα H hH => hb α hα H hH y hy

/-- A common convergence point for the inner and full Jacquet integrals,
with a uniform lower bound for all outer parameters in the indicated cone. -/
theorem exists_refinement_positive (c d : ℝ) :
    ∃ x ∈ Q.positiveConeTranslate c, ∃ b : ℝ, ∀ y ∈ P.positiveConeTranslate b,
      P.parabolicRefinementParameter Q x y ∈ (P.refinement Q).positiveConeTranslate d := by
  obtain ⟨x, hx⟩ := Q.nonempty_positiveConeTranslate (max c d)
  refine ⟨x, fun α hα H hH => (le_max_left _ _).trans_lt (hx α hα H hH), ?_⟩
  exact (P.eventually_refinement_positive Q (x := x)
    (fun α hα H hH => (le_max_right _ _).trans_lt (hx α hα H hH))).exists

end Langlands.RealReductive.ParabolicPair
