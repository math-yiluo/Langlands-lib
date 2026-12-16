import Langlands.Representation.RealReductive.CayleyTangentSupport
import Langlands.Representation.RealReductive.CartanPositiveSystemExists

/-! # Adjacent positive systems at any root of a compact Cartan -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory Filter
open scoped Classical ContDiff Manifold Topology
namespace Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {b h t : LieSubalgebra ℝ R.lieAlgebra}
variable {β : t →ₗ[ℝ] ℂ}

/-- A point on the hyperplane of `β` that lies on no other root hyperplane. -/
def IsGenericCompactRootWall (R : RealReductiveGroup A G) {t : LieSubalgebra ℝ R.lieAlgebra}
    (β : t →ₗ[ℝ] ℂ) (X : t) : Prop :=
  β X = 0 ∧ ∀ γ, R.IsRoot t γ → γ ≠ β → γ ≠ -β → γ X ≠ 0

theorem exists_isGenericCompactRootWall (ht : R.IsCompactCartan t) (hβ : R.IsRoot t β) :
    ∃ X : t, R.IsGenericCompactRootWall β X := by
  let bad := {γ : t →ₗ[ℝ] ℂ | R.IsRoot t γ ∧ γ ≠ β ∧ γ ≠ -β}
  have : Finite bad := ((finite_cartanRoots ht.1).subset (show bad ⊆ _ from fun _ h => h.1)).to_subtype
  suffices ∃ X : LinearMap.ker β, ∀ γ : bad, γ.val X.val ≠ 0 by
    obtain ⟨X, hX⟩ := this
    exact ⟨X, X.property, fun γ hγ hp hn => hX ⟨γ, hγ, hp, hn⟩⟩
  by_contra! hfail
  have hcover : ⋃ γ : bad, (LinearMap.ker (γ.val.comp (LinearMap.ker β).subtype) :
      Set (LinearMap.ker β)) = Set.univ := Set.eq_univ_of_forall fun X => by
    obtain ⟨γ, he⟩ := hfail X
    exact Set.mem_iUnion.mpr ⟨γ, LinearMap.mem_ker.mpr he⟩
  obtain ⟨⟨γ, hγ, hp, hn⟩, he⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hcover
  have hker : ∀ Y : t, β Y = 0 → γ Y = 0 := fun Y hY =>
    LinearMap.congr_fun (LinearMap.ker_eq_top.mp he) ⟨Y, hY⟩
  let N := R.compactCartanCorootGenerator β
  have hN : β N = 2 * Complex.I := R.compactCartanCorootGenerator_value ht hβ
  apply (not_or.mpr ⟨hp, hn⟩)
  apply R.hasReducedCartanRoots ht.isThetaStableCartan (r := (γ N).im / 2) hβ hγ
  ext Y
  have hz := hker (Y - ((β Y).im / 2) • N) (by
    rw [map_sub, map_smul, hN]
    apply Complex.ext <;> simp [(compactCartanRootNegation R t ht β hβ).1])
  rw [map_sub, map_smul, sub_eq_zero] at hz
  rw [hz, LinearMap.smul_apply]
  apply Complex.ext <;> simp [(compactCartanRootNegation R t ht β hβ).1,
    (compactCartanRootNegation R t ht γ hγ).1]
  ring

theorem IsGenericCompactRootWall.isPositiveSystem_insert (ht : R.IsCompactCartan t)
    (hβ : R.IsRoot t β) {X : t} (hx : R.IsGenericCompactRootWall β X) :
    R.IsPositiveSystem t (insert β (R.positiveRootsOf t X)) := by
  let N := R.compactCartanCorootGenerator β
  let Y (s : ℝ) := X + s • N
  have hY : Continuous Y := by unfold Y; fun_prop
  have h0 : Y 0 = X := by simp [Y]
  have hp (s : ℝ) (hs : 0 < s) : 0 < (β (Y s)).im := by
    have hN : β N = 2 * Complex.I := R.compactCartanCorootGenerator_value ht hβ
    simp [Y, hx.1, hN, hs]
  have hsign : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ γ, R.IsCartanRoot t γ →
      (γ (Y s)).im ≠ 0 ∧ (0 < (γ (Y s)).im ↔ γ = β ∨ 0 < (γ X).im) := by
    refine (finite_cartanRoots ht.1).eventually_all.mpr ?_
    intro γ hγ
    by_cases he : γ = β
    · subst γ
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact ⟨(hp s hs).ne', iff_of_true (hp s hs) (.inl rfl)⟩
    by_cases hn : γ = -β
    · subst γ
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp only [LinearMap.neg_apply, Complex.neg_im, hx.1, Complex.zero_im, he, false_or,
        neg_zero, lt_self_iff_false, iff_false, neg_ne_zero, neg_pos]
      exact ⟨(hp s hs).ne', not_lt.mpr (hp s hs).le⟩
    have hnz : (γ X).im ≠ 0 := fun hz => hx.2 γ hγ he hn (Complex.ext
      (by simpa using (compactCartanRootNegation R t ht γ hγ).1 X) (by simpa using hz))
    have hc : Continuous (fun s => (γ (Y s)).im) :=
      Complex.continuous_im.comp (γ.continuous_of_finiteDimensional.comp hY)
    apply Eventually.filter_mono nhdsWithin_le_nhds
    rcases lt_or_gt_of_ne hnz with hlt | hgt
    · filter_upwards [hc.continuousAt.eventually (gt_mem_nhds
        (show (γ (Y 0)).im < 0 by rwa [h0]))] with s hs
      exact ⟨hs.ne, iff_of_false (not_lt.mpr hs.le) (not_or.mpr ⟨he, not_lt.mpr hlt.le⟩)⟩
    · filter_upwards [hc.continuousAt.eventually (lt_mem_nhds
        (show 0 < (γ (Y 0)).im by rwa [h0]))] with s hs
      exact ⟨hs.ne', iff_of_true hs (.inr hgt)⟩
  obtain ⟨s, hs⟩ := hsign.exists
  refine ⟨Y s, fun γ hγ hz => (hs γ hγ).1 (by rw [hz, Complex.zero_im]), ?_⟩
  ext γ
  change γ = β ∨ R.IsRoot t γ ∧ 0 < (γ X).im ↔ R.IsRoot t γ ∧ 0 < (γ (Y s)).im
  by_cases hγ : R.IsRoot t γ
  · simp only [hγ, true_and, (hs γ hγ).2]
  · simp [hγ, show γ ≠ β from fun h => hγ (h.symm ▸ hβ)]

/-- Chambers meeting along the hyperplane of the prescribed root. -/
theorem exists_adjacent_positiveSystems (ht : R.IsCompactCartan t) (hβ : R.IsRoot t β) :
    ∃ S : Finset (t →ₗ[ℝ] ℂ), β ∉ S ∧ -β ∉ S ∧
      R.IsPositiveSystem t ((insert β S : Finset _) : Set _) ∧
      R.IsPositiveSystem t ((insert (-β) S : Finset _) : Set _) := by
  obtain ⟨X, hx⟩ := exists_isGenericCompactRootWall ht hβ
  have hn : R.IsGenericCompactRootWall (-β) X :=
    ⟨by simp [hx.1], fun γ hγ ha hb => hx.2 γ hγ (by simpa using hb) ha⟩
  have hf : (R.positiveRootsOf t X).Finite := (finite_cartanRoots ht.1).subset fun _ h => h.1
  refine ⟨hf.toFinset, ?_, ?_, ?_, ?_⟩
  · simp [positiveRootsOf, hx.1]
  · simp [positiveRootsOf, hx.1]
  · rw [Finset.coe_insert, Set.Finite.coe_toFinset]
    exact hx.isPositiveSystem_insert ht hβ
  · rw [Finset.coe_insert, Set.Finite.coe_toFinset]
    exact hn.isPositiveSystem_insert ht (compactCartanRootNegation R t ht β hβ).2

end Langlands.RealReductive.RealReductiveGroup
