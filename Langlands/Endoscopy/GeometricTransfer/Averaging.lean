import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Equiv.Basic

/-! # The invariant and noninvariant parts of supported distributions -/

noncomputable section
namespace Langlands.Endoscopy.GeometricTransfer

open Module

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (G : Subgroup (V ≃ₗ[ℂ] V))

/-- Stability of a space of forms under changes of identification of a pair. -/
def DualStable (W : Submodule ℂ (Dual ℂ V)) : Prop :=
  ∀ g ∈ G, ∀ δ ∈ W, δ.comp g.toLinearMap ∈ W

theorem dualStable_annihilator (N : Submodule ℂ V)
    (h : ∀ g ∈ G, ∀ x ∈ N, g x ∈ N) : DualStable G N.dualAnnihilator := by
  intro g hg δ hδ
  exact (N.mem_dualAnnihilator _).mpr fun x hx =>
    (N.mem_dualAnnihilator _).mp hδ _ (h g hg x hx)

variable [Finite G]

/-- Average on the test quotient over the finite image of the automorphisms. -/
def average : V →ₗ[ℂ] V :=
  let _ := Fintype.ofFinite G
  (Fintype.card G : ℂ)⁻¹ • ∑ g : G, g.val.toLinearMap

theorem average_fixed (g : V ≃ₗ[ℂ] V) (hg : g ∈ G) (x : V) :
    g (average G x) = average G x := by
  let _ := Fintype.ofFinite G
  simp only [average, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
  exact congrArg ((Fintype.card G : ℂ)⁻¹ • ·)
    (Equiv.sum_comp (Equiv.mulLeft (⟨g, hg⟩ : G)) (fun a : G => a.val x))

theorem average_action (g : V ≃ₗ[ℂ] V) (hg : g ∈ G) (x : V) :
    average G (g x) = average G x := by
  let _ := Fintype.ofFinite G
  simp only [average, LinearMap.smul_apply, LinearMap.sum_apply]
  exact congrArg ((Fintype.card G : ℂ)⁻¹ • ·)
    (Equiv.sum_comp (Equiv.mulRight (⟨g, hg⟩ : G)) (fun a : G => a.val x))

theorem average_eq_self {x : V} (h : ∀ g ∈ G, g x = x) : average G x = x := by
  let _ := Fintype.ofFinite G
  have hx (g : G) : g.val.toLinearMap x = x := h _ g.property
  have hc : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [average, LinearMap.smul_apply, LinearMap.sum_apply, hx, Finset.sum_const,
    Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ hc]

theorem average_idem (x : V) : average G (average G x) = average G x :=
  average_eq_self G fun g hg => average_fixed G g hg x

theorem average_commute (P : V →ₗ[ℂ] V) (h : ∀ g ∈ G, ∀ x, g (P x) = P (g x)) (x : V) :
    average G (P x) = P (average G x) := by
  let _ := Fintype.ofFinite G
  simp only [average, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
  exact congrArg ((Fintype.card G : ℂ)⁻¹ • ·)
    (Finset.sum_congr rfl fun g _ => h _ g.property x)

def residual : V →ₗ[ℂ] V := LinearMap.id - average G

theorem residual_apply (x : V) : residual G x = x - average G x := rfl

variable (W : Submodule ℂ (Dual ℂ V))

/-- Invariant forms in the specified subspace of the dual. -/
def invariant : Submodule ℂ (Dual ℂ V) := W.map (average G).dualMap

/-- Image of the complementary projection on forms. -/
def nonInvariant : Submodule ℂ (Dual ℂ V) := W.map (residual G).dualMap

theorem dual_average_mem (hs : DualStable G W) {δ : Dual ℂ V} (hδ : δ ∈ W) :
    (average G).dualMap δ ∈ W := by
  let _ := Fintype.ofFinite G
  have h : (average G).dualMap δ =
      (Fintype.card G : ℂ)⁻¹ • ∑ g : G, δ.comp g.val.toLinearMap := by
    ext x
    simp only [LinearMap.dualMap_apply, average, LinearMap.smul_apply, LinearMap.sum_apply,
      map_smul, map_sum, LinearMap.comp_apply]
  rw [h]
  exact W.smul_mem _ (W.sum_mem fun g _ => hs _ g.property _ hδ)

theorem dual_average_eq {δ : Dual ℂ V} (h : ∀ g ∈ G, ∀ x, δ (g x) = δ x) :
    (average G).dualMap δ = δ := by
  let _ := Fintype.ofFinite G
  have hx (g : G) (x : V) : δ (g.val.toLinearMap x) = δ x := h _ g.property x
  have hc : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext x
  simp only [LinearMap.dualMap_apply, average, LinearMap.smul_apply, LinearMap.sum_apply,
    map_smul, map_sum, hx, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
    inv_smul_smul₀ hc]

theorem mem_invariant (hs : DualStable G W) (δ : Dual ℂ V) :
    δ ∈ invariant G W ↔ δ ∈ W ∧ ∀ g ∈ G, ∀ x, δ (g x) = δ x := by
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    exact ⟨dual_average_mem G W hs hφ,
      fun g hg x => congrArg φ (average_action G g hg x)⟩
  · rintro ⟨hδ, h⟩
    exact ⟨δ, hδ, dual_average_eq G h⟩

theorem dual_residual_apply (δ : Dual ℂ V) :
    (residual G).dualMap δ = δ - (average G).dualMap δ := by
  ext x
  exact map_sub δ x (average G x)

theorem mem_nonInvariant (hs : DualStable G W) (δ : Dual ℂ V) :
    δ ∈ nonInvariant G W ↔ δ ∈ W ∧ ∀ x, δ (average G x) = 0 := by
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    rw [dual_residual_apply]
    refine ⟨W.sub_mem hφ (dual_average_mem G W hs hφ), fun x => ?_⟩
    rw [LinearMap.sub_apply, LinearMap.dualMap_apply, average_idem, sub_self]
  · rintro ⟨hδ, h⟩
    refine ⟨δ, hδ, ?_⟩
    ext x
    rw [dual_residual_apply, LinearMap.sub_apply, LinearMap.dualMap_apply, h, sub_zero]

theorem dual_split (hs : DualStable G W) :
    invariant G W ⊔ nonInvariant G W = W ∧ Disjoint (invariant G W) (nonInvariant G W) := by
  constructor
  · apply le_antisymm
    · exact sup_le (fun δ h => ((mem_invariant G W hs δ).mp h).1)
        (fun δ h => ((mem_nonInvariant G W hs δ).mp h).1)
    intro δ hδ
    exact Submodule.mem_sup.mpr ⟨_, ⟨δ, hδ, rfl⟩, _, ⟨δ, hδ, rfl⟩, by
      rw [dual_residual_apply, add_sub_cancel]⟩
  · apply Submodule.disjoint_def.mpr
    intro δ hi hn
    have hi' := dual_average_eq G ((mem_invariant G W hs δ).mp hi).2
    have hn' := ((mem_nonInvariant G W hs δ).mp hn).2
    exact hi'.symm.trans (LinearMap.ext hn')

theorem dualStable_nonInvariant (hs : DualStable G W) : DualStable G (nonInvariant G W) := by
  intro g hg δ hδ
  obtain ⟨hW, h⟩ := (mem_nonInvariant G W hs δ).mp hδ
  apply (mem_nonInvariant G W hs _).mpr
  refine ⟨hs g hg δ hW, fun x => ?_⟩
  exact (congrArg δ (average_fixed G g hg x)).trans (h x)

theorem unique_complement (hs : DualStable G W) {U : Submodule ℂ (Dual ℂ V)}
    (hu : DualStable G U) (hspan : invariant G W ⊔ U = W)
    (hd : Disjoint (invariant G W) U) : U = nonInvariant G W := by
  have le : U ≤ nonInvariant G W := by
    intro δ hδ
    have hW : δ ∈ W := (show U ≤ W from hspan ▸ le_sup_right) hδ
    have hz : (average G).dualMap δ = 0 :=
      Submodule.disjoint_def.mp hd _ ⟨δ, hW, rfl⟩ (dual_average_mem G U hu hδ)
    exact (mem_nonInvariant G W hs δ).mpr ⟨hW, fun x => LinearMap.congr_fun hz x⟩
  refine le_antisymm le ?_
  intro δ hδ
  have hW := ((mem_nonInvariant G W hs δ).mp hδ).1
  rw [← hspan] at hW
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hW
  have ha' : a ∈ nonInvariant G W := by
    simpa only [add_sub_cancel_right] using (nonInvariant G W).sub_mem hδ (le hb)
  rw [Submodule.disjoint_def.mp (dual_split G W hs).2 a ha ha', zero_add]
  exact hb

variable {Y : Type*} [AddCommGroup Y] [Module ℂ Y]

/-- Changing a restriction by a pair automorphism leaves its transpose unchanged
on invariant forms. -/
theorem invariant_induction (R : Y →ₗ[ℂ] V) (g : V ≃ₗ[ℂ] V) (hg : g ∈ G)
    {δ : Dual ℂ V} (hδ : δ ∈ invariant G W) :
    (g.toLinearMap.comp R).dualMap δ = R.dualMap δ := by
  obtain ⟨φ, _, rfl⟩ := hδ
  exact LinearMap.ext fun x => congrArg φ (average_action G g hg (R x))

omit [Finite G] in
theorem induction_image (hs : DualStable G W) (R : Y →ₗ[ℂ] V) (g : V ≃ₗ[ℂ] V) (hg : g ∈ G) :
    W.map (g.toLinearMap.comp R).dualMap = W.map R.dualMap := by
  apply le_antisymm
  · rintro _ ⟨δ, hδ, rfl⟩
    exact ⟨_, hs g hg δ hδ, rfl⟩
  · rintro _ ⟨δ, hδ, rfl⟩
    refine ⟨_, hs _ (G.inv_mem hg) δ hδ, ?_⟩
    ext x
    exact congrArg δ (g.symm_apply_apply (R x))

theorem nonInvariant_induction_image (hs : DualStable G W) (R : Y →ₗ[ℂ] V)
    (g : V ≃ₗ[ℂ] V) (hg : g ∈ G) :
    (nonInvariant G W).map (g.toLinearMap.comp R).dualMap =
      (nonInvariant G W).map R.dualMap :=
  induction_image G _ (dualStable_nonInvariant G W hs) R g hg

end Langlands.Endoscopy.GeometricTransfer
