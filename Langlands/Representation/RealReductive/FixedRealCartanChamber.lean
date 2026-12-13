import Langlands.Representation.RealReductive.FixedRealCartanRoot
import Langlands.Representation.RealReductive.RealCartanChamberEstimate

noncomputable section

open Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Archimedean
  Langlands.Geometry.Manifold Langlands.LinearLieGroup Langlands.Algebra.LieEnvelopingEquiv
open scoped Classical ContDiff Manifold TensorProduct

set_option autoImplicit false
namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G) {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

private theorem minimal_halfspaces {T E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Finset T) (f : T → E →ₗ[ℝ] ℝ) (X : E) (hx : ∀ i ∈ s, 0 < f i X) :
    ∃ t : Finset T, t ⊆ s ∧
      (∀ y, (∀ i ∈ t, 0 ≤ f i y) → ∀ i ∈ s, 0 ≤ f i y) ∧
      ∀ i ∈ t, ∃ y, f i y = 0 ∧ ∀ j ∈ t, j ≠ i → 0 < f j y := by
  let valid := fun t : Finset T => ∀ y, (∀ i ∈ t, 0 ≤ f i y) → ∀ i ∈ s, 0 ≤ f i y
  obtain ⟨t, ht, hmin⟩ := Finset.exists_min_image (s.powerset.filter valid) Finset.card
    ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), fun _ h => h⟩⟩
  obtain ⟨hsub, hv⟩ := Finset.mem_filter.mp ht
  replace hsub := Finset.mem_powerset.mp hsub
  refine ⟨t, hsub, hv, fun i hi => ?_⟩
  have hn : ¬ valid (t.erase i) := by
    intro h
    exact (Finset.card_erase_lt_of_mem hi).not_ge (hmin _ (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hsub), h⟩))
  unfold valid at hn
  push Not at hn
  obtain ⟨z, hz, j, hj, hjz⟩ := hn
  have hzi : f i z < 0 := by
    by_contra! h
    apply hjz.not_ge
    refine hv z (fun l hl => ?_) j hj
    by_cases e : l = i
    · exact e.symm ▸ h
    exact hz _ (Finset.mem_erase.mpr ⟨e,hl⟩)
  refine ⟨f i X • z - f i z • X, ?_, ?_⟩
  · rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
  intro l hl hli
  rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  exact sub_pos.mpr ((mul_neg_of_neg_of_pos hzi (hx l (hsub hl))).trans_le
    (mul_nonneg (hx i (hsub hi)).le (hz _ (Finset.mem_erase.mpr ⟨hli, hl⟩))))

variable {R}
local notation "S" => (𝔱.toSubmodule ⊓ R.pSpace)
local notation "F" => (𝔱 →ₗ[ℝ] ℂ)

/-- The fixed real roots oriented by positivity on the specified split direction. -/
def fixedPositiveRoots (k : R.cartanSubgroup 𝔱) (X : ↥S) : Set F :=
  {α | R.IsFixedRealRoot k α ∧ 0 < R.cartanSplitRoot 𝔱 α X}

/-- A set of walls defining the cone of all fixed positive roots, with
one point in the relative interior of each facet. -/
structure IsFixedWallBasis (k : R.cartanSubgroup 𝔱) (X : ↥S) (t : Finset F) : Prop where
  positive : ∀ α ∈ t, α ∈ R.fixedPositiveRoots k X
  defines : ∀ Y : ↥S, (∀ α ∈ t, 0 ≤ R.cartanSplitRoot 𝔱 α Y) →
    ∀ β ∈ R.fixedPositiveRoots k X, 0 ≤ R.cartanSplitRoot 𝔱 β Y
  facet : ∀ α ∈ t, ∃ Y : ↥S, R.cartanSplitRoot 𝔱 α Y = 0 ∧
    ∀ β ∈ t, β ≠ α → 0 < R.cartanSplitRoot 𝔱 β Y

theorem exists_fixedWallBasis (ht : R.IsThetaStableCartan 𝔱) (k : R.cartanSubgroup 𝔱) (X : ↥S) :
    ∃ t, R.IsFixedWallBasis k X t := by
  have hf : (R.fixedPositiveRoots k X).Finite :=
    (finite_cartanRoots ht.1).subset fun _ h => h.1.1.1
  obtain ⟨t, hsub, hv, hfct⟩ := minimal_halfspaces hf.toFinset (R.cartanSplitRoot 𝔱) X
    (fun _ h => (hf.mem_toFinset.mp h).2)
  exact ⟨t, fun _ h => hf.mem_toFinset.mp (hsub h),
    fun Y hY _ h => hv Y hY _ (hf.mem_toFinset.mpr h), hfct⟩


private theorem IsFixedWallBasis.separate {k : R.cartanSubgroup 𝔱} {X : ↥S} {t : Finset F}
    (hb : R.IsFixedWallBasis k X t)
    {α β : F} (ha : α ∈ t) (hβ : β ∈ t) (hne : β ≠ α) :
    β - α ∉ R.fixedPositiveRoots k X := by
  intro h
  obtain ⟨Y, he, hp⟩ := hb.facet β hβ
  have hy : ∀ γ ∈ t, 0 ≤ R.cartanSplitRoot 𝔱 γ Y := by
    intro γ hγ
    by_cases e : γ = β
    · rw [e, he]
    exact (hp _ hγ e).le
  have hn := hb.defines Y hy (β - α) h
  have ha' := hp α ha hne.symm
  rw [cartanSplitRoot_apply, LinearMap.sub_apply, Complex.sub_re] at hn
  change 0 ≤ R.cartanSplitRoot 𝔱 β Y - R.cartanSplitRoot 𝔱 α Y at hn
  rw [he] at hn
  exact (sub_nonneg.mp hn).not_gt ha'

theorem IsFixedWallBasis.chamber {k : R.cartanSubgroup 𝔱} {X : ↥S} {t : Finset F}
    (hb : R.IsFixedWallBasis k X t)
    (ht : R.IsThetaStableCartan 𝔱)
    (hx : ∀ α, R.IsFixedRealRoot k α → R.cartanSplitRoot 𝔱 α X ≠ 0)
    (P : ∀ i : t, R.RealCartanRootTriple 𝔱 i.val) :
    R.IsRealWallChamber (fun i : t => i.val) P := by
  refine ⟨fun i => (hb.positive _ i.property).1.1, ?_, X, fun i => (hb.positive _ i.property).2⟩
  intro i j hij
  have hi := (hb.positive _ i.property).1
  have hj := (hb.positive _ j.property).1
  have hne : i.val ≠ j.val := fun e => hij (Subtype.ext e)
  unfold RealCartanRootTriple.splitNormal
  rw [map_smul, smul_eq_mul]
  apply mul_nonpos_of_nonneg_of_nonpos (by norm_num)
  change (j.val (P i).coroot).re ≤ 0
  by_contra! hpos
  have hd := hj.sub_of_pos hi ht hne.symm (P i) hpos
  have hz : R.cartanSplitRoot 𝔱 (j.val - i.val) X ≠ 0 :=
    hx _ hd
  rcases hz.lt_or_gt with h | h
  · apply hb.separate j.property i.property hne
    rw [← neg_sub j.val i.val]
    refine ⟨hd.neg ht, ?_⟩
    rw [cartanSplitRoot_apply, LinearMap.neg_apply, Complex.neg_re]
    exact neg_pos.mpr h
  · exact hb.separate i.property j.property hne.symm ⟨hd, h⟩

end Langlands.RealReductive.RealReductiveGroup
