import Langlands.Representation.RealReductive.CompactCartanQuotientRootBasis
import Langlands.Representation.RealReductive.CompactCartanKCasimirValue

/-! # Lifting the compact quotient basis to root vectors -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.Algebra.HarishChandra Langlands.RealReductive.Zuckerman Module LieModule

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} (ht : R.IsCompactCartan 𝔱)
  {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} (hd : R.IsPositiveSystem 𝔱 Δ)

local notation "K" => R.kAlgebra
local notation "W" => 𝔱 →ₗ[ℝ] ℂ
local notation "t" => R.complexCartanInK ht
local notation "C" => R.compactPositiveRootsFinset ht hd

/-- A quotient weight basis with compact root vectors as chosen lifts. -/
structure CompactRootLifts (ht : R.IsCompactCartan 𝔱) (Δ : Set W) where
  n : ℕ
  a : Fin n → K
  b : Basis (Fin n) ℂ (K ⧸ (R.complexCartanInK ht).toSubmodule)
  mkQ : ∀ i, (R.complexCartanInK ht).toSubmodule.mkQ (a i) = b i
  β : Fin n → W
  inj : Function.Injective β
  compact : ∀ i, R.IsCompactRoot 𝔱 (β i)
  root : ∀ i, ((a i : K) : R.complexLieAlgebra) ∈ R.cartanRootSpace 𝔱 (β i)
  cover : ∀ γ ∈ R.compactPositiveRoots Δ, ∃ i, β i = γ
  weight : ∀ i (Y : R.complexCartanInK ht),
    quotientAd _ Y (b i) = R.compactWeightEquiv ht (β i) Y • b i

set_option maxHeartbeats 600000 in
include hd in
theorem nonempty_compactRootLifts : Nonempty (R.CompactRootLifts ht Δ) := by
  classical
  obtain ⟨X₀, hX, heq⟩ := hd
  let e := R.complexCartanInKEquiv ht
  have hab : IsLieAbelian t :=
    (lie_abelian_iff_equiv_lie_abelian e).mp (R.isLieAbelian_complexCartan ht.1)
  obtain ⟨B, β, hw, hb, hpos, hcov⟩ := R.exists_sortedWeightBasis_kAlgebra ht X₀ hX heq
  have he (i : Fin B.n) : B.w i = R.compactWeightEquiv ht (β i) := by
    funext Y
    obtain ⟨Z, rfl⟩ := e.surjective Y
    exact (hw i Z).trans (R.compactWeightEquiv_apply ht (β i) Z).symm
  let I := {i // B.w i ≠ 0}
  let σ : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  refine ⟨⟨_, fun i => B.b (σ.symm i).val, (quotientRootBasis B hab).reindex σ,
    ?_, fun i => β (σ.symm i).val, ?_, ?_, fun i => hb _, ?_, ?_⟩⟩
  · intro i
    rw [Basis.reindex_apply, quotientRootBasis_apply]
  · intro i j hij
    apply σ.symm.injective
    apply Subtype.ext
    change β (σ.symm i).val = β (σ.symm j).val at hij
    exact B.line _ _ (σ.symm i).property (by rw [he, he, hij])
  · intro j
    let i := σ.symm j
    have hn : β i.val ≠ 0 := by
      intro h
      apply i.property
      rw [he, h, map_zero]
      rfl
    exact (R.isCompactRoot_iff_mem_kAlgebra_of_rootVector ht hn (hb i.val)
      (fun h => B.b.ne_zero i.val (Subtype.ext h))).mpr (B.b i.val).property
  · intro γ hγ
    obtain ⟨i, rfl⟩ := hcov γ hγ
    have hi : B.w i ≠ 0 := by
      intro h
      have := (hpos i).mpr hγ
      simp [realWeight, h] at this
    exact ⟨σ ⟨i, hi⟩, by simp⟩
  · intro i Y
    rw [Basis.reindex_apply, quotientRootBasis_lie, he]

variable (D : R.CompactRootLifts ht Δ)

theorem CompactRootLifts.ne_zero (i : Fin D.n) : ((D.a i : K) : R.complexLieAlgebra) ≠ 0 := by
  intro h
  apply D.b.ne_zero i
  rw [← D.mkQ, show D.a i = 0 from Subtype.ext h, map_zero]

theorem CompactRootLifts.card_le : D.n ≤ (C).card + (C).card := by
  classical
  have hsub : Finset.univ.image D.β ⊆ C ∪ (C).image Neg.neg := by
    intro γ hγ
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hγ
    have hc := D.compact i
    rcases R.mem_or_neg_mem_of_isPositiveSystem ht hd hc.1 with h | h
    · exact Finset.mem_union_left _ ((R.mem_compactPositiveRootsFinset ht hd).mpr ⟨h, hc⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨-D.β i,
        (R.mem_compactPositiveRootsFinset ht hd).mpr
          ⟨h, (R.isCompactRoot_neg_iff ht _).mpr hc⟩, neg_neg _⟩)
  have he := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  simpa only [Finset.card_image_of_injective _ D.inj, Finset.card_univ, Fintype.card_fin,
    Finset.card_image_of_injective _ neg_injective] using he

/-- Index the positive slots without repetition by an initial interval. -/
theorem CompactRootLifts.positive_slots :
    ∃ s : Fin (C).card ↪ Fin D.n, ∀ i, i ∈ Set.range s ↔ D.β i ∈ Δ := by
  classical
  let e : Fin (C).card ≃ (C) := (Fintype.equivFinOfCardEq (Fintype.card_coe (C))).symm
  choose f hf using fun j => D.cover (e j).val ((R.mem_compactPositiveRootsFinset ht hd).mp (e j).property)
  have hi : Function.Injective f := by
    intro j k h
    exact e.injective (Subtype.ext (by rw [← hf, ← hf, h]))
  refine ⟨⟨f, hi⟩, fun i => ?_⟩
  constructor
  · rintro ⟨j, rfl⟩
    change D.β (f j) ∈ Δ
    rw [hf]
    exact ((R.mem_compactPositiveRootsFinset ht hd).mp (e j).property).1
  · intro h
    let x : (C) := ⟨D.β i, (R.mem_compactPositiveRootsFinset ht hd).mpr ⟨h, D.compact i⟩⟩
    refine ⟨e.symm x, D.inj ?_⟩
    change D.β (f _) = _
    rw [hf, e.apply_symm_apply]

end Langlands.RealReductive.RealReductiveGroup
