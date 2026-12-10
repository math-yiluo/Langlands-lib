import Langlands.Cohomology.CompactNeighborhoodCohomology
import Mathlib.Topology.Order.Compact

/-! # Cohomological induction on compact boxes

The real-coordinate induction in Cartan's compact box argument combines
finite generation near boxes with vanishing of positive cohomology.
-/

open CategoryTheory Set TopologicalSpace

namespace Langlands.Cohomology.OpenMayerVietoris

universe u v

variable {ι : Type u} [DecidableEq ι]

/-- A slice of a box is obtained by replacing the bounds on that coordinate. -/
theorem preimage_box_slice {X : Type u} (e : X → ι → ℝ)
    {a b : ι → ℝ} {i : ι} {l r : ℝ} (hal : a i ≤ l) (hrb : r ≤ b i) :
    e ⁻¹' Icc a b ∩ (fun x => e x i) ⁻¹' Icc l r =
      e ⁻¹' Icc (Function.update a i l) (Function.update b i r) := by
  ext x
  change (a ≤ e x ∧ e x ≤ b) ∧ (l ≤ e x i ∧ e x i ≤ r) ↔
    Function.update a i l ≤ e x ∧ e x ≤ Function.update b i r
  constructor
  · intro ⟨⟨ha, hb⟩, hl, hr⟩
    refine ⟨fun j => ?_, fun j => ?_⟩
    · by_cases h : j = i
      · subst j
        simpa using hl
      · simpa [Function.update_of_ne h] using ha j
    · by_cases h : j = i
      · subst j
        simpa using hr
      · simpa [Function.update_of_ne h] using hb j
  · intro ⟨hl, hr⟩
    have hli : l ≤ e x i := by simpa using hl i
    have hri : e x i ≤ r := by simpa using hr i
    refine ⟨⟨fun j => ?_, fun j => ?_⟩, hli, hri⟩
    · by_cases h : j = i
      · subst j
        exact hal.trans hli
      · simpa [Function.update_of_ne h] using hl j
    · by_cases h : j = i
      · subst j
        exact hri.trans hrb
      · simpa [Function.update_of_ne h] using hr j

/-- Simultaneous box induction for a neighborhood property and positive-degree
vanishing for a family of sheaves. Gluing the property uses degree-one vanishing
near the shared face for every member defined there. Splitting degree-zero
overlap classes also uses the property on the box. -/
theorem neighborhoodProperty_and_vanishing_on_boxes [Fintype ι]
    {S : Type v} {X : S → TopCat.{u}} [∀ σ, T2Space (X σ)] [∀ σ, NormalSpace (X σ)]
    {R : Type u} [CommRing R] {F : ∀ σ, TopCat.Sheaf (ModuleCat.{u} R) (X σ)}
    (I : ∀ σ, InjectiveResolution (F σ))
    (e : ∀ σ, X σ → ι → ℝ) (he : ∀ σ, Topology.IsEmbedding (e σ))
    (P : ∀ σ, Set (X σ) → Prop)
    (hpoint : ∀ σ (x : X σ), P σ {x})
    (hopen : ∀ σ K, P σ K → ∃ U : Opens (X σ), K ⊆ (U : Set (X σ)) ∧
      ∀ L ⊆ (U : Set (X σ)), P σ L)
    (hglue : ∀ σ (a b : ι → ℝ), a ≤ b → Icc a b ⊆ range (e σ) → ∀ i : ι,
      let K := e σ ⁻¹' Icc a b
      let f := fun x => e σ x i
      ∀ l t r, a i ≤ l → l ≤ t → t ≤ r → r ≤ b i →
        (∀ τ, let B := Icc (Function.update a i t) (Function.update b i t)
          B ⊆ range (e τ) → CohomologyVanishesNear (I τ) 1 (e τ ⁻¹' B)) →
        P σ (K ∩ f ⁻¹' Icc l t) → P σ (K ∩ f ⁻¹' Icc t r) →
        P σ (K ∩ f ⁻¹' Icc l r))
    (hsplit : ∀ σ (a b : ι → ℝ), a ≤ b → Icc a b ⊆ range (e σ) → ∀ i : ι,
      let K := e σ ⁻¹' Icc a b
      let f := fun x => e σ x i
      P σ K → ∀ l t r, a i ≤ l → l ≤ t → t ≤ r → r ≤ b i →
        (∀ τ, let B := Icc (Function.update a i t) (Function.update b i t)
          B ⊆ range (e τ) → CohomologyVanishesNear (I τ) 1 (e τ ⁻¹' B)) →
        CohomologySplitsNear (I σ) 0 (K ∩ f ⁻¹' Icc l t) (K ∩ f ⁻¹' Icc t r))
    (σ : S) {a b : ι → ℝ} (hab : a ≤ b) (hbox : Icc a b ⊆ range (e σ)) :
    P σ (e σ ⁻¹' Icc a b) ∧
      ∀ q : ℕ, CohomologyVanishesNear (I σ) (q + 1) (e σ ⁻¹' Icc a b) := by
  suffices aux : ∀ (s : Finset ι) (a b : ι → ℝ), a ≤ b → (∀ j ∉ s, a j = b j) →
      ∀ σ, Icc a b ⊆ range (e σ) → P σ (e σ ⁻¹' Icc a b) ∧
        ∀ q : ℕ, CohomologyVanishesNear (I σ) (q + 1) (e σ ⁻¹' Icc a b) by
    exact aux Finset.univ a b hab (fun j hj => (hj (Finset.mem_univ j)).elim) σ hbox
  intro s
  induction s using Finset.induction_on with
  | empty =>
      intro a b hab hsame σ hbox
      have heq : a = b := funext (fun j => hsame j (Finset.notMem_empty j))
      subst b
      rw [Icc_self] at hbox ⊢
      obtain ⟨x, hx⟩ := hbox (mem_singleton a)
      have hsingle : e σ ⁻¹' {a} = {x} := by
        ext y
        simp only [mem_preimage, mem_singleton_iff, ← hx, (he σ).injective.eq_iff]
      rw [hsingle]
      exact ⟨hpoint σ x, fun q => cohomologyVanishesNear_singleton (I σ) q x⟩
  | @insert i s hi ih =>
      intro a b hab hsame σ hbox
      let K := e σ ⁻¹' Icc a b
      let f : X σ → ℝ := fun x => e σ x i
      have hK : IsCompact K := (he σ).isInducing.isCompact_preimage' isCompact_Icc hbox
      have hf : Continuous f := (continuous_apply i).comp (he σ).continuous
      have hfaceAll : ∀ t ∈ Icc (a i) (b i), ∀ τ,
          let B := Icc (Function.update a i t) (Function.update b i t)
          B ⊆ range (e τ) → P τ (e τ ⁻¹' B) ∧
            ∀ q : ℕ, CohomologyVanishesNear (I τ) (q + 1) (e τ ⁻¹' B) := by
        intro t _ τ
        dsimp only
        intro hB
        have hupdate : Function.update a i t ≤ Function.update b i t := by
          intro j
          by_cases hj : j = i
          · subst j
            simp
          · simpa [Function.update_of_ne hj] using hab j
        refine ih _ _ hupdate ?_ τ hB
        intro j hj
        by_cases hji : j = i
        · subst j
          simp
        · simpa [Function.update_of_ne hji] using
            hsame j (by simp [Finset.mem_insert, hji, hj])
      have hface : ∀ t ∈ Icc (a i) (b i), P σ (K ∩ f ⁻¹' {t}) ∧
          ∀ q : ℕ, CohomologyVanishesNear (I σ) (q + 1) (K ∩ f ⁻¹' {t}) := by
        intro t ht
        have hsub : Icc (Function.update a i t) (Function.update b i t) ⊆ Icc a b := by
          intro z hz
          refine ⟨fun j => ?_, fun j => ?_⟩
          · by_cases hj : j = i
            · subst j
              exact ht.1.trans (by simpa using hz.1 i)
            · simpa [Function.update_of_ne hj] using hz.1 j
          · by_cases hj : j = i
            · subst j
              exact (show z i ≤ t by simpa using hz.2 i).trans ht.2
            · simpa [Function.update_of_ne hj] using hz.2 j
        rw [← Icc_self t, preimage_box_slice (e σ) ht.1 ht.2]
        exact hfaceAll t ht σ (hsub.trans hbox)
      have hwhole : K ∩ f ⁻¹' Icc (a i) (b i) = K :=
        inter_eq_left.mpr fun _ hx => ⟨hx.1 i, hx.2 i⟩
      have hP : P σ K := by
        rw [← hwhole]
        apply Langlands.Topology.interval_of_local_and_adjacent
          (P := fun l r => P σ (K ∩ f ⁻¹' Icc l r)) (hab i)
        · intro t ht
          obtain ⟨U, hU, hPU⟩ := hopen σ _ (hface t ht).1
          obtain ⟨u, v, hu, hv, hUV⟩ :=
            Langlands.Topology.exists_interval_slice_subset hK U.isOpen hf hU
          exact ⟨u, v, hu, hv, fun l r _ _ _ hl hr => hPU _ (fun x hx =>
            hUV ⟨hx.1, Icc_subset_Icc hl hr hx.2⟩)⟩
        · intro l t r hl hlt htr hr
          exact hglue σ a b hab hbox i l t r hl hlt htr hr
            (fun τ hτ => (hfaceAll t ⟨hl.trans hlt, htr.trans hr⟩ τ hτ).2 0)
      refine ⟨hP, fun q => ?_⟩
      change CohomologyVanishesNear (I σ) (q + 1) K
      rw [← hwhole]
      cases q with
      | zero =>
          apply cohomologyVanishesNear_interval_of_splitting (I σ) 0 hK hf (hab i)
            (fun t ht => (hface t ht).2 0)
          intro l t r hl hlt htr hr
          exact hsplit σ a b hab hbox i hP l t r hl hlt htr hr
            (fun τ hτ => (hfaceAll t ⟨hl.trans hlt, htr.trans hr⟩ τ hτ).2 0)
      | succ q =>
          exact cohomologyVanishesNear_interval_of_levels (I σ) (q + 1) hK hf (hab i)
            (fun t ht => (hface t ht).2 q) (fun t ht => (hface t ht).2 (q + 1))

end Langlands.Cohomology.OpenMayerVietoris
