import Langlands.Stabilization.Descent.TamagawaUnramified

/-! # The unramified integral cokernel has volume one -/

noncomputable section

open CategoryTheory MeasureTheory Langlands.ProfiniteCohomology
open scoped ENNReal

namespace Langlands.Stabilization.Descent

namespace Tamagawa

private theorem quotient_cokernel {k X Y Z : Type*} [CommRing k]
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]
    (g : X →ₗ[k] Y) (d : Y →ₗ[k] Z) (h : g.range = d.ker) (hs : Function.Surjective d)
    (N : Submodule k X) :
    let q := N.mapQ (N.map g) g (fun _ hx => Submodule.mem_map_of_mem hx)
    ∃ j : ((Y ⧸ N.map g) ⧸ q.range) ≃ₗ[k] Z, ∀ y : Y,
      j (Submodule.Quotient.mk (Submodule.Quotient.mk y)) = d y := by
  intro q
  have hle : N.map g ≤ d.ker := by
    rw [← h]
    rintro _ ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩
  let f := (N.map g).liftQ d hle
  have he : q.range = f.ker := by
    unfold q f
    rw [Submodule.range_mapQ, Submodule.ker_liftQ, h]
  let l := q.range.liftQ f he.le
  have hb : Function.Bijective l := by
    refine ⟨LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' _ _ he), ?_⟩
    intro z
    obtain ⟨y, rfl⟩ := hs z
    exact ⟨Submodule.Quotient.mk (Submodule.Quotient.mk y), rfl⟩
  exact ⟨LinearEquiv.ofBijective l hb, fun _ => rfl⟩

private theorem injection_volume {X M : Type*} [MeasurableSpace M] [MeasurableSingletonClass M]
    (μ : Measure M) (loc : X → M) (h : Function.Injective loc)
    (n : ℕ) (hn : n ≠ 0) (hcard : Nat.card X = n) (hm : ∀ x, μ {loc x} = (n : ℝ≥0∞)⁻¹) :
    μ (Set.range loc) = 1 := by
  classical
  have : Finite X := Nat.finite_of_card_ne_zero (hcard.trans_ne hn)
  let _ := Fintype.ofFinite X
  let s := Finset.univ.image loc
  have hr : Set.range loc = (s : Set M) := by simp [s]
  have hs : s.card = n := by
    rw [Finset.card_image_of_injective _ h, Finset.card_univ, ← Nat.card_eq_fintype_card, hcard]
  rw [hr, ← sum_measure_singleton]
  calc
    _ = ∑ _x ∈ s, (n : ℝ≥0∞)⁻¹ := by
      refine Finset.sum_congr rfl ?_
      intro x hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
      exact hm y
    _ = 1 := by
      rw [Finset.sum_const, hs, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (by exact_mod_cast hn) (ENNReal.natCast_ne_top _)

universe u

variable {k Γ : Type u} [CommRing k] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]

private theorem map_bijective {X Y : Rep.{u} k Γ} [IsSmoothRep X] [IsSmoothRep Y]
    (e : X ≅ Y) : Function.Bijective (ProfiniteCohomology.map (.id Γ) e.hom 1).hom := by
  let i : cohomology X 1 ≅ cohomology Y 1 :=
    { hom := ProfiniteCohomology.map (.id Γ) e.hom 1
      inv := ProfiniteCohomology.map (.id Γ) e.inv 1
      hom_inv_id := by rw [← map_id_comp, e.hom_inv_id, ProfiniteCohomology.map_id]
      inv_hom_id := by rw [← map_id_comp, e.inv_hom_id, ProfiniteCohomology.map_id] }
  exact i.toLinearEquiv.bijective

private theorem component_bijective {B : ShortComplex (Rep.{u} k Γ)}
    [IsSmoothRep B.X₁] [IsSmoothRep B.X₂] [IsSmoothRep B.X₃]
    (hB : B.ShortExact) [Subsingleton (cohomology B.X₁ 1)] [Subsingleton (cohomology B.X₁ 2)] :
    Function.Bijective (ProfiniteCohomology.map (.id Γ) B.g 1).hom := by
  constructor
  · apply (ModuleCat.mono_iff_injective _).mp
    apply (cohomology_exact₂ hB 1).mono_g
    ext x
    rw [Subsingleton.elim x 0, map_zero, map_zero]
  · apply (ModuleCat.epi_iff_surjective _).mp
    apply (cohomology_exact₃ hB 1 2 rfl).epi_f
    ext x
    exact Subsingleton.elim _ _

end Tamagawa

open Tamagawa

/-- The integral subgroup calculation of VII.7.12(1)–(2). -/
theorem tamagawaUnramified : TamagawaUnramifiedStatement := by
  intro k Γ _ _ _ _ _ σ hσ A B _ _ _ _ _ _ _ hA hB e _ _ _ N
  have hs : Function.Surjective (δ hA 0 1 rfl).hom := by
    apply (ModuleCat.epi_iff_surjective _).mp
    apply (cohomology_exact₁ hA 0 1 rfl).epi_f
    ext x
    exact Subsingleton.elim _ _
  obtain ⟨j, hj⟩ := quotient_cokernel (ProfiniteCohomology.map (.id Γ) A.g 0).hom
    (δ hA 0 1 rfl).hom ((ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp
      (cohomology_exact₃ hA 0 1 rfl)) hs N
  have hb : Function.Bijective (ProfiniteCohomology.map (.id Γ) (e.hom ≫ B.g) 1).hom := by
    erw [map_id_comp e.hom B.g 1]
    exact (component_bijective hB).comp (map_bijective e)
  let l := LinearEquiv.ofBijective _ hb
  have hc : Nat.card (integralCoker A N) = Nat.card B.X₃.ρ.invariants :=
    (Nat.card_congr (j.trans l).toEquiv).trans (card_cohomology_one_eq_card_invariants hσ B.X₃)
  refine ⟨⟨j.trans l, fun y => congrArg l (hj y)⟩, hc, ?_⟩
  intro M _ _ μ loc h hm
  exact injection_volume μ loc h _ Nat.card_pos.ne' hc hm

end Langlands.Stabilization.Descent
