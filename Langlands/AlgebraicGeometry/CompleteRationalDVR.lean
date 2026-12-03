import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.MvPowerSeries.Rename
import WeilConjectures.RingTheory.CompletionOfDVR
import WeilConjectures.RingTheory.PowerSeriesUniversalPropertyComplete

/-! # Power-series coordinates on a discrete valuation ring with rational residue field -/

universe u v

open IsLocalRing

noncomputable section

namespace Langlands.AlgebraicGeometry

/-- A complete discrete valuation ring with coefficient field `k` and residue field `k`
is a power-series algebra over `k`. The variable can be sent to a chosen uniformizer. -/
theorem exists_powerSeriesAlgEquiv_of_completeDVR {k : Type u} [Field k]
    (A : Type v) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    [IsAdicComplete (maximalIdeal A) A]
    (hres : Function.Surjective (algebraMap k (ResidueField A))) {π : A} (hπ : Irreducible π) :
    ∃ e : PowerSeries k ≃ₐ[k] A, e PowerSeries.X = π := by
  have hspan := (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ
  have hmem : π ∈ maximalIdeal A := by
    rw [hspan]
    exact Ideal.subset_span (Set.mem_singleton π)
  obtain ⟨f, hfC, hfX, _, _⟩ := MvPowerSeries.exists_ringHom_of_isAdicComplete
    (maximalIdeal A) (algebraMap k A) 1 (fun _ ↦ π) (fun _ ↦ hmem)
  let rename := MvPowerSeries.renameEquiv k (Equiv.ofUnique Unit (Fin 1))
  let g : PowerSeries k →ₐ[k] A :=
    { toRingHom := f.comp rename.toRingEquiv.toRingHom
      commutes' := fun a ↦ by
        change f (MvPowerSeries.rename _ (MvPowerSeries.C a)) = algebraMap k A a
        rw [MvPowerSeries.rename_C, hfC] }
  have hgX : g PowerSeries.X = π := by
    change f (MvPowerSeries.rename _ (MvPowerSeries.X ())) = π
    rw [MvPowerSeries.rename_X, hfX]
  have hmap : (maximalIdeal (PowerSeries k)).map g.toRingHom = maximalIdeal A := by
    rw [PowerSeries.maximalIdeal_eq_span_X, Ideal.map_span, Set.image_singleton]
    change Ideal.span {g PowerSeries.X} = maximalIdeal A
    rw [hgX, ← hspan]
  haveI : IsHausdorff ((maximalIdeal (PowerSeries k)).map g.toRingHom) A :=
    hmap.symm ▸ inferInstance
  haveI : IsAdicComplete (maximalIdeal (PowerSeries k)) (PowerSeries k) := by
    rw [PowerSeries.maximalIdeal_eq_span_X]
    infer_instance
  have hsurj : Function.Surjective g := by
    apply surjective_of_mk_map_comp_surjective (I := maximalIdeal (PowerSeries k)) g.toRingHom
    rw [hmap]
    intro a
    obtain ⟨c, hc⟩ := hres a
    exact ⟨algebraMap k (PowerSeries k) c, (congrArg (residue A) (g.commutes c)).trans hc⟩
  have hinj : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro a ha
    by_contra hne
    obtain ⟨n, u, hu⟩ :=
      IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hne PowerSeries.X_irreducible
    rw [hu, map_mul, map_pow, hgX] at ha
    exact (mul_ne_zero (u.isUnit.map g).ne_zero (pow_ne_zero n hπ.ne_zero)) ha
  exact ⟨AlgEquiv.ofBijective g ⟨hinj, hsurj⟩, hgX⟩

/-- The completion at the maximal ideal of a discrete valuation ring with a rational
residue field is a formal disc over its coefficient field. -/
theorem nonempty_completionPowerSeriesAlgEquiv {k : Type u} [Field k]
    (A : Type v) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    (hres : Function.Surjective (algebraMap k (ResidueField A))) :
    Nonempty (AdicCompletion (maximalIdeal A) A ≃ₐ[k] PowerSeries k) := by
  let C := AdicCompletion (maximalIdeal A) A
  obtain ⟨hdom, hdvr⟩ := AdicCompletion.isDiscreteValuationRing A
  letI : IsDomain C := hdom
  letI : IsDiscreteValuationRing C := hdvr
  have hc : Function.Surjective (algebraMap k (ResidueField C)) := by
    convert (AdicCompletion.residueField_map_bijective A).surjective.comp hres using 1
    funext a
    simp only [Function.comp_apply, IsScalarTower.algebraMap_apply k A (ResidueField A),
      IsScalarTower.algebraMap_apply k C (ResidueField C), ResidueField.algebraMap_eq,
      ResidueField.map_residue]
    rfl
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible C
  obtain ⟨e, -⟩ := exists_powerSeriesAlgEquiv_of_completeDVR C hc hπ
  exact ⟨e.symm⟩

end Langlands.AlgebraicGeometry
