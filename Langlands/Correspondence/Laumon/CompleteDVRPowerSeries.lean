import Langlands.MathlibBase
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Smooth.AdicCompletion
import WeilConjectures.RingTheory.PowerSeriesUniversalPropertyComplete

open IsLocalRing

namespace Langlands.Henniart.Laumon

private theorem exists_finiteResidue_section (A : Type*) [CommRing A] [IsDomain A]
    [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A] [Finite (ResidueField A)]
    (hchar : ringChar A ≠ 0) :
    ∃ s : ResidueField A →+* A, (residue A).comp s = RingHom.id _ := by
  let p := ringChar A
  have : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero A p).resolve_right hchar⟩
  let : Algebra (ZMod p) A := (ZMod.castHom (show ringChar A ∣ p from dvd_refl _) A).toAlgebra
  have : Algebra.FormallyEtale (ZMod p) (ResidueField A) :=
    Algebra.FormallyEtale.of_isSeparable _ _
  obtain ⟨s, hs⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
    (S := A) (I := maximalIdeal A) (AlgHom.id (ZMod p) (ResidueField A))
  exact ⟨s.toRingHom, congrArg AlgHom.toRingHom hs⟩

/-- A complete DVR of positive characteristic with finite residue field is a power
series ring, with its variable mapping to a prescribed uniformizer. -/
theorem exists_powerSeriesEquiv_of_completeDVR (A : Type*) [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [IsAdicComplete (maximalIdeal A) A]
    [Finite (ResidueField A)] (hchar : ringChar A ≠ 0) {π : A} (hπ : Irreducible π) :
    ∃ e : PowerSeries (ResidueField A) ≃+* A, e PowerSeries.X = π ∧
      ∀ a, residue A (e (PowerSeries.C a)) = a := by
  let k := ResidueField A
  obtain ⟨s, hs⟩ := exists_finiteResidue_section A hchar
  have hspan := (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ
  have hmem : π ∈ maximalIdeal A := hspan ▸ Ideal.subset_span (Set.mem_singleton π)
  obtain ⟨f, hfC, hfX, _, _⟩ := MvPowerSeries.exists_ringHom_of_isAdicComplete
    (maximalIdeal A) s 1 (fun _ ↦ π) (fun _ ↦ hmem)
  let rename := MvPowerSeries.renameEquiv k (Equiv.ofUnique Unit (Fin 1))
  let g : PowerSeries k →+* A := f.comp rename.toRingEquiv.toRingHom
  have hgX : g PowerSeries.X = π := by
    change f (MvPowerSeries.rename _ (MvPowerSeries.X ())) = π
    rw [MvPowerSeries.rename_X, hfX]
  have hgC (a : k) : residue A (g (PowerSeries.C a)) = a := by
    change residue A (f (MvPowerSeries.rename _ (MvPowerSeries.C a))) = a
    rw [MvPowerSeries.rename_C, hfC]
    exact RingHom.congr_fun hs a
  have hmap : (maximalIdeal (PowerSeries k)).map g = maximalIdeal A := by
    rw [PowerSeries.maximalIdeal_eq_span_X, Ideal.map_span, Set.image_singleton, hgX, ← hspan]
  have : IsHausdorff ((maximalIdeal (PowerSeries k)).map g) A :=
    hmap.symm ▸ inferInstance
  have : IsAdicComplete (maximalIdeal (PowerSeries k)) (PowerSeries k) := by
    rw [PowerSeries.maximalIdeal_eq_span_X]
    infer_instance
  have hsurj : Function.Surjective g := by
    apply surjective_of_mk_map_comp_surjective (I := maximalIdeal (PowerSeries k)) g
    rw [hmap]
    intro a
    exact ⟨PowerSeries.C a, hgC a⟩
  have hinj : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro a ha
    by_contra hne
    obtain ⟨n, u, hu⟩ :=
      IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hne PowerSeries.X_irreducible
    rw [hu, map_mul, map_pow, hgX] at ha
    exact (mul_ne_zero (u.isUnit.map g).ne_zero (pow_ne_zero n hπ.ne_zero)) ha
  exact ⟨RingEquiv.ofBijective g ⟨hinj, hsurj⟩, hgX, hgC⟩

end Langlands.Henniart.Laumon
