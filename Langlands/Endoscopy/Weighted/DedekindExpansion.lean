import Langlands.CommutativeAlgebra.PerfectDiscProof
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Localization.AtPrime.Extension
import WeilConjectures.RingTheory.CompletionOfDVR

/-! # Expansions with a prescribed local parameter -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open IsLocalRing PowerSeries

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false

universe u

/-- Expansion at a closed point with specified reduction and parameter. -/
structure DedekindExpansion {A : Type u} [CommRing A] (Q : Ideal A) (t : A) where
  series : A →+* PowerSeries (A ⧸ Q)
  injective : Function.Injective series
  parameter : series t = X
  reduction (x : A) : constantCoeff (series x) = Ideal.Quotient.mk Q x

namespace DedekindExpansion

private theorem dvr_series {B : Type u} [CommRing B] [IsDomain B]
    [IsDiscreteValuationRing B] [Finite (ResidueField B)] (p : ℕ) [Fact p.Prime] [CharP B p]
    {t : B} (ht : Irreducible t) :
    ∃ f : B →+* PowerSeries (ResidueField B), Function.Injective f ∧ f t = X ∧
      ∀ x, constantCoeff (f x) = residue B x := by
  let m := maximalIdeal B
  let D := AdicCompletion m B
  let d : B →+* D := algebraMap B D
  have : IsHausdorff m B := IsHausdorff.of_isLocalRing m B (maximalIdeal.isMaximal B).ne_top
  have hd : Function.Injective d := AdicCompletion.of_injective m B
  obtain ⟨hD, hDvr⟩ := AdicCompletion.isDiscreteValuationRing B
  have hmax : maximalIdeal D = m.map d := AdicCompletion.maximalIdeal_eq_map
  have ht' : Irreducible (d t) := by
    apply (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr
    rw [hmax]
    change (maximalIdeal B).map d = _
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer t).mp ht,
      Ideal.map_span, Set.image_singleton]
  let j := RingEquiv.ofBijective (ResidueField.map d) (AdicCompletion.residueField_map_bijective B)
  have : Finite (ResidueField D) := Finite.of_surjective j j.surjective
  have : CharP D p := (d.charP_iff hd p).mp inferInstance
  have : CharP (ResidueField D) p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (by
    rw [← map_natCast (residue D), CharP.cast_eq_zero, map_zero])
  obtain ⟨e, ⟨he, hc, _⟩, _⟩ := CommutativeAlgebra.perfectDisc.{u,u} p D _ ht'
  have hres (y : PowerSeries (ResidueField D)) : residue D (e y) = constantCoeff y := by
    obtain ⟨z, hz⟩ := (X_dvd_iff.mpr (show constantCoeff (y - C (constantCoeff y)) = 0 by simp))
    have hz' := congrArg (fun w => residue D (e w)) hz
    have hzero : residue D (d t) = 0 := (residue_eq_zero_iff _).mpr
      (mem_nonunits_iff.mpr ht'.not_isUnit)
    simp only [map_sub, map_mul, hc, he, hzero, zero_mul, sub_eq_zero] at hz'
    exact hz'
  let g := e.symm.toRingHom.comp d
  let f := (PowerSeries.map j.symm.toRingHom).comp g
  refine ⟨f, (PowerSeries.map_injective j.symm.toRingHom j.symm.injective).comp
    (e.symm.injective.comp hd), ?_, ?_⟩
  · have hgt : g t = X := e.symm_apply_eq.mpr he.symm
    exact (congrArg (PowerSeries.map j.symm.toRingHom) hgt).trans (PowerSeries.map_X _)
  · intro x
    have hg : constantCoeff (g x) = j (residue B x) := by
      rw [← hres]
      change residue D (e (e.symm (d x))) = residue D (d x)
      rw [e.apply_symm_apply]
    change j.symm (constantCoeff (g x)) = _
    rw [hg, j.symm_apply_apply]

variable {A : Type u} [CommRing A] [IsDedekindDomain A] (Q : Ideal A) [Q.IsMaximal]

/-- At a nonzero closed point with finite residue field, any element
becoming a uniformizer in the localization gives an expansion. -/
theorem nonempty [Finite (A ⧸ Q)] (hQ : Q ≠ ⊥) (p : ℕ) [Fact p.Prime] [CharP A p]
    {t : A} (ht : Irreducible (algebraMap A (Localization.AtPrime Q) t)) :
    Nonempty (DedekindExpansion Q t) := by
  let B := Localization.AtPrime Q
  let i : A →+* B := algebraMap A B
  have : IsDiscreteValuationRing B :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hQ B
  have hi : Function.Injective i := IsLocalization.injective B Q.primeCompl_le_nonZeroDivisors
  have : CharP B p := (i.charP_iff hi p).mp inferInstance
  let j := RingEquiv.ofBijective _ Q.bijective_algebraMap_quotient_residueField
  have : Finite (ResidueField B) := Finite.of_surjective j j.surjective
  obtain ⟨g, hg, hgt, hres⟩ := dvr_series (B := B) p ht
  let f := (PowerSeries.map j.symm.toRingHom).comp (g.comp i)
  refine ⟨f, (PowerSeries.map_injective j.symm.toRingHom j.symm.injective).comp (hg.comp hi), ?_, ?_⟩
  · exact (congrArg (PowerSeries.map j.symm.toRingHom) hgt).trans (PowerSeries.map_X _)
  · intro a
    have he : residue B (i a) = j (Ideal.Quotient.mk Q a) := rfl
    change j.symm (constantCoeff (g (i a))) = _
    rw [hres, he, j.symm_apply_apply]

end DedekindExpansion
end Langlands.Endoscopy.Weighted
