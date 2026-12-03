import Langlands.Correspondence.Laumon.LocalFourier
import Langlands.Correspondence.Laumon.EndRingDvr
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# The closed and open fibres of an end trait

The residue map and localization at the uniformizer exhibit the rational closed
point and the punctured end as complementary immersions.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace Langlands.Henniart.Laumon

variable (k : Type u) [Field k]

/-- The residue homomorphism of the end ring is surjective, with a section given by constants. -/
theorem endResidue_surjective : Function.Surjective (endResidue k) :=
  fun a => ⟨endConstantHom k a, endResidue_endConstantHom k a⟩

/-- The residue field of the end ring is identified with the coefficient field by reduction. -/
noncomputable def endResidueFieldEquiv : IsLocalRing.ResidueField (endRing k) ≃+* k :=
  (Ideal.quotEquivOfEq (IsLocalRing.ker_eq_maximalIdeal _ (endResidue_surjective k)).symm).trans
    ((endResidue k).quotientKerEquivOfSurjective (endResidue_surjective k))

@[simp]
theorem endResidueFieldEquiv_residue (a : endRing k) :
    endResidueFieldEquiv k (IsLocalRing.residue (endRing k) a) = endResidue k a := by
  change (endResidue k).quotientKerEquivOfSurjective (endResidue_surjective k)
    (Ideal.Quotient.mk _ a) = endResidue k a
  exact RingHom.quotientKerEquivOfSurjective_apply_mk _ _

instance isClosedImmersion_endClosedPoint : IsClosedImmersion (endClosedPoint k) :=
  IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (endResidue k)) (endResidue_surjective k)

instance quasiCompact_puncturedEndToTrait (e : FourierEnd) :
    QuasiCompact (puncturedEndToTrait k e) :=
  inferInstanceAs (QuasiCompact (Spec.map (CommRingCat.ofHom (endRing k).subtype)))

/-- The rational closed point and the generic point cover complementary subsets of the trait. -/
theorem isCompl_endClosedPoint_puncturedEndToTrait (e : FourierEnd) :
    IsCompl (Set.range (endClosedPoint k).base) (Set.range (puncturedEndToTrait k e).base) := by
  have hker : RingHom.ker (endResidue k) = Ideal.span {endUniformizer k e} :=
    (IsLocalRing.ker_eq_maximalIdeal _ (endResidue_surjective k)).trans
      ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).1 (irreducible_endUniformizer k e))
  change IsCompl (Set.range (PrimeSpectrum.comap (endResidue k)))
    (Set.range (PrimeSpectrum.comap (algebraMap (endRing k) (endField k))))
  rw [range_comap_of_surjective _ _ (endResidue_surjective k), hker,
    PrimeSpectrum.localization_away_comap_range _ (endUniformizer k e),
    PrimeSpectrum.zeroLocus_span, PrimeSpectrum.basicOpen_eq_zeroLocus_compl]
  exact isCompl_compl (x := PrimeSpectrum.zeroLocus {endUniformizer k e})

/-- The composite from a lifted rational point through the special immersion and the chart
projection is the scalar extension of the original rational point. -/
@[reassoc]
theorem rationalStrictChartPoint_i_projection {X : Scheme.{u}} {f : X ⟶ Spec (.of (endRing k))}
    (x₀ : Spec (.of k) ⟶ X) (hx₀ : x₀ ≫ f = endClosedPoint k) :
    rationalStrictChartPoint (f := f) x₀ hx₀ ≫ (traitNearbyModel (endStrictRingHom k) f).i ≫
        strictChartProjection (endStrictRingHom k) f =
      Spec.map (CommRingCat.ofHom (strictResidueBaseHom k)) ≫ x₀ := by
  let ι := endStrictRingHom k
  change rationalStrictChartPoint (f := f) x₀ hx₀ ≫
    pullback.fst (strictChartStructure ι f) (strictTraitSpecialPoint k) ≫
      pullback.fst f (Spec.map (CommRingCat.ofHom ι)) = _
  rw [← Category.assoc]
  unfold rationalStrictChartPoint
  rw [pullback.lift_fst, pullback.lift_fst]

end Langlands.Henniart.Laumon
