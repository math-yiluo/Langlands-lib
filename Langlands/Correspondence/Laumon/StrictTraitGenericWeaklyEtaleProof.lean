import Langlands.Correspondence.Laumon.StrictTargetTraitStructure
import Langlands.Correspondence.Laumon.StrictTraitGenericWeaklyEtaleStatement
import WeilConjectures.SixFunctors.ProEtale.GenericPoint

/-!
# Proof of weak étaleness of the generic points of the strict target trait

The generic point is the spectrum of a fraction-ring localization. The second map is
the spectrum of a separable algebraic extension of fields, which is ind-étale.
-/

noncomputable section

universe u

open AlgebraicGeometry

namespace Langlands.Henniart.Laumon

private theorem weaklyEtale_intermediateFieldSpecMap {F L : Type u} [Field F] [Field L]
    [Algebra F L] [Algebra.IsSeparable F L] (K : IntermediateField F L) :
    WeaklyEtale (Spec.map (CommRingCat.ofHom (algebraMap K L))) := by
  have : Algebra.IsSeparable K L := Algebra.isSeparable_tower_top_of_isSeparable F K L
  have : Algebra.IndEtale K L := Algebra.IndEtale.of_isSeparable K L
  exact weaklyEtale_SpecMap_algebraMap

/-- The generic point of the strict target trait and the separable generic point over it
are weakly étale. -/
theorem strictTraitGenericPointsWeaklyEtale : StrictTraitGenericPointsWeaklyEtaleStatement.{u} := by
  intro k _
  constructor
  · let : Algebra (endStrictRing k) (endUnramifiedField k) :=
      Algebra.ofSubsemiring (endStrictRing k)
    have : FaithfulSMul (endStrictRing k) (endUnramifiedField k) :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr Subtype.val_injective
    have : IsFractionRing (endStrictRing k) (endUnramifiedField k) :=
      IsFractionRing.of_field _ _ fun z ↦ by
        obtain ⟨a, b, _, hab⟩ := exists_eq_div k z
        exact ⟨a, b, hab⟩
    have : Algebra.WeaklyEtale (endStrictRing k) (endUnramifiedField k) :=
      Algebra.WeaklyEtale.of_isLocalization _ (nonZeroDivisors _) _
    exact weaklyEtale_SpecMap_algebraMap
  · exact weaklyEtale_intermediateFieldSpecMap (endUnramifiedField k)

end Langlands.Henniart.Laumon
