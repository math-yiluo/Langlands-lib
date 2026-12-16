import Langlands.Ngo.Endoscopy.Pinned
import Langlands.Ngo.Endoscopy.Stabilizer
import Mathlib.GroupTheory.Subgroup.Centralizer

/-! # The extended normalizer and the centralizer of a dual torus element -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo

open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard SemidirectProduct

variable (D : BasedDatum.{0,0,0})

/-- Complex points of the pinned dual group. -/
abbrev DualPoints := 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ (complexDual D).X

/-- The extension by the entire group of pinned outer automorphisms. -/
abbrev ExtendedDual := DualPoints D ⋊[dualPointAction D] basedAutomorphisms D.datum D.base

/-- The torus embedded in the identity factor. -/
def extendedSection : DualTorus D →* ExtendedDual D := inl.comp (dualSection D)

theorem dualSection_injective : Function.Injective (dualSection D) := by
  have : IsClosedImmersion (dualTorusInclusion D).hom.hom.left :=
    (splitPinning (dualDatum D) ℂ).isMaximalTorus.2.1
  have : Mono (dualTorusInclusion D).hom.hom := Over.mono_of_mono_left _
  intro x y h
  exact (dualTorusSections D).injective ((cancel_mono (dualTorusInclusion D).hom.hom).mp h)

theorem extendedSection_injective : Function.Injective (extendedSection D) :=
  inl_injective.comp (dualSection_injective D)

/-- The full centralizer in the extension, including the disconnected part. -/
def extendedCentralizer (κ : DualTorus D) : Subgroup (ExtendedDual D) :=
  Subgroup.centralizer {extendedSection D κ}

/-- Normalizer of the actual complex torus in the extension. -/
def extendedNormalizer : Subgroup (ExtendedDual D) :=
  Subgroup.normalizer (extendedSection D).range

/-- The normalizer quotient records the pinned factor and conjugation on the torus. -/
def IsDualWeylQuotient (D : BasedDatum.{0,0,0}) (q : extendedNormalizer D →* ExtendedWeyl D) :
    Prop :=
  Function.Surjective q ∧
    (∀ n, q n = 1 ↔ n.val ∈ (extendedSection D).range) ∧
    (∀ n, (q n).right = n.val.right) ∧
    ∀ n t, n.val * extendedSection D t * n.val⁻¹ =
      extendedSection D (dualAction D (extendedAut D (q n)) t)

/-- The extended Weyl group of the original root datum is the extended normalizer
of the dual torus modulo the dual torus itself. -/
def DualNormalizerStatement : Prop :=
  ∀ D : BasedDatum.{0,0,0}, ∃ q : extendedNormalizer D →* ExtendedWeyl D,
    IsDualWeylQuotient D q

variable {D} {q : extendedNormalizer D →* ExtendedWeyl D}
  (hq : IsDualWeylQuotient D q) (κ : DualTorus D)

include hq in
theorem IsDualWeylQuotient.mem_centralizer (n : extendedNormalizer D) :
    n.val ∈ extendedCentralizer D κ ↔ q n ∈ kappaStabilizer D κ := by
  rw [extendedCentralizer, Subgroup.mem_centralizer_singleton_iff, ← mul_inv_eq_iff_eq_mul,
    hq.2.2.2 n κ, (extendedSection_injective D).eq_iff, mem_kappaStabilizer]

include hq in
theorem IsDualWeylQuotient.image_centralizer :
    ((extendedCentralizer D κ).comap (extendedNormalizer D).subtype).map q =
      kappaStabilizer D κ := by
  ext w
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact (hq.mem_centralizer κ n).mp hn
  · intro hw
    obtain ⟨n, rfl⟩ := hq.1 w
    exact ⟨n, (hq.mem_centralizer κ n).mpr hw, rfl⟩

end Langlands.Ngo
