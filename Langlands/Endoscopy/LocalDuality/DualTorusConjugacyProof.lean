import Langlands.Endoscopy.LocalDuality.DualTorusConjugacy
import Langlands.Ngo.Endoscopy.NormalizerProof

/-! # Conjugating the geometric action to the pinned action on the dual torus -/

namespace Langlands.Endoscopy.LocalDuality

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Ngo SemidirectProduct
open scoped _root_.CategoryTheory.MonObj

/-- A lift of `(w, 1)` to the extended normalizer lies in the connected factor
and induces the action of `w` on the whole dual torus. -/
private theorem weyl_conjugation (D : BasedDatum.{0,0,0}) (w : D.datum.weylGroup) :
    ∃ g : DualPoints D, ∀ t : DualTorus D,
      dualSection D (dualAction D w.val t) = g * dualSection D t * g⁻¹ := by
  obtain ⟨q, hq, _, hr, hc⟩ := dualNormalizer D
  obtain ⟨n, hn⟩ := hq (inl w)
  have hleft : n.val = inl n.val.left := by
    refine SemidirectProduct.ext rfl ?_
    rw [← hr, hn, right_inl, right_inl]
  have hw : extendedAut D (inl w) = w.val := by
    rw [extendedAut_apply, left_inl, right_inl, Subgroup.coe_one, mul_one]
  refine ⟨n.val.left, fun t => ?_⟩
  have h := hc n t
  rw [hn, hw, hleft] at h
  apply inl_injective (φ := dualPointAction D)
  rw [map_mul, map_mul, map_inv]
  exact h.symm

/-- A Weyl correction of an automorphism to a based one becomes an inner
correction after including the dual torus. -/
private theorem conjugation_of_weyl_correction (D : BasedDatum.{0,0,0})
    (a : basedAutomorphisms D.datum D.base) (b : D.datum.Aut)
    (h : ∃ w : D.datum.weylGroup, w.val * b = a.val) :
    ∃ g : DualPoints D, ∀ t : DualTorus D,
      dualPointAction D a (dualSection D t) =
        g * dualSection D (dualAction D b t) * g⁻¹ := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨g, hg⟩ := weyl_conjugation D w
  refine ⟨g, fun t => ?_⟩
  rw [dualPointAction_section, ← hw, map_mul, MulAut.mul_apply, hg]

/-- For each Galois element a single conjugation identifies the two actions
on the image of the dual torus. -/
theorem dualTorusConjugacy : DualTorusConjugacyStatement := by
  intro F K _ _ _ _ T hT G hG i hi d D σ
  have := hG.isAffineHom
  have := hG.smooth
  exact conjugation_of_weyl_correction D (pinningStar d σ)
    (d.galoisAction σ) (d.exists_weyl_mul_galoisAction_eq_starAction σ)

end Langlands.Endoscopy.LocalDuality
