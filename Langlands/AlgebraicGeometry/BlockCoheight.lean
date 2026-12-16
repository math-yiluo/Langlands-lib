import Langlands.AlgebraicGeometry.ConfigurationField
import Langlands.AlgebraicGeometry.ProductCoheightProof

/-! # Coheight of a point in affine space with coordinates in blocks -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Order MvPolynomial
open CommRingCat (ofHom)

universe u v

namespace Langlands.AlgebraicGeometry

/-- Splitting off block zero exhibits the joint polynomial ring as a pushout over `K`. -/
private lemma block_isPushout (K : Type (max u v)) [Field K] (J : Type v) (n : ℕ) :
    IsPushout (ofHom (C : K →+* MvPolynomial J K))
      (ofHom (C : K →+* MvPolynomial (Fin n × J) K))
      (ofHom (rename (R := K) (Prod.mk (0 : Fin (n + 1)) : J → Fin (n + 1) × J)).toRingHom)
      (ofHom (rename (R := K) (fun p : Fin n × J ↦ (p.1.succ, p.2))).toRingHom) := by
  let l := ofHom (rename (R := K) (Prod.mk (0 : Fin (n + 1)) : J → Fin (n + 1) × J)).toRingHom
  let r := ofHom (rename (R := K) (fun p : Fin n × J ↦ (p.1.succ, p.2))).toRingHom
  have hw : ofHom (C : K →+* MvPolynomial J K) ≫ l =
      ofHom (C : K →+* MvPolynomial (Fin n × J) K) ≫ r := by
    ext a
    simp [l, r]
  let d (c : PushoutCocone (ofHom (C : K →+* MvPolynomial J K))
      (ofHom (C : K →+* MvPolynomial (Fin n × J) K))) :
      MvPolynomial (Fin (n + 1) × J) K →+* c.pt :=
    eval₂Hom (c.inl.hom.comp C) (fun p ↦
      Fin.cases (c.inl.hom (X p.2)) (fun i ↦ c.inr.hom (X (i, p.2))) p.1)
  apply IsPushout.of_isColimit (c := PushoutCocone.mk _ _ hw)
  refine PushoutCocone.IsColimit.mk hw (fun c ↦ ofHom (d c)) ?_ ?_ ?_
  · intro c
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext <;> intro x <;> simp [l, d]
  · intro c
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro a
      simpa [r, d] using (congrArg (fun f : CommRingCat.of K ⟶ c.pt ↦ f.hom a) c.condition)
    · intro x
      simp [r, d]
  · intro c m hl hr
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro a
      simpa [l, d] using (congrArg (fun f : CommRingCat.of (MvPolynomial J K) ⟶ c.pt ↦
        f.hom (C a)) hl)
    · rintro ⟨i, j⟩
      cases i using Fin.cases with
      | zero =>
        simpa [l, d] using (congrArg (fun f : CommRingCat.of (MvPolynomial J K) ⟶ c.pt ↦
          f.hom (X j)) hl)
      | succ i =>
        simpa [r, d] using (congrArg (fun f : CommRingCat.of (MvPolynomial (Fin n × J) K) ⟶ c.pt ↦
          f.hom (X (i, j))) hr)

/-- The coheight of a point dominates the sum of coheights at its block projections. -/
theorem blockCoheight : BlockCoheightStatement.{u, v} := by
  intro K _ J n
  induction n with
  | zero =>
    intro z
    simp
  | succ n ih =>
    intro z
    let q := Spec.map (ofHom (rename (R := K) (fun p : Fin n × J ↦ (p.1.succ, p.2))).toRingHom)
    have hq (i : Fin n) : q ≫ blockProjection K J i = blockProjection K J i.succ := by
      unfold q blockProjection
      rw [← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      exact RingHom.ext fun p ↦ rename_rename _ _ p
    have hp := isPullback_SpecMap_of_isPushout _ _ _ _ (block_isPushout K J n)
    rw [Fin.sum_univ_succ]
    refine le_trans ?_ (productCoheight.2 K _ _ _ (blockProjection K J 0) q _ _ hp z)
    apply add_le_add le_rfl
    simpa only [← Scheme.Hom.comp_apply, hq] using ih (q z)

end Langlands.AlgebraicGeometry
