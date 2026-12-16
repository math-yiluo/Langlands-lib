import Langlands.AlgebraicGeometry.OpenBlockEvaluation

/-! # Flatness and block points of restricted evaluation -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v

namespace Langlands.AlgebraicGeometry

/-- Restriction to an open preserves flatness, and each projected point is cut out
by the kernel of evaluation on that block. -/
theorem openBlockEvaluation : OpenBlockEvaluationStatement.{u, v} := by
  intro B U A j _ K _ t J n e _ eU
  let jK := pullback.map U.hom t A.hom t j.left (𝟙 _) (𝟙 _) (by simp) (by simp)
  constructor
  · have : Flat jK := MorphismProperty.pullbackMap (P := @Flat)
      inferInstance inferInstance j.w.symm (by simp)
    change Flat (jK ≫ e)
    infer_instance
  intro Ω _ φ b hb x hx i
  have hlift : pullback.lift b (Spec.map (CommRingCat.ofHom φ)) hb ≫ jK =
      pullback.lift (b ≫ j.left) (Spec.map (CommRingCat.ofHom φ)) (by simpa using hb) := by
    apply pullback.hom_ext <;> simp [jK]
  have heval : pullback.lift b (Spec.map (CommRingCat.ofHom φ)) hb ≫ eU =
      Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom φ
        (fun p : Fin n × J => x p.1 p.2))) := by
    change _ ≫ jK ≫ e = _
    rw [← Category.assoc, hlift, hx]
  change blockProjection K J i ((pullback.lift b (Spec.map (CommRingCat.ofHom φ)) hb ≫ eU)
    (IsLocalRing.closedPoint Ω)) = _
  rw [heval]
  apply PrimeSpectrum.ext
  ext p
  change MvPolynomial.eval₂Hom φ (fun q : Fin n × J => x q.1 q.2)
      (MvPolynomial.rename (Prod.mk i) p) ∈ IsLocalRing.maximalIdeal Ω ↔
    MvPolynomial.eval₂Hom φ (x i) p = 0
  rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot, MvPolynomial.eval₂Hom_rename]
  rfl

end Langlands.AlgebraicGeometry
