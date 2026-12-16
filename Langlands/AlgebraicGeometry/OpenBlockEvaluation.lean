import Langlands.AlgebraicGeometry.ConfigurationField

/-! # Restriction of simultaneous affine evaluation to an open parameter scheme -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v

namespace Langlands.AlgebraicGeometry

/-- Restrict flat joint evaluation to an open subscheme of the parameter space and
identify the scheme point of each block from the joint evaluation morphism. -/
def OpenBlockEvaluationStatement : Prop :=
  ∀ (B : Scheme.{max u v}) (U A : Over B) (j : U ⟶ A) [IsOpenImmersion j.left]
    (K : Type (max u v)) [Field K] (t : Spec (.of K) ⟶ B)
    (J : Type v) (n : ℕ)
    (e : pullback A.hom t ⟶ Spec (.of (MvPolynomial (Fin n × J) K))) [Flat e],
    let eU := pullback.map U.hom t A.hom t j.left (𝟙 _) (𝟙 _) (by simp) (by simp) ≫ e
    Flat eU ∧
    ∀ (Ω : Type (max u v)) [Field Ω] (φ : K →+* Ω) (b : Spec (.of Ω) ⟶ U.left)
      (hb : b ≫ U.hom = Spec.map (CommRingCat.ofHom φ) ≫ t)
      (x : Fin n → J → Ω),
      pullback.lift (b ≫ j.left) (Spec.map (CommRingCat.ofHom φ)) (by simpa using hb) ≫ e =
        Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom φ
          (fun p : Fin n × J => x p.1 p.2))) →
      ∀ i : Fin n,
        let z := pullback.lift b (Spec.map (CommRingCat.ofHom φ)) hb (IsLocalRing.closedPoint Ω)
        blockProjection K J i (eU z) =
          (⟨RingHom.ker (MvPolynomial.eval₂Hom φ (x i)), RingHom.ker_isPrime _⟩ :
            PrimeSpectrum (MvPolynomial J K))

end Langlands.AlgebraicGeometry
