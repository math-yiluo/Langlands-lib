import Langlands.Endoscopy.Rigid.CharacterQuotientTorus
import Langlands.GroupScheme.Torus.InducedProducts

/-! # The quotient of a product of two tori by a Galois-stable set of pairs of points

For tori `S₁`, `S₂` over `F` and a Galois-stable set `P` of pairs of `K`-points, there is a torus
`V` over `F` with a homomorphism `p : S₁ × S₂ → V` such that `p(s₁) · p(s₂) = 1` for every
`(s₁, s₂) ∈ P`. It is the quotient torus `exists_pointQuotient` of `S₁ × S₂` killing the points
`(s₁, s₂)`.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

/-- The `K`-points `s₁ · s₂` of `S₁ × S₂` for `(s₁, s₂) ∈ P`, with `s₁` and `s₂` embedded by the
two factor inclusions. -/
def productPointSet (S₁ S₂ : CommGroupScheme (Spec (CommRingCat.of F)))
    (P : Set (affinePoints S₁.toGrp (CommAlgCat.of F K) × affinePoints S₂.toGrp (CommAlgCat.of F K))) :
    Set (affinePoints (CommGroupScheme.prod S₁ S₂).toGrp (CommAlgCat.of F K)) :=
  {b | ∃ x ∈ P,
    affinePointsTarget S₁.toGrp (CommGroupScheme.groupHom (CommGroupScheme.prodInl S₁ S₂))
        (CommAlgCat.of F K) x.1 *
      affinePointsTarget S₂.toGrp (CommGroupScheme.groupHom (CommGroupScheme.prodInr S₁ S₂))
        (CommAlgCat.of F K) x.2 = b}

private theorem affinePointsTarget_smul' {G H : GroupScheme (Spec (CommRingCat.of F))} (f : G ⟶ H) (σ : K ≃ₐ[F] K) (x : affinePoints G (CommAlgCat.of F K)) :
    affinePointsTarget G f (CommAlgCat.of F K) (σ • x) =
      σ • affinePointsTarget G f (CommAlgCat.of F K) x := by
  change (_ ≫ x) ≫ f.hom.hom = _ ≫ x ≫ f.hom.hom
  rw [Category.assoc]

/-- A Galois-stable set of pairs gives a Galois-stable set of points of the product. -/
theorem productPointSet_galois (S₁ S₂ : CommGroupScheme (Spec (CommRingCat.of F)))
    (P : Set (affinePoints S₁.toGrp (CommAlgCat.of F K) × affinePoints S₂.toGrp (CommAlgCat.of F K)))
    (hP : ∀ (σ : K ≃ₐ[F] K), ∀ x ∈ P, (σ • x.1, σ • x.2) ∈ P) :
    ∀ (σ : K ≃ₐ[F] K), ∀ b ∈ productPointSet S₁ S₂ P, σ • b ∈ productPointSet S₁ S₂ P := by
  rintro σ b ⟨x, hx, rfl⟩
  refine ⟨(σ • x.1, σ • x.2), hP σ x hx, ?_⟩
  rw [smul_mul', affinePointsTarget_smul', affinePointsTarget_smul']

variable [IsSepClosure F K]

/-- **The quotient of `S₁ × S₂` by a Galois-stable set of pairs of points.** For tori `S₁`, `S₂`
over `F` and a Galois-stable set `P` of pairs of `K`-points, the torus `V` of
`exists_pointQuotient` for `B = S₁ × S₂` and the points `s₁ · s₂`, `(s₁, s₂) ∈ P`, comes with
`p : S₁ × S₂ → V` such that `p(s₁) · p(s₂) = 1` for `(s₁, s₂) ∈ P`. -/
theorem exists_productQuotient (S₁ S₂ : CommGroupScheme (Spec (CommRingCat.of F)))
    (h₁ : IsTorus S₁.toGrp) (h₂ : IsTorus S₂.toGrp)
    (P : Set (affinePoints S₁.toGrp (CommAlgCat.of F K) × affinePoints S₂.toGrp (CommAlgCat.of F K)))
    (hP : ∀ (σ : K ≃ₐ[F] K), ∀ x ∈ P, (σ • x.1, σ • x.2) ∈ P) :
    ∃ (V : CommGroupScheme (Spec (CommRingCat.of F))) (p : CommGroupScheme.prod S₁ S₂ ⟶ V)
      (e : Module.Dual ℤ (pointAnnihilator (CommGroupScheme.prod S₁ S₂) (productPointSet S₁ S₂ P))
        ≃+ Ylat F K V), IsTorus V.toGrp ∧
      (∀ (σ : K ≃ₐ[F] K)
        (f : Module.Dual ℤ (pointAnnihilator (CommGroupScheme.prod S₁ S₂) (productPointSet S₁ S₂ P))),
        e ((characterSubrepresentation (CommGroupScheme.prod S₁ S₂)
            (pointAnnihilator (CommGroupScheme.prod S₁ S₂) (productPointSet S₁ S₂ P))
            (pointAnnihilator_galois _ _ (productPointSet_galois S₁ S₂ P hP))).dual σ f) =
          LocalDuality.torusAction F K V σ (e f)) ∧
      (∀ ν : Ylat F K (CommGroupScheme.prod S₁ S₂), latticeMap p ν =
        e (characterRestriction (CommGroupScheme.prod S₁ S₂)
          (pointAnnihilator (CommGroupScheme.prod S₁ S₂) (productPointSet S₁ S₂ P)) ν)) ∧
      ∀ x ∈ P,
        affinePointsTarget S₁.toGrp
            (CommGroupScheme.groupHom (CommGroupScheme.prodInl S₁ S₂ ≫ p)) (CommAlgCat.of F K) x.1 *
          affinePointsTarget S₂.toGrp
            (CommGroupScheme.groupHom (CommGroupScheme.prodInr S₁ S₂ ≫ p)) (CommAlgCat.of F K) x.2 =
          1 := by
  obtain ⟨V, p, e, hV, he, hp, hA⟩ :=
    exists_pointQuotient (CommGroupScheme.prod S₁ S₂) (IsTorus.tensor h₁ h₂)
      (productPointSet S₁ S₂ P) (productPointSet_galois S₁ S₂ P hP)
  refine ⟨V, p, e, hV, he, hp, fun x hx => ?_⟩
  have h := hA _ ⟨x, hx, rfl⟩
  rw [map_mul] at h
  exact h

end Langlands.Endoscopy.Rigid
