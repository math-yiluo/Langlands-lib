import Langlands.Endoscopy.LieKernel.TwistDifferential
import Langlands.GroupScheme.Descent.GaloisConjugateDifferential
import Langlands.GroupScheme.Rational.ConjugateSection
import Langlands.Endoscopy.Weighted.DiagramToralTransportProof
import Langlands.Endoscopy.TransferFactor.InnerForm
import Langlands.Endoscopy.TransferFactor.TorusConjugationDescent
import Langlands.Stabilization.TwistedElliptic.InnerAction

/-! # Galois conjugates of a twist and their differentials

Let `φ : G_K ≅ S_K` be an isomorphism of base changes to an algebraically closed field `K`
inducing `ψ : G(K) ≃* S(K)`, and `σ ∈ Aut(K/F)`. If `ψ(σ z) = c σ(ψ z) c⁻¹` for all
`z ∈ G(K)`, then the Galois conjugate of `φ` is `φ` followed by the inner automorphism of
`c⁻¹` (`descentConjugate_eq_comp_innerIso`), and on Lie algebras
`Ad(c⁻¹) (dφ (σ x)) = σ (dφ x)` (`adjoint_baseChangeIsoDifferential_galois`). -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.LieKernel

open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

local notation "BC" => GroupScheme.baseChange (algebraBaseMap F K)

local notation "DC[" σ "]" =>
  descentConjugate (algebraBaseMap F K) (galoisBaseMap F K σ) (galoisBaseMap_over F K σ)

section Points

variable (σ : K ≃ₐ[F] K)

/-- A map on points described through a functor `D` and identifications `D A ≅ A`,
`D B ≅ B` intertwines a homomorphism `f : A ⟶ B` with its conjugate `D f`. -/
private theorem map_conjugate_on_points {L : Type u} [Field L]
    {A B : GroupScheme (Spec (CommRingCat.of L))}
    (D : GroupScheme (Spec (CommRingCat.of L)) ⥤ GroupScheme (Spec (CommRingCat.of L)))
    (iA : D.obj A ≅ A) (iB : D.obj B ≅ B)
    (sA : rationalPoints A → rationalPoints A) (sB : rationalPoints B → rationalPoints B)
    (t : rationalPoints A → rationalPoints (D.obj A))
    (hA : ∀ (f : A ⟶ A) (x : rationalPoints A), sA (rationalPoints.map f x) =
      rationalPoints.map (D.map f ≫ iA.hom) (t x))
    (hB : ∀ (f : A ⟶ B) (x : rationalPoints A), sB (rationalPoints.map f x) =
      rationalPoints.map (D.map f ≫ iB.hom) (t x))
    (f : A ⟶ B) (x : rationalPoints A) :
    rationalPoints.map (iA.inv ≫ D.map f ≫ iB.hom) (sA x) = sB (rationalPoints.map f x) := by
  have h := hA (𝟙 _) x
  rw [D.map_id, Category.id_comp, rationalPoints.map_apply (𝟙 _),
    Grp.id_hom_hom, Category.comp_id] at h
  rw [hB, h, rationalPoints.map_apply, rationalPoints.map_apply, rationalPoints.map_apply,
    Category.assoc, ← Grp.comp_hom_hom, Iso.hom_inv_id_assoc]

/-- `map_conjugate_on_points` for the conjugate of a homomorphism of base changes. -/
private theorem map_descentConjugate_on_points {L M : Type u} [Field L] [Field M]
    (b : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of M))
    (a : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of L)) (ha : a ≫ b = b)
    {G H : GroupScheme (Spec (CommRingCat.of M))}
    (sA : rationalPoints ((GroupScheme.baseChange b).obj G) →
      rationalPoints ((GroupScheme.baseChange b).obj G))
    (sB : rationalPoints ((GroupScheme.baseChange b).obj H) →
      rationalPoints ((GroupScheme.baseChange b).obj H))
    (hA : ∀ (f : (GroupScheme.baseChange b).obj G ⟶ (GroupScheme.baseChange b).obj G)
      (x : rationalPoints ((GroupScheme.baseChange b).obj G)), sA (rationalPoints.map f x) =
      rationalPoints.map ((GroupScheme.baseChange a).map f ≫ (descentBaseChangeIso b a ha G).hom)
        (baseChangeSectionHom a _ x))
    (hB : ∀ (f : (GroupScheme.baseChange b).obj G ⟶ (GroupScheme.baseChange b).obj H)
      (x : rationalPoints ((GroupScheme.baseChange b).obj G)), sB (rationalPoints.map f x) =
      rationalPoints.map ((GroupScheme.baseChange a).map f ≫ (descentBaseChangeIso b a ha H).hom)
        (baseChangeSectionHom a _ x))
    (f : (GroupScheme.baseChange b).obj G ⟶ (GroupScheme.baseChange b).obj H)
    (x : rationalPoints ((GroupScheme.baseChange b).obj G)) :
    rationalPoints.map (descentConjugate b a ha f) (sA x) = sB (rationalPoints.map f x) :=
  map_conjugate_on_points (GroupScheme.baseChange a) (descentBaseChangeIso b a ha G)
    (descentBaseChangeIso b a ha H) sA sB (baseChangeSectionHom a _) hA hB f x

private theorem rationalConjugate_map_descent (G : GroupScheme (Spec (CommRingCat.of F)))
    {H : GroupScheme (Spec (CommRingCat.of K))} (i : H ⟶ (BC).obj G) (t : rationalPoints H) :
    rationalConjugate F K G σ (rationalPoints.map i t) =
      rationalPoints.map ((GroupScheme.baseChange (galoisBaseMap F K σ)).map i ≫
        (descentBaseChangeIso (algebraBaseMap F K) (galoisBaseMap F K σ)
          (galoisBaseMap_over F K σ) G).hom)
        (baseChangeSectionHom (galoisBaseMap F K σ) H t) := by
  apply rationalConjugate_eq_of_fst F K G σ
  rw [rationalPoints.map_apply, rationalPoints.map_apply]
  exact baseChangeSectionHom_comp_descent_fst (algebraBaseMap F K) (galoisBaseMap F K σ)
    (galoisBaseMap_over F K σ) G i t

theorem basePoints_rationalConjugate (M : GroupScheme (Spec (CommRingCat.of F)))
    (x : rationalPoints ((BC).obj M)) :
    TransferFactor.basePoints F K M (rationalConjugate F K M σ x) =
      GaloisPoint.conjugate F K M σ (TransferFactor.basePoints F K M x) := by
  rw [TransferFactor.basePoints_eq_baseChangeCoeffEquiv',
    TransferFactor.basePoints_eq_baseChangeCoeffEquiv',
    baseChangeCoeffEquiv_rationalConjugate]

end Points

section Twist

variable [IsAlgClosed K] {G S : GroupScheme (Spec (CommRingCat.of F))}

local instance twistGalois_baseChangeAffine (M : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom M.X.hom] : IsAffineHom ((BC).obj M).X.hom := by
  change IsAffineHom (pullback.snd M.X.hom (algebraBaseMap F K))
  infer_instance

local instance twistGalois_baseChangeFiniteType
    (M : GroupScheme (Spec (CommRingCat.of F))) [LocallyOfFiniteType M.X.hom] :
    LocallyOfFiniteType ((BC).obj M).X.hom := by
  change LocallyOfFiniteType (pullback.snd M.X.hom (algebraBaseMap F K))
  infer_instance

set_option maxHeartbeats 800000 in
/-- If `ψ(σ z) = c σ(ψ z) c⁻¹` on `K`-points, the Galois conjugate of `φ` is `φ` followed by
the inner automorphism of `c⁻¹`. -/
theorem descentConjugate_eq_comp_innerIso [IsAffineHom S.X.hom] [LocallyOfFiniteType G.X.hom]
    [LocallyOfFiniteType S.X.hom] [IsReduced ((BC).obj G).X.left] (σ : K ≃ₐ[F] K)
    (φ : (BC).obj G ≅ (BC).obj S)
    (ψ : G.affinePoints (CommAlgCat.of F K) ≃* S.affinePoints (CommAlgCat.of F K))
    (hψ : ∀ x, affinePointsBaseChangeMulEquiv F K K S (ψ x) =
      affinePointsTarget _ φ.hom (CommAlgCat.of K K) (affinePointsBaseChangeMulEquiv F K K G x))
    (c : S.affinePoints (CommAlgCat.of F K))
    (hc : ∀ z, ψ (GaloisPoint.conjugate F K G σ z) =
      c * GaloisPoint.conjugate F K S σ (ψ z) * c⁻¹) :
    DC[σ] φ.hom = φ.hom ≫ ((BC).obj S |>.innerIso (Weighted.GeometricLie.sectionOver K c⁻¹)).hom := by
  refine Eq.trans (b := descentConjugate (baseMap F K) (galoisBaseMap F K σ)
    (galoisBaseMap_over F K σ) φ.hom) ?_ ?_
  · as_aux_lemma => rfl
  apply hom_ext_of_basePoints
  intro p
  obtain ⟨q, rfl⟩ := (rationalConjugate F K G σ).surjective p
  apply (TransferFactor.basePoints F K S).injective
  have e1 := Langlands.Stabilization.TwistedElliptic.map_descentConjugate_rationalConjugate
    (G := G) (H := S) σ φ.hom q
  rw [rationalPoints.map_apply, rationalPoints.map_apply] at e1
  rw [e1, Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, constantPoint_base, map_mul,
    map_mul, map_inv, basePoints_sectionOver, basePoints_rationalConjugate,
    basePoints_comp_iso φ ψ hψ, basePoints_comp_iso φ ψ hψ,
    basePoints_rationalConjugate, hc]
  group

/-- The differential form of `ψ(σ z) = c σ(ψ z) c⁻¹`: on `Lie(G)(K)`,
`Ad(c⁻¹) (dφ (σ x)) = σ (dφ x)`, where `σ` acts on coefficients. -/
theorem adjoint_baseChangeIsoDifferential_galois [IsAffineHom G.X.hom] [IsAffineHom S.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [IsReduced ((BC).obj G).X.left]
    (σ : K ≃ₐ[F] K) (φ : (BC).obj G ≅ (BC).obj S)
    (ψ : G.affinePoints (CommAlgCat.of F K) ≃* S.affinePoints (CommAlgCat.of F K))
    (hψ : ∀ x, affinePointsBaseChangeMulEquiv F K K S (ψ x) =
      affinePointsTarget _ φ.hom (CommAlgCat.of K K) (affinePointsBaseChangeMulEquiv F K K G x))
    (c : S.affinePoints (CommAlgCat.of F K))
    (hc : ∀ z, ψ (GaloisPoint.conjugate F K G σ z) =
      c * GaloisPoint.conjugate F K S σ (ψ z) * c⁻¹)
    (x : Additive (lieKernel G K)) :
    adjoint S K c⁻¹ (Lie.baseChangeIsoDifferential F K φ (lieKernelMapLinear G σ.toAlgHom x)) =
      lieKernelMapLinear S σ.toAlgHom (Lie.baseChangeIsoDifferential F K φ x) := by
  have e := descentConjugate_eq_comp_innerIso σ φ ψ hψ c hc
  have h := targetMapLinear_descentConjugate_baseChangeGaloisEquiv F K σ φ.hom
    ((Lie.kernelBaseChangeLinearEquiv F K G K).symm x)
  rw [e, Lie.targetMapLinear_comp, LinearMap.comp_apply, Lie.targetMapLinear_innerIso] at h
  have h' := congrArg (Lie.kernelBaseChangeLinearEquiv F K S K) h
  rw [Lie.kernelBaseChangeLinearEquiv_adjoint,
    Weighted.GeometricLie.affineBaseChangeEquiv_constantPoint_sectionOver,
    Lie.baseChangeGaloisEquiv_apply, Lie.baseChangeGaloisEquiv_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h'
  rw [Lie.baseChangeIsoDifferential_apply, Lie.baseChangeIsoDifferential_apply]
  exact h'

end Twist

end Langlands.Endoscopy.LieKernel
