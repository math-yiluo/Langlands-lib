import Langlands.Endoscopy.TransferFactor.TorusProductStatement

/-! # Products of the splitting and Weil terms on rational classes -/

noncomputable section

open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.GroupScheme Langlands.Galois Langlands.Global
open Langlands.Stabilization.Elliptic
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.TwistedConjugacy

namespace Langlands.Endoscopy.TransferFactor.Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u w

variable {F : Type} [Field F] [NumberField F]
    (T : CommGroupScheme (Spec (CommRingCat.of F)))

private theorem component_diagonal (v : Places F)
    (emb : AlgebraicClosure F →ₐ[F] AlgebraicClosure (Completion F v))
    (x : Lie.AffinePoints T.toGrp (AlgebraicClosure F)) :
    geometricComponent T v emb (geometricDiagonal F T.toGrp x) = localTorusMap T v emb x := by
  let g := (IsScalarTower.toAlgHom F (Completion F v) (AlgebraicClosure (Completion F v))).comp
    (placeProjection F v)
  apply congrArg (Lie.affineBaseChangeEquiv F (Completion F v) T.toGrp
    (AlgebraicClosure (Completion F v))).symm
    (a₁ := Lie.affineMap T.toGrp (Algebra.TensorProduct.lift emb g (fun _ _ => Commute.all _ _))
      (geometricDiagonal F T.toGrp x)) (a₂ := Lie.affineMap T.toGrp emb x)
  unfold geometricDiagonal
  rw [← Lie.affineMap_comp, Algebra.TensorProduct.lift_comp_includeLeft]

/-- Restriction of an ordinary global class comes from an adelic cocycle
whose image in the quotient by geometric rational points is trivial. -/
theorem assembled_diagonal (i : Embeddings F) (c : TorusH1 F (AlgebraicClosure F) T) :
    IsAssembled T i 1 (fun v => localizeTorusH1 T v (i v) c) := by
  obtain ⟨z, hz, he⟩ := c.property
  refine ⟨_, hz.comp (geometricDiagonal F T.toGrp), ?_, ?_, ?_⟩
  · intro σ τ
    simp only [Function.comp_apply, z.property, map_mul]
    congr 1
    change geometricDiagonal F T.toGrp (Lie.affineMap T.toGrp σ.toAlgHom (z.val τ)) = _
    unfold geometricDiagonal TensorGaloisPoint.conjugate
    rw [← Lie.affineMap_comp, ← Lie.affineMap_comp]
    rfl
  · refine ⟨⟨1, fun σ τ => by simp⟩, IsLocallyConstant.one, rfl, fun σ => ?_⟩
    symm
    apply (QuotientGroup.eq_one_iff _).mpr
    exact ⟨z.val σ, rfl⟩
  · intro v
    refine ⟨localTorusCocycle T v (i v) z,
      (hz.comp_continuous (continuous_decompositionMonoidHom (Kv := Completion F v) (i v))).comp
        (localTorusMap T v (i v)), ?_, fun σ => ?_⟩
    · exact Subtype.ext (congrArg (localTorusClass T v (i v)) he)
    · exact (component_diagonal T v (i v) (z.val (decompositionMonoidHom (Completion F v) (i v) σ))).symm

omit [NumberField F] in
private theorem coboundary_cocycle {W : Type w} [Group W]
    (q : W →* Gal(AlgebraicClosure F/F)) (b : DualPoints T) :
    IsDualCocycle q (geometricAction F T) (fun w => dualAct q (geometricAction F T) w b * b⁻¹) := by
  intro g h
  apply MonoidHom.ext
  intro x
  let ρ := geometricAction F T
  change b (ofAdd (ρ (q (g * h))⁻¹ x.toAdd)) * (b x)⁻¹ =
    b (ofAdd (ρ (q g)⁻¹ x.toAdd)) * (b x)⁻¹ *
      (b (ofAdd (ρ (q h)⁻¹ (ρ (q g)⁻¹ x.toAdd))) * (b (ofAdd (ρ (q g)⁻¹ x.toAdd)))⁻¹)
  rw [map_mul, mul_inv_rev, map_mul, Module.End.mul_apply]
  rw [mul_comm (b (ofAdd (ρ (q g)⁻¹ x.toAdd))) (b x)⁻¹,
    mul_comm (b (ofAdd (ρ (q h)⁻¹ (ρ (q g)⁻¹ x.toAdd)))) (b (ofAdd (ρ (q g)⁻¹ x.toAdd)))⁻¹,
    mul_assoc, ← mul_assoc (b (ofAdd (ρ (q g)⁻¹ x.toAdd))),
    mul_inv_cancel, one_mul, mul_comm]

private theorem projected_rational (v : Places F) (t : Lie.AffinePoints T.toGrp F) :
    Lie.affineMap T.toGrp (placeProjection F v) (diagonal F T.toGrp t) =
      Lie.affineMap T.toGrp (Algebra.ofId F (Completion F v)) t := by
  change Lie.affineMap T.toGrp (placeProjection F v)
    (Lie.affineMap T.toGrp (Algebra.ofId F (Adeles F)) t) = _
  rw [← Lie.affineMap_comp]
  have h : (placeProjection F v).comp (Algebra.ofId F (Adeles F)) =
      Algebra.ofId F (Completion F v) := AlgHom.ext fun x => (placeProjection F v).commutes x
  rw [h]

theorem torusProduct : TorusProductStatement.{u,w} := by
  intro hTN hloc F _ _
  constructor
  · intro G _ a _ _ i κ d hd
    obtain ⟨s, b, c, -, h⟩ := hd
    obtain ⟨hf, hp⟩ := hloc a.scTorus a.scPreimage_isTorus i 1 _
      (assembled_diagonal a.scTorus i c) κ d h
    obtain ⟨e, he, -⟩ := (hTN F a.scTorus a.scPreimage_isTorus).2
    exact ⟨hf, by simpa using ((he 1 κ _).mpr hp).symm⟩
  · intro T P t d hd
    obtain ⟨c, ⟨hc, χ, hχ, ht⟩, h⟩ := hd
    have hprod := ht (diagonal F T.toGrp t)
    rw [hχ] at hprod
    convert hprod using 1
    funext v
    obtain ⟨a, b, rfl, hdv⟩ := h v
    have hres : IsDualCocycle (P.q.comp (P.loc v)) (geometricAction F T) (c ∘ P.loc v) := by
      intro g h
      simp only [Function.comp_apply, map_mul, hc (P.loc v g) (P.loc v h)]
      rfl
    rw [hdv, (P.pairing v).map_mul _ _ hres (coboundary_cocycle T _ b),
      (P.pairing v).coboundary, projected_rational]
    exact mul_one _

end Langlands.Endoscopy.TransferFactor.Global
