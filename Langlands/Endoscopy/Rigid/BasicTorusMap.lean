import Langlands.Endoscopy.Rigid.IsocrystalTorus

/-! # Mapping basic cocycles of tori -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy StableOrbit
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open scoped _root_.CategoryTheory.MonObj TensorProduct

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {S S' : CommGroupScheme (Spec (CommRingCat.of F))}

set_option backward.isDefEq.respectTransparency false in
theorem cocharacterEvalHom_map (f : S ⟶ S') (y : Ylat F K S) (a : Kˣ) :
    cocharacterEvalHom (latticeMap f y) a = affinePointsTarget S.toGrp
      (CommGroupScheme.groupHom f) (CommAlgCat.of F K) (cocharacterEvalHom y a) := by
  change (coefficientEvaluation F K S' (Additive.ofMul a ⊗ₜ[ULift.{u} ℤ] latticeMap f y)).toMul =
    affinePointsTarget _ _ _ (coefficientEvaluation F K S (Additive.ofMul a ⊗ₜ[ULift.{u} ℤ] y)).toMul
  rw [coefficientEvaluation_tmul, coefficientEvaluation_tmul]
  change GaloisPointComparison.baseChangeCoeffEquiv F K S'.toGrp _ =
    affinePointsTarget _ _ _ (GaloisPointComparison.baseChangeCoeffEquiv F K S.toGrp _)
  rw [← GaloisPointComparison.baseChangeCoeffEquiv_map]
  congr 1

theorem basicTorus_id (a : affinePoints S.toGrp (CommAlgCat.of F K)) :
    affinePointsTarget S.toGrp (𝟙 S.toGrp) (CommAlgCat.of F K) a = a := by
  change a ≫ 𝟙 _ = a
  exact Category.comp_id _

variable [IsGalois F K]

/-- Apply a morphism to the values of a basic cocycle. -/
def mapBasicTorus (E : DExtension F K) (f : S ⟶ S')
    (z : {z // IsBasicCocycle E (𝟙 S.toGrp) z}) : {z // IsBasicCocycle E (𝟙 S'.toGrp) z} := by
  let p := affinePointsTarget S.toGrp (CommGroupScheme.groupHom f) (CommAlgCat.of F K)
  have hp : ∀ (σ : K ≃ₐ[F] K) (a : affinePoints S.toGrp (CommAlgCat.of F K)),
      p (σ • a) = σ • p a := by
    intro σ a
    change (_ ≫ a) ≫ (CommGroupScheme.groupHom f).hom.hom =
      _ ≫ a ≫ (CommGroupScheme.groupHom f).hom.hom
    rw [Category.assoc]
  refine ⟨⟨fun e => p (z.val.val e), fun v w => ?_⟩, z.property.1.comp p, ?_⟩
  · change p (z.val.val (v * w)) = p (z.val.val v) * E.proj v • p (z.val.val w)
    rw [z.val.property, map_mul]
    exact congrArg (_ * ·) (hp (E.proj v) _)
  · obtain ⟨N, y, hy⟩ := z.property.2
    refine ⟨N, latticeMap f y, fun x => ?_⟩
    change p (z.val.val (E.incl x)) = _
    rw [hy, basicTorus_id, basicTorus_id, cocharacterEvalHom_map]

end Langlands.Endoscopy.Rigid
