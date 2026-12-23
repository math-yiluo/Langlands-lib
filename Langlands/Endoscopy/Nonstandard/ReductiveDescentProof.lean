import Langlands.Endoscopy.Nonstandard.OrbitMeasuresReduction
import Langlands.GroupScheme.Reductive.AlgebraicExtensionAscent
import Langlands.GroupScheme.Rational.UnipotentRadicalProperties
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent

/-! # Descent of connected reductivity from an algebraic closure -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.Endoscopy.Nonstandard

open GroupScheme

namespace ReductiveDescentProof

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsAlgClosure F K]
  {G : GroupScheme (Spec (CommRingCat.of F))}

/-- Triviality of the geometric unipotent radical descends from an algebraic closure:
the two geometric base changes are related by an isomorphism of algebraic closures. -/
theorem geometricRadical
    (hG : HasTrivialUnipotentRadical ((GroupScheme.baseChange (toAlgebraicClosure K)).obj
      ((GroupScheme.baseChange (algebraBaseMap F K)).obj G))) :
    HasTrivialUnipotentRadical ((GroupScheme.baseChange (toAlgebraicClosure F)).obj G) := by
  have : Algebra.IsAlgebraic F K := IsAlgClosure.isAlgebraic
  let b := algebraBaseMap F K
  let r := Spec.map (CommRingCat.ofHom (algebraMap F (AlgebraicClosure K)))
  let e := IsAlgClosure.equiv F (AlgebraicClosure K) (AlgebraicClosure F)
  let d := Spec.map (CommRingCat.ofHom e.toRingHom)
  have hr : toAlgebraicClosure K ≫ b = r := by
    dsimp [b, r, toAlgebraicClosure, algebraBaseMap]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← IsScalarTower.algebraMap_eq F K (AlgebraicClosure K)]
  have hd : d ≫ r = toAlgebraicClosure F := by
    dsimp [d, r, toAlgebraicClosure]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f => Spec.map (CommRingCat.ofHom f))
      (RingHom.ext fun x => e.commutes x)
  have hR : HasTrivialUnipotentRadical ((GroupScheme.baseChange r).obj G) :=
    hG.of_iso (Descent.pullbackComparison b (toAlgebraicClosure K) r hr G).symm
  have hD := hR.baseChange_of_bijective e.toRingHom e.bijective
  exact hD.of_iso (Descent.pullbackComparison r d (toAlgebraicClosure F) hd G).symm

end ReductiveDescentProof

/-- Connected reductivity descends from an algebraic closure. -/
theorem reductiveDescent : ReductiveDescentStatement.{u} := by
  intro F K _ _ _ _ G hG
  let b := algebraBaseMap F K
  have hb := fieldExtension_fpqc F K
  let : Surjective b := hb.1
  let : Flat b := hb.2.1
  let : QuasiCompact b := hb.2.2
  have hsm : Smooth G.X.hom := smooth_of_baseChange b G hG.smooth
  have haff : IsAffineHom G.X.hom :=
    MorphismProperty.of_pullback_snd_of_descendsAlong
      (P := @IsAffineHom) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
      (f := G.X.hom) (g := b) ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ hG.isAffineHom
  have hcon : ConnectedSpace G.X.left := connectedSpace_of_baseChange b G hG.connectedSpace
  exact ⟨hsm, haff, hcon,
    ReductiveDescentProof.geometricRadical hG.hasTrivialGeometricUnipotentRadical⟩

end Langlands.Endoscopy.Nonstandard
