import Langlands.Stabilization.Ordinary.Local.TorusPointCharacters
import Langlands.Stabilization.Ordinary.Local.TorusPointVanishing

/-! # The affine point topology at a full decomposition place -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Tate
open Langlands.GroupScheme.TorusPointsTensorGalois Langlands.ClassFieldTheory.Local
open scoped CategoryTheory.MonObj MonoidalCategory NumberField
open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Stabilization.Ordinary.Local

universe u

open TorusNorm

/-- At a full place, the tensor characters are the actual algebraic characters
after extension of points, and induce the affine point topology downstairs. -/
def TorusPointTopologyStatement : Prop :=
  ∀ (F E : Type u) [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] [IsGalois F E]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine T.X.left],
    IsSplitTorus (baseChanged F E T).toGrp →
    ∀ (M : Rep.{u} IntegralScalar.{u} (E ≃ₐ[F] E)) (P : FullPlace M),
      letI : P.w.1.asIdeal.LiesOver P.v.asIdeal := P.w.2
      let D := latticeRepresentation F E T
      let K := P.v.adicCompletion F
      let L := P.w.1.adicCompletion E
      letI : TopologicalSpace (affinePoints T.toGrp (CommAlgCat.of F K)) :=
        affinePointsTopologicalSpace T.toGrp (CommAlgCat.of F K)
      ∀ t : (M ⊗ D).ρ.invariants ≃+ Additive (affinePoints T.toGrp (CommAlgCat.of F K)),
        (∀ b, (GaloisPoint.relativeExtend F K L T.toGrp).toAdditive (t b) =
          localEvaluation F E K L T P.dec M P.q b.val) →
        P.characterTopology t =
          inferInstanceAs (TopologicalSpace (Additive (affinePoints T.toGrp (CommAlgCat.of F K)))) ∧
        ∀ (χ : characterLattice (baseChanged F E T)) (x : affinePoints T.toGrp (CommAlgCat.of F K)),
          (tensorCharacter P.q t (latticeForm (baseChanged F E T) χ) (Additive.ofMul x)).toMul =
            splitCharacter F E L T χ (GaloisPoint.relativeExtend F K L T.toGrp x)

end Langlands.Stabilization.Ordinary.Local
