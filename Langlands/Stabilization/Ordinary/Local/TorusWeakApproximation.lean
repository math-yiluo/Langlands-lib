import Langlands.Stabilization.Ordinary.Local.TorusPointTopology
import Langlands.Stabilization.Ordinary.Local.TorusAuxiliaryPlace

/-! # Simultaneous approximation for a torus with a spare full place -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open Langlands.GroupScheme.TorusPointsTensorGalois Langlands.Global.AdelicFunctoriality
open scoped CategoryTheory.MonObj NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Stabilization.Ordinary.Local

universe u z

/-- The diagonal of a torus is dense in the product at finitely many
full decomposition places if another finite full place is available. -/
def TorusWeakApproximationStatement : Prop :=
  ∀ (F E : Type u) [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] [IsGalois F E]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine T.X.left],
    IsSplitTorus (baseChanged F E T).toGrp →
    ∀ (I : Type z) [Finite I] (v : I → FinitePlace F) (w : ∀ i, FinitePlacesAbove E (v i))
      (a : FinitePlace F) (b : FinitePlacesAbove E a),
      (∀ i, ∀ w' : FinitePlacesAbove E (v i), w' = w i) →
      (∀ b' : FinitePlacesAbove E a, b' = b) →
      Function.Injective (fun i => (w i).val) → (∀ i, (w i).val ≠ b.val) →
      letI : ∀ i, TopologicalSpace (affinePoints T.toGrp (CommAlgCat.of F ((v i).adicCompletion F))) :=
        fun i => affinePointsTopologicalSpace T.toGrp (CommAlgCat.of F ((v i).adicCompletion F))
      DenseRange (fun y : affinePoints T.toGrp (CommAlgCat.of F F) =>
        fun i => GaloisPoint.extend F ((v i).adicCompletion F) T.toGrp y)

end Langlands.Stabilization.Ordinary.Local
