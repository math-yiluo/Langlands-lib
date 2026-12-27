import Langlands.Stabilization.Ordinary.Local.TorusRationalCharacters
import Mathlib.Topology.Metrizable.Basic

/-! # Continuous functions of character values at a retained place -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.GroupScheme.TorusPointsTensorGalois
open scoped CategoryTheory.MonObj

noncomputable section

namespace Langlands.Stabilization.Ordinary.Local

universe u

open TorusNorm

/-- Character coordinates of a point over `K`, evaluated after extension to
a field `L` which also contains the splitting field `E`. -/
def TorusNorm.characterValuesAt (F E K L : Type u) [Field F] [Field E] [Field K] [Field L]
    [Algebra F E] [Algebra F K] [Algebra F L] [Algebra E L] [Algebra K L]
    [IsScalarTower F E L] [IsScalarTower F K L] (T : CommGroupScheme (Spec (CommRingCat.of F))) :
    affinePoints T.toGrp (CommAlgCat.of F K) → characterLattice (baseChanged F E T) → Lˣ :=
  fun x χ => splitCharacter F E L T χ (GaloisPoint.relativeExtend F K L T.toGrp x)

/-- Local torus points embed as a closed subspace of the tuples of character
values. On any specified locus of tuples one can extend complex functions
continuously from the corresponding points. -/
def TorusCharacterExtensionStatement : Prop :=
  ∀ (F E K L : Type u) [Field F] [Field E] [Field K] [Field L]
    [Algebra F E] [Algebra F K] [Algebra F L] [Algebra E L] [Algebra K L]
    [IsScalarTower F E L] [IsScalarTower F K L]
    [TopologicalSpace K] [TopologicalSpace L] [IsTopologicalRing L]
    [TopologicalSpace.MetrizableSpace Lˣ] (T : CommGroupScheme (Spec (CommRingCat.of F)))
    [IsAffine T.X.left], IsSplitTorus (baseChanged F E T).toGrp →
    Topology.IsClosedEmbedding (algebraMap K L) →
    letI := affinePointsTopologicalSpace T.toGrp (CommAlgCat.of F K)
    let j := characterValuesAt F E K L T
    Topology.IsClosedEmbedding j ∧
    (∀ y χ, j (GaloisPoint.extend F K T.toGrp y) χ =
      Units.map (algebraMap E L).toMonoidHom (rationalCharacter F E T χ y)) ∧
    ∀ (B : Set (characterLattice (baseChanged F E T) → Lˣ))
      (f : affinePoints T.toGrp (CommAlgCat.of F K) → ℂ), ContinuousOn f (j ⁻¹' B) →
      ∃ g : (characterLattice (baseChanged F E T) → Lˣ) → ℂ,
        ContinuousOn g B ∧ ∀ x, j x ∈ B → g (j x) = f x

end Langlands.Stabilization.Ordinary.Local
