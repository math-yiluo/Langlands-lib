import Langlands.Endoscopy.Weighted.DiagramTorsionLift
import Langlands.Endoscopy.Transfer.UnitLemma.TorusCompact

/-! # Conjugating a twisted torus coordinate into the fixed torus points -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Transfer.UnitLemma
open Langlands.GroupScheme CharZeroLocalField Weighted
universe u v

/-- The new coordinate commutes with the twisting element. It detects compactness
in the overgroup and detects prime-to-`p` order in the unramified integral torus. -/
def TorusCoordinateStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (T : CommGroupScheme (Spec (CommRingCat.of F))), IsTorus T.toGrp →
    ∀ (M : IntegralModel ↥𝒪[F] F T.toGrp), IsReductive M.group →
    let K := CommAlgCat.of F (SeparableClosure F)
    letI : TopologicalSpace K := LocalGalois.Separable.sepClosureTopology F
    let A := affinePoints T.toGrp K
    letI : TopologicalSpace A := affinePointsTopologicalSpace T.toGrp K
    let p := residueChar F
    ∀ {H : Type v} [Group H] (j : A →* H), Function.Injective j →
    ∀ (θ : A →* A) (y : H), (∀ t, y * j t = j (θ t) * y) →
    ∀ m : ℕ, 0 < m → p.Coprime m → y ^ m = 1 →
    ∀ t : A, ∃ w r : A, θ r = r ∧
      j t * y = j w * (j r * y) * (j w)⁻¹ ∧ (j t * y) ^ m = (j r) ^ m ∧
      (DiagramTorsion p (j t * y) ↔ r ∈ unramifiedUnit M ∧ DiagramTorsion p r) ∧
      ∀ [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H],
        (Weighted.IsCompactElement (j t * y) ↔ Weighted.IsCompactElement (j r)) ∧
        (IsClosedEmbedding j → (Weighted.IsCompactElement (j t * y) ↔ r ∈ GeometricLie.modelPoints M))

end Langlands.Endoscopy.Transfer.UnitLemma
