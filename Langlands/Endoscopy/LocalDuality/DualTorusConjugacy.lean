import Langlands.Endoscopy.LocalDuality.PinnedDuality
import Langlands.Ngo.Endoscopy.Normalizer

/-! # Equivariance of the dual torus inclusion up to conjugation -/

namespace Langlands.Endoscopy.LocalDuality

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Ngo
open scoped _root_.CategoryTheory.MonObj

/-- For a maximal torus over the ground field, the action of each pinned
Galois automorphism on the dual torus inclusion agrees, up to one inner
automorphism, with dualizing the geometric action on cocharacters. -/
def DualTorusConjugacyStatement : Prop :=
  ∀ (F K : Type) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G)
    (i : T.toGrp ⟶ G) (hi : IsMaximalTorus i),
    haveI := hG.isAffineHom
    haveI := hG.smooth
    let d := maximalPinning F K T hT G hG i hi
    let D := pinningDatum d
    ∀ σ : K ≃ₐ[F] K, ∃ g : DualPoints D, ∀ t : DualTorus D,
      dualPointAction D (pinningStar d σ) (dualSection D t) =
        g * dualSection D (t.comp (torusAction F K T σ⁻¹).toAddMonoidHom.toMultiplicative) * g⁻¹

end Langlands.Endoscopy.LocalDuality
