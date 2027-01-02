import Langlands.Ngo.Local.DiscArc
import Langlands.Ngo.Local.CameralArc
import Langlands.Ngo.ChevalleyRestriction
import Langlands.Ngo.ToralCentralizer
import Langlands.Ngo.ToralDilation

/-! # The cameral lift of a toral representative -/

universe u
open AlgebraicGeometry CategoryTheory Langlands.GroupScheme Langlands.GroupScheme.Lie

namespace Langlands.Ngo.Local

/-- A chosen toral representative over the geometric generic point gives a
free cameral lift over the coefficient field, with the prescribed character
coordinates, if the discriminant is generically nonzero. -/
def DiscToralCameralStatement : Prop :=
  ∀ {k M : Type u} [Field k] [Field M] [Algebra k M] [IsAlgClosed M]
    [Algebra k (GeometricClosure M)] [IsScalarTower k M (GeometricClosure M)]
    [IsScalarTower k (PowerSeries M) (GeometricClosure M)]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {p : SplitPinning G} {χ : vectorScheme G ⟶ toralBase k p.rootDatum},
    GoodCharacteristic k p.base → IsCharacteristicMap p χ →
    ∀ (Y : Additive (lieKernel G (PowerSeries M)))
      (a : toralInvariants k p.rootDatum →ₐ[k] PowerSeries M),
      vectorPoints G (PowerSeries M) Y ≫ χ = toralBasePoints k p.rootDatum _ a →
      a (rootDiscriminant k p.rootDatum) ≠ 0 →
      let Ω := GeometricClosure M
      let i := IsScalarTower.toAlgHom k (PowerSeries M) Ω
      ∀ (ξ : lieKernel p.torus.toGrp Ω) (g : AffinePoints G Ω),
        adjoint G Ω g (toralVector p ξ) = lieKernelMapLinear G i Y →
        ∃ x : toralAlgebra M (characterLattice p.torus) →ₐ[M] Ω,
          HasFreeOrbit (LaurentSeries M) (toralAction M p.rootDatum) x ∧
          IsCameralLift (extendArc a) x ∧
          ∀ m, x (toralLinear M m) = (characterValue m ξ.val : DualNumber Ω).snd

end Langlands.Ngo.Local
