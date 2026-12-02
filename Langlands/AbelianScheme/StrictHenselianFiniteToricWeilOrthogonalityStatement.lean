import Langlands.AbelianScheme.NeronModelSpecialPoints
import Langlands.AbelianScheme.Tate.SplitTorusPrimeAdic
import Langlands.AbelianScheme.Tate.WeilIntegral
import Langlands.AbelianScheme.PolarizedFiniteLevel.QuasiSeparatedDualWitness
import Langlands.AbelianScheme.PolarizedFiniteLevel.CubicPolarizationLocus.MumfordLaws
import Langlands.GroupScheme.ComponentPointQuotient
import Mathlib.RingTheory.Henselian
import Mathlib.FieldTheory.IsSepClosed

/-! # Finite-level Weil pairings of toric points with points of the identity component -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing
open Langlands.AlgebraicGeometry.Picard

namespace Langlands.AbelianScheme

/-- The finite-level form of the inclusion (2.4.6) of Grothendieck's orthogonality theorem.
Let `W` be a strictly Henselian discrete valuation ring with fraction field `L`, let `A` be an
abelian variety over `L` with Néron model `N` over `W`, and let `t` be a monomorphism from a
split torus to the geometric special fibre of `N`. Let `n` be a natural number invertible in
`W`, let `M` be a line bundle on `A` and `λ_M : A → A^∨` its Mumford homomorphism to the dual
abelian scheme built from the quasi-separated dual witness. Let `x` and `y` be `n`-torsion
integral points of `N`, such that the reduction of `x` to the geometric special fibre is the
image under `t` of a point of the torus and the reduction of `y` lies in the identity
component of the geometric special fibre. Then the
level-`n` Weil pairing over `L` of the generic fibre of `x` with the image under `λ_M` of the
generic fibre of `y` is trivial.

The proof of the prerequisite statements `P` on which the dual, the Mumford homomorphism and
the Weil pairing are built is quantified over; it is a proposition, so the statement does not
depend on it. -/
def StrictHenselianFiniteToricWeilOrthogonalityStatement : Prop :=
  ∀ (W L : Type u) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    [HenselianLocalRing W] [IsSepClosed (ResidueField W)]
    [Field L] [Algebra W L] [IsFractionRing W L]
    (A : AbelianScheme (Spec (.of L))) (N : NeronModel W L A) (μ : ℕ)
    (t : GroupScheme.splitTorus.commGroupScheme
        (Spec (.of (AlgebraicClosure (ResidueField W)))) (ULift.{u} (Fin μ)) ⟶
      N.geometricSpecialFibre),
    Mono (CommGroupScheme.hom t) →
    ∀ (n : ℕ), IsUnit (n : W) →
    ∀ (P : PolarizedFiniteLevel.Prerequisites.{u}) (M : LineBundle A.X.left)
      (x y : GroupScheme.Tate.Level N.group.toGrp (Over.mk (𝟙 (Spec (.of W)))) n),
      (∃ z : Over.mk (𝟙 (Spec (.of (AlgebraicClosure (ResidueField W))))) ⟶
          (GroupScheme.splitTorus.commGroupScheme
            (Spec (.of (AlgebraicClosure (ResidueField W)))) (ULift.{u} (Fin μ))).toGrp.X,
        z ≫ (CommGroupScheme.groupHom t).hom.hom =
          N.specialPointsHom (Additive.toMul x).val) →
      N.specialPointsHom (Additive.toMul y).val ∈
        GroupScheme.IdentityComponent.rationalIdentityKernel N.geometricSpecialFibre.toGrp →
      finiteWeilLevelBilinearMap P.preservation P.composition P.unitCoherence
          P.associativity P.comparison P.symmetry P.stability
          (PolarizedFiniteLevel.DualWitness.ofQuasiSeparated A).hasDual
          (PolarizedFiniteLevel.DualWitness.ofQuasiSeparated A).inverseBundle
          (PolarizedFiniteLevel.DualWitness.ofQuasiSeparated A).evaluation
          n (Over.mk (𝟙 (Spec (.of L))))
          (GroupScheme.Tate.pointLevelMap N.genericPointsHom n x)
          (GroupScheme.Tate.levelMap (Over.mk (𝟙 (Spec (.of L))))
            (groupHom (PolarizedFiniteLevel.lineBundleMumford P A
              (PolarizedFiniteLevel.DualWitness.ofQuasiSeparated A) M))
            n (GroupScheme.Tate.pointLevelMap N.genericPointsHom n y)) = 0

end Langlands.AbelianScheme
