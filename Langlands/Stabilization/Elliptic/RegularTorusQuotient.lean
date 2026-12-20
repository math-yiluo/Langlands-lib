import Langlands.Stabilization.Elliptic.KottwitzGroup
import Langlands.GroupScheme.Rational.NumberFieldHasseKernel
import Langlands.GroupScheme.Rational.RootSubgroupStructureStatement

/-! # The torus quotient detecting the relative Hasse kernel -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme
open GroupScheme.AlgebraicFundamentalGroup

set_option autoImplicit false

/-- The part of Kottwitz (1984), Lemma 4.3.1, needed for a maximal torus in
(9.6.3). Only the trivial fibre of the map on Hasse kernels is used. -/
def RegularTorusQuotientStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (a : Choice F G), IsConnectedReductive G → IsSimplyConnected a.derived →
    ∃ (D : CommGroupScheme (Spec (CommRingCat.of F))) (q : G ⟶ D.toGrp) (p : a.torus ⟶ D),
      IsTorus D.toGrp ∧ RelativeRoot.IsFppfQuotient (SubgroupFunctor.range a.derivedInclusion) q ∧
      CommGroupScheme.groupHom p = a.inclusion ≫ q ∧
      (∃ e : a.atChoice (AlgebraicClosure F) ≃ₗ[ℤ]
          cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj D),
        (∀ σ x, e (centreAction a σ x) =
          cocharacterLattice.galoisRepresentation F (AlgebraicClosure F) D σ (e x)) ∧
        ∀ x, e (a.projection (AlgebraicClosure F) x) =
          x ≫ (CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map p) ∧
      ∀ c : NumberFieldHasseKernel F G,
        NumberFieldHasseKernel.map q c = NumberFieldHasseKernel.trivial →
        c = NumberFieldHasseKernel.trivial

end Langlands.Stabilization.Elliptic
