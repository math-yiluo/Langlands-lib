import Langlands.Endoscopy.LieKernel.Analysis

/-! # Stationary phase on a regular adjoint orbit -/

namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology HarmonicAnalysis
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

/-- For fixed regular arguments and large scalar dilation, sum the positive
phases at the rational conjugates in the second Cartan, with Weil indices
of the Hessians on the quotient by that Cartan. -/
def StationaryPhaseStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (ψ : UnitaryAdditiveCharacter F) (P : Kernel G ψ),
    P.IsKernel → ∀ x y : Space G, Regular G x → Regular G y →
      let V := Space G ⧸ Cartan G y
      let π := (Cartan G y).mkQ
      ∃ (S : Finset (Space G)) (q : Space G → LinearMap.BilinForm F V),
        (∀ z, z ∈ S ↔ z ∈ Cartan G y ∧ ∃ g : rationalPoints G, g • x = z) ∧
        (∀ z ∈ S, (q z).IsSymm ∧ (q z).Nondegenerate ∧
          ∀ h k : Space G, q z (π h) (π k) = P.pairing.form ⁅h, z⁆ ⁅y, k⁆) ∧
        ∃ R : ℝ, 0 < R ∧ ∀ a : F, R < LocalField.residueNormalizedAbsoluteValue F a →
          P.iHat (a • x) y = P.iHat x (a • y) ∧
          P.iHat x (a • y) = ∑ z ∈ S,
            Theta.weilIndex (fun v : V => ψ.complex (a * q z v v / 2)) *
              ψ.complex (a * P.pairing.form z y)

end Langlands.Endoscopy.LieKernel
