import Langlands.Endoscopy.LieKernel.Comparison

/-! # Inversion, equivariance and changes of additive measure -/

namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology MeasureTheory HarmonicAnalysis
open HarmonicAnalysis.UnitConjugation
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

/-- The additive self-dual measure changes by the square root of the full
modulus when the second slot of the bicharacter changes by an automorphism. -/
def SelfDualChangeStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {V : Type u} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [TopologicalSpace V] [IsModuleTopology F V] [MeasurableSpace V] [BorelSpace V]
    (ψ ψ' : UnitaryAdditiveCharacter F) (B B' : LinearMap.BilinForm F V),
    B.IsSymm → B.Nondegenerate → B'.IsSymm → B'.Nondegenerate →
    ∀ τ : V ≃ₗ[F] V, (∀ x y, ψ'.complex (B' x y) = ψ.complex (B x (τ y))) →
      selfDualMeasure (pairingCharacter ψ' B') =
        ENNReal.ofReal (Real.sqrt (LocalField.residueNormalizedAbsoluteValue F
          (LinearEquiv.det τ : F))) • selfDualMeasure (pairingCharacter ψ B)

/-- Fourier inversion and the precise actions on the self-dual measure and tests. -/
def TestFourierStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (ψ : UnitaryAdditiveCharacter F) (P : Kernel G ψ),
    P.dx.IsAddHaarMeasure ∧
    (∀ f : SchwartzBruhat (Space G), ∀ x, (P.hat f).val x =
      ∫ y, ψ.complex (P.pairing.form y x) * f.val y ∂P.dx) ∧
    (∀ f : SchwartzBruhat (Space G), ∀ x, (P.hat (P.hat f)).val x = f.val (-x)) ∧
    (∀ s : Fˣ, ∀ f : SchwartzBruhat (Space G), ∃ h : SchwartzBruhat (Space G),
      (∀ x, h.val x = f.val (s⁻¹ • x)) ∧
      ∀ x, (P.hat h).val x =
        (LocalField.residueNormalizedAbsoluteValue F (s : F) : ℂ) ^ Module.finrank F (Space G) *
          (P.hat f).val (s • x)) ∧
    (∀ g : rationalPoints G, P.dx.map (fun x => g • x) = P.dx ∧
      ∀ f : SchwartzBruhat (Space G), ∃ h : SchwartzBruhat (Space G),
        (∀ x, h.val x = f.val (g⁻¹ • x)) ∧ ∀ x, (P.hat h).val x = (P.hat f).val (g⁻¹ • x)) ∧
    (∀ (ψ' : UnitaryAdditiveCharacter F) (Q : Kernel G ψ') (τ : Space G ≃ₗ[F] Space G),
      (∀ x y, ψ'.complex (Q.pairing.form x y) = ψ.complex (P.pairing.form x (τ y))) →
      ∀ f : SchwartzBruhat (Space G), ∀ x, (Q.hat f).val x =
        (Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (LinearEquiv.det τ : F)) : ℂ) *
          (P.hat f).val (τ x))

/-- The measure change applies to the whole Lie algebra and to its Cartans. -/
def FourierStatement : Prop := SelfDualChangeStatement.{u} ∧ TestFourierStatement.{u}

end Langlands.Endoscopy.LieKernel
