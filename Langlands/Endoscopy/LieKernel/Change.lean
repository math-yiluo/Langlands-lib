import Langlands.Endoscopy.LieKernel.Analysis

/-! # Variation of the normalized kernel with the pairing, character and measures -/

namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology HarmonicAnalysis
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

/-- The two factors on the Cartans account for the change of the transformed
orbital integral and the change of its integration measure, respectively. -/
def KernelChangeStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (ψ ψ' : UnitaryAdditiveCharacter F)
    (P : Kernel G ψ) (Q : Kernel G ψ'), P.IsKernel → Q.IsKernel →
    (∃! τ : Space G ≃ₗ[F] Space G, ∀ v w,
      ψ'.complex (Q.pairing.form v w) = ψ.complex (P.pairing.form v (τ w))) ∧
    ∀ τ : Space G ≃ₗ[F] Space G, (∀ v w,
      ψ'.complex (Q.pairing.form v w) = ψ.complex (P.pairing.form v (τ w))) →
      (∀ (g : rationalPoints G) x, τ (g • x) = g • τ x) ∧
      ∃ r : Space G → ℝ,
        (∀ x, Regular G x →
          Regular G (τ x) ∧ torus G (τ x) = torus G x ∧ 0 < r x ∧
          (∃ e : Cartan G x ≃ₗ[F] Cartan G x, (∀ v, (e v).val = τ v.val) ∧
            r x = Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (LinearEquiv.det e : F))) ∧
          Q.dZ x = ENNReal.ofReal (r x) • P.dZ x ∧
          r x * lieDiscriminantFactor F (τ x) =
            Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (LinearEquiv.det τ : F)) *
              lieDiscriminantFactor F x) ∧
        ∀ c : Space G → ℝ, (∀ x (hx : Regular G x), 0 < c x ∧
          (Q.measures x hx).dh = ENNReal.ofReal (c x) • (P.measures x hx).dh) →
          ∀ x z, Regular G x → Regular G z →
            Q.iHat x z = (↑(c z * r x / (c x * r z)) : ℂ) * P.iHat (τ x) z

end Langlands.Endoscopy.LieKernel
