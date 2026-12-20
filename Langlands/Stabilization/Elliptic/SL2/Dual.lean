import Langlands.Stabilization.Elliptic.KottwitzGroup
import Langlands.Endoscopy.EllipticSL2.Matrix
import Langlands.GroupScheme.Torus.WeilRestrictionNormOneCocharacters
import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension

/-! # The Kottwitz group in the nonsplit rank-one case -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.SL2

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme GroupScheme.AlgebraicFundamentalGroup Endoscopy.EllipticSL2
open Endoscopy.LocalDuality Multiplicative

set_option autoImplicit false

/-- The norm-one torus in simply connected rank one. The Kottwitz subgroup is
the whole fixed group. Its nonidentity point evaluates by parity. -/
def DualStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : F) [Fact (¬ IsSquare d)]
    {G : GroupScheme (Spec (CommRingCat.of F))} (a : Choice F G)
    (_ : a.torus ≅ WeilGm.normOneCommGroupScheme (CommRingCat.of F) (Extension d)),
    IsIso a.scToTorus →
    IsEllipticTorus a ∧ Subsingleton (fixedDual (centreAction a)) ∧
    kottwitzGroup a = ⊤ ∧ Function.Bijective (torusToKottwitz a) ∧
    Nat.card (kottwitzGroup a) = 2 ∧
    ∀ i : Extension d →ₐ[F] AlgebraicClosure F,
      ∃ (w : a.scLattice (AlgebraicClosure F) ≃+ ℤ) (ε : kottwitzGroup a ≃* ℤˣ),
        (∃ σ : Gal(AlgebraicClosure F/F), σ.toAlgHom.comp i ≠ i) ∧
        (∀ (σ : Gal(AlgebraicClosure F/F)) x,
          (σ.toAlgHom.comp i = i → w (scAction a σ x) = w x) ∧
          (σ.toAlgHom.comp i ≠ i → w (scAction a σ x) = -w x)) ∧
        (∀ κ x, ((κ : kottwitzGroup a).val.val (ofAdd x) : ℂ) =
          ((ε κ).val : ℂ) ^ w x) ∧
        (∀ κ : kottwitzGroup a, κ ≠ 1 → ∀ x,
          κ.val.val (ofAdd x) = 1 ↔ Even (w x))

end Langlands.Stabilization.Elliptic.SL2
