import Langlands.Ngo.Hitchin.DiscParameter
import Langlands.Ngo.Hitchin.IntegralBoundary

/-! # From tame evaluations of a column norm to global loop classes -/

noncomputable section
universe u w t r v l z
open CategoryTheory AlgebraicGeometry Multiplicative Representation
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.LocalField.TameLaurent

namespace Langlands.Ngo.Hitchin
open Local

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- Compare the tame class map with a degree calculation in a common smooth
model. The norm of a column is specified by its product on the sheets. -/
def TameNormLoopStatement : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] (X Z : Over (Spec (.of k)))
    [IsIntegral X.left] [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
    [GeometricallyConnected X.hom] [IsIntegral Z.left] [IsProper Z.hom]
    [SmoothOfRelativeDimension 1 Z.hom] (p : Z ⟶ X) [IsFinite p.left] [Flat p.left]
    [LocallyOfFinitePresentation p.left] {K : CommGroupScheme X.left}
    (D : NeutralKernel.Support (X := X) K) (v : D.bad) (d : D.Disc v)
    (y : Z.left) (hy : IsClosed {y}), p.left y = v.val →
  ∀ (J : CommGroupScheme X.left) [IsAffineHom J.X.hom] [Smooth J.X.hom]
    (E : UnitRestriction p.left J) (u : d.loops J), d.IsParameter p E y hy u →
  ∀ {I : Type w} [Fintype I] {N : Type t} [AddCommGroup N]
    {B G H : CommGroupScheme X.left} [IsAffineHom B.X.hom] [Smooth B.X.hom]
    [IsAffineHom G.X.hom] [Smooth G.X.hom] [IsAffineHom H.X.hom] [Smooth H.X.hom]
    (U : PowerCoordinates J B I) (b : Module.Basis I ℤ N)
    (i : G ⟶ K) (j : G ⟶ H) (q : B ⟶ H) (f : N →+ picardComponents X G),
    Function.Injective (picardComponentsMap X j) →
    (∀ n, picardComponentsMap X j (f n) =
      picardComponentsMap X q ((U.latticeDegree (E.modificationDegree p) b).symm n)) →
  ∀ {L : Type r} [Field L] [Algebra (LaurentSeries k) L] [Algebra (PowerSeries k) L]
    [IsScalarTower (PowerSeries k) (LaurentSeries k) L] [FiniteDimensional (LaurentSeries k) L]
    (c : Coordinates k L) (ζ : kˣ) (σ : L ≃ₐ[LaurentSeries k] L), IsGenerator c ζ σ →
  ∀ {W : Type v} [Group W] [Fintype W] (h : W) (a : W → Lˣ),
    orderOf h = Module.finrank (LaurentSeries k) L →
    (∀ g, a (h * g) = Units.map σ.toMonoidHom (a g)) →
    (tameOrder c (a 1)).toAdd = 1 → (∀ g, g ∉ Subgroup.zpowers h → tameOrder c (a g) = 1) →
  ∀ {M : Type l} [AddCommGroup M] [Module.Free ℤ M] (s : Module.End ℤ M)
    (e : N →ₗ[ℤ] M →ₗ[ℤ] ℤ) (α : Representation ℤ W N),
    s ^ Module.finrank (LaurentSeries k) L = 1 → (∀ n x, e (α h n) (s x) = e n x) →
  ∀ (ev : d.loops H →* (Multiplicative M →* Lˣ)),
    (∀ n x, ev (d.changeGroup (U.column b n ≫ q) u) (ofAdd x) =
      ∏ g, a g ^ e (α g n) x) →
    (∀ z, tameNeutral c s (ev z) → ∃ t, z = sectionLoop (d.model H) t) →
  ∀ {A : Type z} [Group A] (ρ : Representation ℤ A N)
    (val : d.loops K →* Multiplicative ρ.Coinvariants),
    (∀ x : d.loops G, ∀ n, val (d.changeGroup i x) = ofAdd (Coinvariants.mk ρ n) →
      tameRepresents c ζ s (ev (d.changeGroup j x)) (e n)) →
    d.ComputesLoopClasses i ρ val f

end Langlands.Ngo.Hitchin
