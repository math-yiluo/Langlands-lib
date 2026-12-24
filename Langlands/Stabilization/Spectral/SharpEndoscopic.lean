import Langlands.Stabilization.Spectral.SharpLevels

/-! # Selection of a global endoscopic character by the sharp projection -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Spectral

open Global GroupScheme

universe w z

namespace Sharp

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D : AdelicTwist F G} {A : GlobalAction.{w} D} {M : Type z} [AddCommGroup M] [Module ℂ M]
  {T : TraceAction A M} {ram r : Finset (Place F)}

/-- The automorphic extension attached to one datum and its local
transfer indices. At a ramified place of the datum outside the ramification
set of the ambient space the transferred unit vanishes. -/
structure EndoscopicCharacter (B : TensorSystem T ram) (r : Finset (Place F)) where
  character : A.C r
  index : ∀ u, (A.diagram u).E
  component : ∀ u, A.component character u = ((B.transfer u).omegaSharp (index u)).val
  ramified : ∀ u ∈ r, u ∉ ram → (B.transfer u).T (B.unit u) (index u) = 0

variable {B : TensorSystem T ram}

/-- The functional on a pure tensor factors through the local transfer at
each displayed place once the datum is unramified outside the level. -/
def EndoscopicCharacter.FactorsThrough (E : EndoscopicCharacter B r)
    (L : M →ₗ[ℂ] ℂ) : Prop :=
  ∀ V, ram ⊆ V → r ⊆ V → ∀ (f : A.Factors V) (u : V),
    (B.transfer u).T (f u) (E.index u) = 0 → L (B.tensor V f) = 0

end Sharp

open Sharp

/-- The contribution of one datum in MW X.8.1(7) and (8), including
the vanishing of extra data introduced by the enlargement of the level. -/
def SharpEndoscopicStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] {D : AdelicTwist F G} {A : GlobalAction.{w} D}
    {M : Type z} [AddCommGroup M] [Module ℂ M] {T : TraceAction A M}
    {ram r : Finset (Place F)} {B : TensorSystem T ram}
    (E : EndoscopicCharacter B r) (L : M →ₗ[ℂ] ℂ), E.FactorsThrough L →
    ∀ {V U : Finset (Place F)}, ram ⊆ V → V ⊆ U → A.Large V → ∀ f : A.Factors V,
    (¬ r ⊆ V → L (B.tensor V f) = 0) ∧
    (∀ (u : V) a, L (T.act (A.single u a) (B.tensor V f)) =
      (A.component E.character u a : ℂ)⁻¹ * L (B.tensor V f)) ∧
    (∀ χ : A.C V, L (B.tensor V (B.globalProject χ f)) =
      if E.character.val = χ.val then L (B.tensor V f) else 0) ∧
    (L (B.tensor V f) = ∑' χ : A.C V, L (B.tensor V (B.globalProject χ f))) ∧
    ∀ χ : A.C V, L (B.tensor V (B.globalProject χ f)) =
      L (B.tensor U (B.globalProject χ (GlobalAction.enlarge B.unit U f)))

end Langlands.Stabilization.Spectral

#check Langlands.Stabilization.Spectral.SharpEndoscopicStatement
