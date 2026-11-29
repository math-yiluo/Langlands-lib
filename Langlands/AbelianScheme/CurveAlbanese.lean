import Langlands.AbelianScheme.Basic

/-! # Smooth proper curves and the Albanese property of a curve -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme

/-- A smooth proper curve over `S` with geometrically connected fibres: the structure
morphism `c : C ⟶ S` is smooth of relative dimension one, proper and geometrically
connected. Over a field this is a complete nonsingular, geometrically connected curve. -/
def IsSmoothProperCurve {S C : Scheme.{u}} (c : C ⟶ S) : Prop :=
  SmoothOfRelativeDimension 1 c ∧ IsProper c ∧ GeometricallyConnected c

/-- The Albanese property of a curve `c : C ⟶ S`, stated without a base point. The abelian
scheme `J` and the `S`-morphism `F : C ×_S C ⟶ J` vanishing on the diagonal have the
universal property: every `S`-morphism `φ` from `C ×_S C` to an abelian scheme `B` that
vanishes on the diagonal is `F` followed by a unique homomorphism `J ⟶ B`. Here "vanishing
on the diagonal" means that the diagonal `C ⟶ C ×_S C` followed by the map equals the
structure morphism of `C` followed by the unit section. For a complete nonsingular curve
of positive genus over a field, the Jacobian `J` with the map `(P₁, P₂) ↦ [P₁] - [P₂]` has
this property (Milne, *Jacobian varieties*, Proposition 6.4 and Remark 6.5). -/
def IsAlbanese {S C : Scheme.{u}} (c : C ⟶ S) (J : AbelianScheme S)
    (F : pullback c c ⟶ J.X.left) : Prop :=
  F ≫ J.X.hom = pullback.fst c c ≫ c ∧ pullback.diagonal c ≫ F = c ≫ η[J.X].left ∧
    ∀ (B : AbelianScheme S) (φ : pullback c c ⟶ B.X.left),
      φ ≫ B.X.hom = pullback.fst c c ≫ c →
      pullback.diagonal c ≫ φ = c ≫ η[B.X].left → ∃! f : J ⟶ B, F ≫ hom f = φ

end Langlands.AbelianScheme
