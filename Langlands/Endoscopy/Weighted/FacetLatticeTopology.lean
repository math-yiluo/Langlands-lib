import Langlands.Endoscopy.Weighted.FacetReduction
import Langlands.Endoscopy.Weighted.UnipotentPushforward

/-! # Compact open lattices in a facet chart -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open GroupScheme Nonstandard
open scoped GroupScheme.Lie.FieldLie

attribute [local instance] lieSpaceTop

universe i x y r u

/-- Compact openness in the rational Lie algebra, including the fibres of
leading coefficient reduction as subsets of the ambient space. -/
def LatticeTopologyStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} (f : C.Coordinates) (v : ToralPoint D ℚ) (d : ℚ),
    IsOpen (f.lattice v d : Set (RationalLie.Space C.G)) ∧
    IsCompact (f.lattice v d : Set (RationalLie.Space C.G)) ∧
    IsOpen (f.strict v d : Set (RationalLie.Space C.G)) ∧
    IsCompact (f.strict v d : Set (RationalLie.Space C.G)) ∧
    ∀ z : Residues R k,
      let fibre := {X : RationalLie.Space C.G | ∃ hx : X ∈ f.lattice v d,
        f.leading v d ⟨X, hx⟩ = z}
      IsOpen fibre ∧ IsCompact fibre

end Langlands.Endoscopy.Weighted.Facet
