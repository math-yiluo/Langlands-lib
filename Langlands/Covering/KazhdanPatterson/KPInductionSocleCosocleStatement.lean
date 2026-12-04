import Langlands.Covering.KazhdanPatterson.OppositeCoverParabolic
import Langlands.Representation.Filtration.MultiplicityStatement

/-! # Socle of induction and cosocle of opposite induction from Jacquet multiplicity one

The analogue of Mínguez, Lemme 2.3, for central covers of `GL_r(F)` by `μ_n(F)`: its submodule
case, and its quotient case with the standard and opposite parabolics exchanged. -/

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

/-- The analogue of Mínguez, Lemme 2.3, for a central cover `σ` of `GL_r(F)` by `μ_n(F)` with
local split data `D`, a faithful coefficient character `ε` and a block shape `B` of `r`: its
submodule case, and its quotient case with the standard and opposite parabolics exchanged. Let
`τ` be an irreducible genuine representation of the covered standard Levi of `B`.

1. If `τ` occurs with Jordan–Hölder multiplicity one in the normalized Jacquet module along `B`
   of its normalized induction `i_B(τ)`, then `i_B(τ)` has an irreducible subrepresentation,
   every irreducible subrepresentation of `i_B(τ)` is isomorphic to it, and it occurs in
   `i_B(τ)` with multiplicity one.
2. If `τ` occurs with Jordan–Hölder multiplicity one in the normalized Jacquet module along `B`
   of the normalized induction `ī_B(τ)` along the opposite parabolic, then `ī_B(τ)` has an
   irreducible quotient, every irreducible quotient of `ī_B(τ)` is isomorphic to it, and it
   occurs in `ī_B(τ)` with multiplicity one. -/
def KPInductionSocleCosocleOfJacquetMultiplicityOneStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r n : ℕ) (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (B : BlockShape r)
    (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B),
    letI := D.topology
    τ.obj.IsIrreducible →
    (let I := (kpNormalizedInduction σ D hn ε B).obj τ;
      HasJordanHolderMultiplicity ((kpNormalizedJacquet σ D hn ε B).obj I).obj.obj τ.obj.obj 1 →
      ∃ X : SmoothRep.{0, u, u} ℂ σ.Extension,
        X.IsIrreducible ∧ X.IsSubrepresentation I.obj ∧
          (∀ Y : SmoothRep.{0, u, u} ℂ σ.Extension,
            Y.IsIrreducible → Y.IsSubrepresentation I.obj → Nonempty (Y ≅ X)) ∧
          HasJordanHolderMultiplicity I.obj.obj X.obj 1) ∧
    (let Ī := (kpOppositeNormalizedInduction σ D hn ε B).obj τ;
      HasJordanHolderMultiplicity ((kpNormalizedJacquet σ D hn ε B).obj Ī).obj.obj τ.obj.obj 1 →
      ∃ X : SmoothRep.{0, u, u} ℂ σ.Extension,
        X.IsIrreducible ∧ X.IsQuotient Ī.obj ∧
          (∀ Y : SmoothRep.{0, u, u} ℂ σ.Extension,
            Y.IsIrreducible → Y.IsQuotient Ī.obj → Nonempty (Y ≅ X)) ∧
          HasJordanHolderMultiplicity Ī.obj.obj X.obj 1)

end Langlands.KazhdanPatterson
