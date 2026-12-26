import Langlands.Endoscopy.CoTempered.OrderedConnected

/-! # Deforming the unextended maps in chosen Levi coordinates -/

noncomputable section
open CategoryTheory
namespace Langlands.Endoscopy.CoTempered
open Aubert.General.RationalPointFamily OrderedConnected
universe g r

namespace OrderedCoefficients
set_option maxHeartbeats 2200000

variable {F G : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Group G] [TopologicalSpace G]

/-- The analytic families, before bounding the rank of their common source. -/
def Varies {X Y : SmoothRep.{0,g,max (g+1) r} ℂ G} (f k : X ⟶ Y) : Prop :=
  ∃ (ρ : ℂ → Representation ℂ G X) (σ : ℂ → Representation ℂ G Y),
    ρ 0 = X.representation ∧ σ 0 = Y.representation ∧ GenericallyIrreducible ρ σ ∧
    ∃ T U : RegularFamily ρ σ,
      T.op 0 = (SmoothRep.hom f).toLinearMap ∧ U.op 0 = (SmoothRep.hom k).toLinearMap

variable [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {E : RationalRealization F G} {W V : FinRep.{g,r} G} (C : Models E W V)

/-- The extensions and two independently chosen identifications of Levi
duals. Only the original inducing pair has a signed class hypothesis in `C`. -/
structure Coordinates where
  X : FinRep.{g,r} C.L
  τw : FinRep.{g,r} C.L
  Yt : FinRep.{g,r} G
  a : Yt ≅ (C.P.realizedInductionAction C.e).obj X
  f : X ≅ C.Y
  f' : τw ≅ C.τ
  u : (C.P.realizeLevi C.e).aubertAction.obj X ≅ τw
  v : (C.P.realizeLevi C.e).aubertAction.obj C.Y ≅ C.τ

/-- Remove the actual extensions. Use `v` and `u` to identify the source
and target of the dual map. -/
def Test (h : RationalAubertOppositeInductionStatement.{g,r}) (R : W ⟶ W) (A : V ⟶ V)
    (S : Coordinates C) : Prop :=
  let N := C.P.realizedOppositeInductionIso C.e h
  let b := inducedDualModelIso N C.b S.v ≪≫ C.μ.symm
  let a := inducedDualModelIso N S.a S.u
  let e := S.a ≪≫ (C.P.realizedInductionAction C.e).mapIso S.f ≪≫ C.b.symm
  Varies.{g,r} (dualMap E.aubertAction b a (R ≫ e.inv)).hom
    (A ≫ C.μ.hom ≫ (C.P.realizedOppositeInductionAction C.e).map S.f'.inv).hom

end OrderedCoefficients

set_option maxHeartbeats 2600000 in
/-- In the connected comparison one signed Levi computation suffices.
Regularity can be tested with any one choice of dual identifications. -/
def OrderedCoefficientsStatement : Prop :=
  ∀ {F G : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Group G] [TopologicalSpace G]
    (E : RationalRealization F G),
    (∀ X : FinRep.{g,r} G, Module.rank ℂ X.obj ≤ Cardinal.aleph0) ∧
    (∀ X Y A B : FinRep.{g,r} G, E.IsAubertDual Y.obj B.obj →
      Y.obj.IsIrreducible ∧ B.obj.IsIrreducible ∧
      ∀ (_ : X ≅ Y) (_ : A ≅ B), E.IsAubertDual X.obj A.obj) ∧
    ∀ [LocallyCompactSpace G] [NonarchimedeanGroup G]
      {W V : FinRep.{g,r} G} (C : Models E W V)
      (h : RationalAubertOppositeInductionStatement.{g,r}) (R : W ⟶ W) (A : V ⟶ V),
      C.Regular h R A ↔ R ≠ 0 ∧ A ≠ 0 ∧ ∃ S, OrderedCoefficients.Test C h R A S

end Langlands.Endoscopy.CoTempered
