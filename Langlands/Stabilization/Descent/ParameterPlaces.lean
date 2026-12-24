import Langlands.Stabilization.Descent.ParameterReduction

/-! # The two sets of bad places attached to a stable parameter -/

noncomputable section

namespace Langlands.Stabilization.Descent.GeometricCoefficients

open Global StableParameters StableCorrespondence

universe u

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}

namespace Input.Parameters

abbrev LocalBar (v : FinitePlace F) := AlgebraicClosure (Geometric.AtPlace F (.inr v))

/-- Units in the ring of integers of the algebraic closure of the completion. -/
def LocalUnit (v : FinitePlace F) (z : LocalBar v) : Prop :=
  letI : ValuativeRel (Geometric.AtPlace F (.inr v)) := FiniteCompletion.valuativeRel v
  letI : IsNonarchimedeanLocalField (Geometric.AtPlace F (.inr v)) :=
    FiniteCompletion.isNonarchimedeanLocalField v
  LocalGalois.localClosureValuation (Geometric.AtPlace F (.inr v)) z = 1

/-- The unit and reduction tests (nr1)–(nr2). The second sign occurs for
roots of type two or three. -/
def GoodRoot (v : FinitePlace F) (z : LocalBar v) (both : Prop) : Prop :=
  LocalUnit v z ∧ (z ≠ 1 → LocalUnit v (z - 1)) ∧
    (both → z ≠ -1 → LocalUnit v (z + 1))

variable {A : Input F V} (P : A.Parameters)

/-- Pinned parameter coordinates at the remaining finite places. -/
structure Outside where
  target : ∀ v : FinitePlace F, Coordinates (Geometric.AtPlace F (.inr v))
  restriction : ∀ v, Change P.source (target v)
  isRestriction : ∀ v, (restriction v).IsRestriction
  galois : ∀ v, (restriction v).restrict =
    (A.X.base.G.localization (.inr v)).closure.res.toMonoidHom
  typeTwo : ∀ v, (target v).Root → Prop
  disjoint : ∀ v α, typeTwo v α → ¬ (target v).typeThree α
  chi : ∀ v, ↥(atCompletion A.X.space (.inr v)).Class ↪ Stab (target v)

namespace Outside

variable {P} (R : P.Outside)

/-- All root values from representatives of the local parameter. -/
def RootValue (v : FinitePlace F) (x : P.Param) (z : LocalBar v) (both : Prop) : Prop :=
  ∃ (p : Pair (R.target v)) (t : (R.target v).T) (e : (R.target v).E)
    (α : (R.target v).Root), p.classOf = (R.restriction v).onStab x ∧
    (R.target v).present t e = p.mu ∧ ((R.target v).norm α t).val = z ∧
    (both ↔ R.typeTwo v α ∨ (R.target v).typeThree α)

/-- `S(X) ⊆ V` for a level system with the ramified places already in `V`. -/
def Good (x : P.Param) : Prop :=
  ∀ v : FinitePlace F, (Sum.inr v : Place F) ∉ V →
    ∀ z b, R.RootValue v x z b → GoodRoot v z b

/-- `S(X,K) ⊆ V`, using VII.1.6(i),(ii) for the last two tests. -/
def GoodLevel (x : P.Param) : Prop :=
  R.Good x ∧ ∀ (v : FinitePlace F) (h : (Sum.inr v : Place F) ∉ V),
    ∃ a : (atCompletion A.X.space (.inr v)).Point, a.val ∈ A.levelSet v h ∧
      R.chi v ⟨_, Set.mem_range_self a⟩ = (R.restriction v).onStab x

end Outside

end Input.Parameters

namespace System.Parameters

open Input.Parameters

variable {S : System.{u} F V} (P : S.Parameters)

abbrev Places := ∀ i, (P.data i).Outside

/-- The root relation in the proof of VII.1.7(3). Endoscopic roots have
type one. A doubled norm can only arise from type two or three. -/
def RootComparison (R : P.Places) : Prop :=
  ∀ i j y (v : FinitePlace F), (Sum.inr v : Place F) ∉ V →
    ∀ z b, (R (S.child i j).val).RootValue v y z b → ¬ b ∧
    ∃ w c, (R i).RootValue v ((P.norm i j).onStab y) w c ∧ (z = w ∨ c ∧ z = w ^ 2)

/-- The inclusion of bad places used in VII.3.3 and VII.3.4. -/
def ParameterPlacesStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (V : Finset (Place F)) (S : System.{u} F V)
    (P : S.Parameters) (R : P.Places), P.RootComparison R →
    ∀ i j y, (R i).Good ((P.norm i j).onStab y) → (R (S.child i j).val).Good y

end System.Parameters

end Langlands.Stabilization.Descent.GeometricCoefficients
