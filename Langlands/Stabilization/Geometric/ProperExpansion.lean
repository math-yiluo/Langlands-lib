import Langlands.Stabilization.Geometric.Localization

/-! Regrouping the proper terms in the geometric expansions. -/

noncomputable section

open Langlands.Global

universe u v w r

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
    {T : GeometricTests ζ V} {D : DistributionBasis ζ V T}

/-- Boundedness of the inverse correspondence on semisimple parts. -/
def AuxiliaryTransfer.BoundedPreimages (E : AuxiliaryTransfer D) : Prop :=
  ∀ X, T.Bounded X → ∃ Y, E.tests.Bounded Y ∧
    ∀ d δ, E.image d = some δ → ¬ Disjoint X (ζ.locus V δ.1) →
      ¬ Disjoint Y (E.character.locus V d.val.1)

namespace CoefficientFamilies

variable (C : CoefficientFamilies D)

/-- The support hypothesis on the inductively given stable coordinates. -/
def LowerDiscrete (k : GeometricRange) : Prop :=
  ∀ e, ∀ Y, (C.proper.aux e).tests.Bounded Y →
    {d : ↥(C.proper.aux e).basis.Δ | C.lower k ⟨e, d⟩ ≠ 0 ∧
      ¬ Disjoint Y ((C.proper.aux e).character.locus V d.val.1)}.Finite

/-- An individual summand in the stable expansion on a smaller group. -/
def lowerTerm (k : GeometricRange) (e : C.proper.reps.Index)
    (g : (C.proper.aux e).tests.space) (d : ↥(C.proper.aux e).basis.Δ) : ℂ :=
  C.lower k ⟨e, d⟩ * (C.proper.aux e).basis.endoscopic d.val g

/-- Evaluation of that expansion before multiplication by the global weight. -/
def lowerForm (k : GeometricRange) (e : C.proper.reps.Index)
    (g : (C.proper.aux e).tests.space) : ℂ :=
  ∑ᶠ d, C.lowerTerm k e g d

end CoefficientFamilies

/-- Finiteness and the proper endoscopic contribution of (7.5) and (7.6). -/
def ProperExpansionStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
    {T : GeometricTests ζ V} {D : DistributionBasis ζ V T}
    (C : CoefficientFamilies.{u,v,w,r} D) (k : GeometricRange),
    C.LowerDiscrete k →
    (∀ e, (C.proper.aux e).BoundedPreimages) →
    T.LocallyFinite {p | C.lowerFibre k p ≠ 0} ∧
    D.FiniteOnSupports (C.properSum k) ∧
    (∀ e, (∀ g, (Function.support (C.lowerTerm k e g)).Finite) ∧
      (∀ g ∈ (C.proper.aux e).basis.stablyNull, C.lowerForm k e g = 0) ∧
      ∀ a : ℂ, ∀ g h, C.lowerForm k e (a • g + h) =
        a * C.lowerForm k e g + C.lowerForm k e h) ∧
    (C.proper.Matches → ∀ (f : T.space) (g : ∀ e, (C.proper.aux e).tests.space),
      (∀ e, (C.proper.aux e).Match f (g e)) →
      D.blockSum (C.properSum k) f =
        ∑ᶠ e, ((C.proper.aux e).weight : ℂ) * C.lowerForm k e (g e))

end Langlands.Stabilization.Geometric
