import Langlands.Stabilization.Local.Weighted.Expansions.CommutantRestriction
import Langlands.Stabilization.Local.Weighted.Expansions.EllipticCriterion

/-! # Spectral image of the elliptic generators in III.2.4 -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open BaseChange HarmonicAnalysis MeasureTheory

universe u v w

namespace EllipticRestriction

variable {G H D : Type u} [Group G] [Group H] [CommGroup D]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace D]
  {θ : G ≃* G}

/-- A smooth finite-length action with operator at the base point. -/
structure Model (G : Type u) [Group G] [TopologicalSpace G] (θ : G ≃* G) where
  J : SmoothRep.{0,u,v} ℂ G
  adm : J.IsAdmissible
  length : J.HasFiniteLength
  op : J ≃ₗ[ℂ] J
  twist : ∀ g x, op (J.representation g x) = J.representation (θ g) (op x)

/-- An induced model and the tests on its inducing datum. -/
structure Label (G : Type u) [Group G] [TopologicalSpace G] (θ : G ≃* G) where
  model : Model.{u,v} G θ
  test : EllipticTest.{v,u}

/-- One constituent of a comparison of all the rank-one families. -/
def Matches (a b : EllipticTest.{v,u}) : Prop :=
  ∃ (I : Type u) (_ : Fintype I) (S : I → EllipticTest.{v,u}) (j : I),
    Nonempty (a.Comparison S) ∧ S j = b

/-- Identify a diagonal operator in a decomposition by an equivariant
change of coordinates. -/
def Identifies {V : Type v} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ G V}
    {U : V ≃ₗ[ℂ] V} (B : TwistBlocks.{u,v,v,u} π U) (j : B.I) (X : Model.{u,v} G θ) : Prop :=
  ∃ E : (B.rep j).Equiv X.J.representation, E.toLinearEquiv.conj (B.diagonal j) = X.op.toLinearMap

variable (A : TwistExtension θ H D)

/-- The repeated summands obtained from (4) after the normalized changes
of model. Each summand is fixed and carries the same twisted action. -/
def Copies (Y : Model.{u,v} H (.refl H)) (X : Model.{u,v} G θ) (n : ℕ) : Prop :=
  ∃ (U : Y.J ≃ₗ[ℂ] Y.J) (B : TwistBlocks.{u,v,v,u} (Y.J.representation.comp A.i) U),
    U.toLinearMap = (Y.J.representation A.t).comp Y.op.toLinearMap ∧
    Fintype.card B.I = n ∧ ∀ j, B.perm j = j ∧ Identifies B j X

variable {R S : Type w} (up : R → Label.{u,v} H (.refl H)) (down : S → Label.{u,v} G θ)

/-- Decomposition (7) and the identifications of the fixed summands. -/
def Restricts : Prop :=
  ∀ r, ∃ (U : (up r).model.J ≃ₗ[ℂ] (up r).model.J)
    (B : TwistBlocks.{u,v,v,u} ((up r).model.J.representation.comp A.i) U),
    U.toLinearMap = ((up r).model.J.representation A.t).comp (up r).model.op.toLinearMap ∧
    ∀ j ∈ B.fixed, ∃ s, Identifies B j (down s).model ∧ Matches (up r).test (down s).test

/-- The two decompositions (4) and (6) of a common ambient model. -/
def Lifts : Prop :=
  ∀ s, ∃ (Y : Model.{u,v} H (.refl H)) (n : ℕ)
    (B : TwistBlocks.{u,v,v,u} Y.J.representation Y.op),
    0 < n ∧ Copies A Y (down s).model n ∧
    ∀ j ∈ B.fixed, ∃ r, Identifies B j (up r).model ∧ Matches (up r).test (down s).test

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
  [MeasurableSpace H] [BorelSpace H]

def character (dg : Measure G) [dg.IsHaarMeasure] (X : Model.{u,v} G θ) : Distribution G :=
  twistedDistribution dg X.J.representation X.adm X.op.toLinearMap

def ambientSpan (dh : Measure H) [dh.IsHaarMeasure] :
    Submodule ℂ (Submodule.span ℂ (ambientCharacters.{u,v} dh)) :=
  Submodule.span ℂ {δ | ∃ r, (up r).test.Passes ∧ δ.val = character dh (up r).model}

def twistedSpan (dg : Measure G) [dg.IsHaarMeasure] : Submodule ℂ (Distribution G) :=
  Submodule.span ℂ {δ | ∃ s, (down s).test.Passes ∧ δ = character dg (down s).model}

end EllipticRestriction

open EllipticRestriction

/-- Multiplicity (3) and the elliptic span comparison, conditional on the
two block constructions and their rank-one and quotient comparisons. -/
def EllipticRestrictionStatement : Prop :=
  ∀ {G H D : Type u} [Group G] [Group H] [CommGroup D]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace D]
    [IsTopologicalGroup G] [NonarchimedeanGroup H] [T2Space G] [T2Space H]
    [LocallyCompactSpace G] [LocallyCompactSpace H] [SigmaCompactSpace G] [SigmaCompactSpace H]
    [TotallyDisconnectedSpace G] [TotallyDisconnectedSpace H]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H]
    {θ : G ≃* G} (A : TwistExtension θ H D), A.Untwists →
    Finite (D ⧸ (Subgroup.center H).map A.q) →
    ∀ (dg : Measure G) [dg.IsHaarMeasure] (dh : Measure H) [dh.IsHaarMeasure],
    ∃! L : Submodule.span ℂ (ambientCharacters.{u,v} dh) →ₗ[ℂ] Distribution G,
      LinearMap.range L = twistedSpectrum.{u,v} dg θ ∧
      (∀ Y : Model.{u,v} H (.refl H), ∃ (r : IsAdmissible (Y.J.representation.comp A.i))
        (m : character dh Y ∈ Submodule.span ℂ (ambientCharacters.{u,v} dh)),
        L ⟨_, m⟩ = twistedDistribution dg (Y.J.representation.comp A.i) r
          ((Y.J.representation A.t).comp Y.op.toLinearMap) ∧
        ∀ (X : Model.{u,v} G θ) n, Copies A Y X n → L ⟨_, m⟩ = (n : ℂ) • character dg X) ∧
      ∀ {R S : Type w} (up : R → Label.{u,v} H (.refl H)) (down : S → Label.{u,v} G θ),
        Restricts A up down → Lifts A up down →
        Submodule.map L (ambientSpan up dh) = twistedSpan down dg

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.EllipticRestrictionStatement
