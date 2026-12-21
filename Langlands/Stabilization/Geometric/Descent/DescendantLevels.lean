import Langlands.Stabilization.Geometric.Descent.Hyperspecial
import Langlands.Stabilization.Geometric.Admissibility
import Langlands.GroupScheme.Absolute.SolvableSemisimpleCentralizer.PointRigidity

/-! # Admissibility and hyperspecial intersections away from the specified places -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

open GroupScheme Global Global.AdelicGroupPoints

section Conjugators

variable {F : Type u} [Field F] [NumberField F] {G Q : GroupScheme (Spec (CommRingCat.of F))}
  {Z : CommGroupScheme (Spec (CommRingCat.of F))} {i : Z.toGrp ⟶ G} {q : G ⟶ Q}

/-- A choice of conjugator for (1.5), tested on the projection in the quotient. -/
def CarriesOutside (q : G ⟶ Q) (S : Finset (Place F)) (K : Levels G)
    (x : rationalPoints Q) (g : AdelicGroupPoints F G) : Prop :=
  ConjugatesOutside S (quotientLevels q K) x (AdelicGroupPoints.map F G Q q g)

/-- The nonvanishing test provides an upstairs choice with finite support when
`x` belongs to the projected levels at almost all places. -/
theorem CentralQuotient.carriesOutside_of_weight (h : CentralQuotient i q)
    (S : Finset (Place F)) (K : Levels G) (x : rationalPoints Q)
    (hint : ∀ᶠ v in cofinite, localSection x v ∈ quotientLevels q K v)
    (hwt : invariantWeight h.target S (quotientLevels q K) x ≠ 0) :
    ∃ g : AdelicGroupPoints F G, (∀ᶠ v in cofinite, atPlace F G v g = 1) ∧
      CarriesOutside q S K x g := by
  obtain ⟨_, g, hg⟩ := (invariantWeight_ne_zero_iff _ _ _ _).mp hwt
  exact h.exists_conjugator S _ x hint g hg

/-- The second conjugator differs from the first by a left level factor and a
right descendant factor at the indicated place. -/
def FactorsAt (hQ : IsConnectedReductive Q) (x : rationalPoints Q) (q : G ⟶ Q)
    (K : Levels G) (g g' : AdelicGroupPoints F G) (v : Place F) : Prop :=
  ∃ k ∈ K v, ∃ a : PlaceGroupPoints F (descendant hQ x q) v,
    atPlace F G v g' = k * atPlace F G v g *
      (descendant hQ x q).affinePointsTarget (descendantι hQ x q) (placeCompletion F v) a

theorem FactorsAt.conjugate {hQ : IsConnectedReductive Q} {x : rationalPoints Q}
    {K : Levels G} {g g' : AdelicGroupPoints F G} {v : Place F}
    (h : FactorsAt hQ x q K g g' v) :
    ∃ a : PlaceGroupPoints F (descendant hQ x q) v, ∀ u,
      u ∈ descendantLevels hQ x q K g' v ↔ a * u * a⁻¹ ∈ descendantLevels hQ x q K g v := by
  obtain ⟨k, hk, a, ha⟩ := h
  exact ⟨a, descendantLevels_change hQ x q K g g' v k hk a ha⟩

end Conjugators

/-- The local assertions following (1.5) for the preimage of the neutral
centralizer in a central induced-torus quotient. -/
def DescendantLevelsStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (Z : CommGroupScheme (Spec (CommRingCat.of F)))
    (G Q : GroupScheme (Spec (CommRingCat.of F))) (i : Z.toGrp ⟶ G) (q : G ⟶ Q)
    (h : CentralQuotient i q) (S : Finset (Place F)) (K : Levels G) (x : rationalPoints Q),
    HyperspecialOutside S K → SemisimplePoint.IsSemisimple x →
    Admissible F S {localizePolynomial F S (weylPolynomial h.target x)} →
    ∀ g : AdelicGroupPoints F G, CarriesOutside q S K x g →
      IntegralOutside F S (weylPolynomial h.target x) ∧
      UnitOutside F S (weylDiscriminant h.target x) ∧
      HyperspecialOutside S (descendantLevels h.target x q K g) ∧
      ∀ g' : AdelicGroupPoints F G, CarriesOutside q S K x g' →
        ∀ v ∉ S, FactorsAt h.target x q K g g' v

end Langlands.Stabilization.Geometric.Descent
