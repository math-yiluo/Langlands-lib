import Langlands.Ngo.RegularCentralizerComponents

/-! # The centre over the characteristic base and connected regular centralizers -/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Opposite
open Langlands.GroupScheme Langlands.GroupScheme.ActionStabilizer
open Langlands.GroupScheme.Descent

namespace Langlands.Ngo

/-- For the Kostant section this is the map from the centre over the
characteristic base to the regular centralizer. -/
abbrev centerToRegularCentralizer {S : Scheme.{u}} {G Z : GroupScheme S} {V C : Over S}
    (b : SchemeAction G V) (ε : C ⟶ V) (z : Z ⟶ G)
    (hz : IsSchemeTheoreticCenter z) (hb : center G ≤ b.kernel) :
    (GroupScheme.baseChange C.hom).obj Z ⟶ fibreGroup b ε :=
  centerToFibre b ε z hz hb

attribute [local instance] baseChangeAffine

/-- The centre map for an arbitrary family restricts to the centre map at
every point. With connected centre, both the direct stabilizer and the fibre
of the family group are connected at every regular geometric point. -/
def RegularCentralizerConnectedStatement : Prop :=
  ∀ {k : Type u} [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] (b : SchemeAction G (Lie.vectorScheme G)),
    Lie.RepresentsAdjoint G b →
    ∃ hb : center G ≤ b.kernel, ∀ {Z : GroupScheme (Spec (CommRingCat.of k))}
      (z : Z ⟶ G) (hz : IsSchemeTheoreticCenter z)
      {C : Over (Spec (CommRingCat.of k))} (ε : C ⟶ Lie.vectorScheme G),
      centerToRegularCentralizer b ε z hz hb ≫ fibreInclusion b ε =
        (GroupScheme.baseChange C.hom).map z ∧
      (∀ {T : Over (Spec (CommRingCat.of k))} (a : T ⟶ C),
        (GroupScheme.baseChange a.left).map (centerToRegularCentralizer b ε z hz hb) ≫
          (pullbackComparison ε.left a.left (a ≫ ε).left rfl (stabilizerGroup b)).hom =
        (pullbackComparison C.hom a.left T.hom a.w Z).hom ≫ centerToFibre b (a ≫ ε) z hz hb) ∧
      (ConnectedSpace Z.X.left →
        ∀ (K : Type u) [Field K] [Algebra k K] [IsAlgClosed K]
          (a : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)) ⟶ C),
          let P := fun r : ℕ =>
            topologicalKrullDim (fibreGroup b (a ≫ ε)).X.left = (r : WithBot ℕ∞) →
              ConnectedSpace (fibreGroup b (a ≫ ε)).X.left ∧
              ConnectedSpace ((GroupScheme.baseChange a.left).obj (fibreGroup b ε)).X.left
          (∀ p : SplitPinning G, GoodCharacteristic k p.base →
            P (Module.finrank ℤ (characterLattice p.torus))) ∧
          (∀ p : SplitPinning ((GroupScheme.baseChange (algebraBaseMap k K)).obj G),
            GoodCharacteristic K p.base → P (Module.finrank ℤ (characterLattice p.torus))))

end Langlands.Ngo

#check Langlands.Ngo.RegularCentralizerConnectedStatement
#print axioms Langlands.Ngo.RegularCentralizerConnectedStatement
