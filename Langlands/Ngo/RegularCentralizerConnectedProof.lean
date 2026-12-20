import Langlands.Ngo.RegularCentralizerConnected
import Langlands.AlgebraicGeometry.PointedConnectedComponentGeometry
import Langlands.Ngo.RegularCentralizerComponentsProof
import Langlands.GroupScheme.StabilizerCenterProof

/-! # From component surjectivity to connected geometric fibres

This file proves `RegularCentralizerConnectedStatement`, the connectedness of
regular centralizers for a group with connected centre (Ngô, *Le lemme
fondamental pour les algèbres de Lie*, Proposition 2.3.1), together with the
factorization and pullback identities of the canonical centre map.

The two identities are the specialization of `stabilizerCenter` to the adjoint
action on the Lie scheme and to the family `ε`. Connectedness is deduced from
the surjectivity on connected components of `regularCentralizerComponents`
(Ngô, Corollary 2.3.2): the centre has a rational point, so it stays connected
after extension to an algebraically closed field, and a surjection from a
one-point space of components makes the stabilizer connected. The geometric
fibre of the family group at a point is identified with the stabilizer of the
composite point by the comparison of iterated and direct pullbacks. -/

universe u
open AlgebraicGeometry CategoryTheory Opposite
open Langlands.GroupScheme Langlands.GroupScheme.ActionStabilizer
open Langlands.GroupScheme.Descent
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo

/-- A space receiving a surjection on connected components from a connected
space is connected. -/
private theorem connected_of_component_surjection {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [ConnectedSpace X]
    {f : _root_.ConnectedComponents X → _root_.ConnectedComponents Y}
    (hf : Function.Surjective f) : ConnectedSpace Y := by
  let := hf.subsingleton
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨y, _⟩ := _root_.ConnectedComponents.surjective_coe (f x)
  exact connectedSpace_iff_connectedComponent.mpr ⟨y, Set.eq_univ_of_forall fun z =>
    _root_.ConnectedComponents.coe_eq_coe'.mp (Subsingleton.elim _ _)⟩

/-- A connected group scheme over a field stays connected after any field
extension: its identity is a rational section, so it is geometrically
connected. -/
private theorem center_connected_baseChange {k K : Type u} [Field k] [Field K] [Algebra k K]
    (Z : GroupScheme (Spec (CommRingCat.of k))) [ConnectedSpace Z.X.left] :
    ConnectedSpace ((GroupScheme.baseChange (algebraBaseMap k K)).obj Z).X.left := by
  let e : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Z.X := 1
  have hZ : GeometricallyConnected Z.X.hom :=
    Langlands.AlgebraicGeometry.geometricallyConnected_of_connected_section Z.X.hom e.left e.w
  exact hZ.geometrically_connectedSpace (algebraBaseMap k K) _ _
    (IsPullback.of_hasPullback Z.X.hom (algebraBaseMap k K))

/-- Ngô, Proposition 2.3.1, with the factorization and pullback identities of
the canonical centre map: for a connected centre, the stabilizer of every
regular geometric point and the geometric fibre of the family group are
connected. -/
theorem regularCentralizerConnected : RegularCentralizerConnectedStatement.{u} := by
  intro k _ G _ b had
  obtain ⟨hb, hsurj⟩ := regularCentralizerComponents G b had
  refine ⟨hb, ?_⟩
  intro Z z hz C ε
  obtain ⟨hcomp, hnat⟩ := (stabilizerCenter b z hz hb).2 ε
  refine ⟨(hcomp _).2 rfl, hnat, ?_⟩
  intro hZ K _ _ _ a
  have hZK : ConnectedSpace ((GroupScheme.baseChange
      ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K))).hom).obj Z).X.left :=
    center_connected_baseChange (K := K) Z
  have h := hsurj z hz K (a ≫ ε)
  have hconn (hsur : Function.Surjective (centerToFibreComponents b (a ≫ ε) z hz hb)) :
      ConnectedSpace (fibreGroup b (a ≫ ε)).X.left ∧
      ConnectedSpace ((GroupScheme.baseChange a.left).obj (fibreGroup b ε)).X.left := by
    have h₁ := connected_of_component_surjection hsur
    let e := pullbackComparison ε.left a.left (a ≫ ε).left rfl (stabilizerGroup b)
    let e' := (Grp.forget (Over _)).mapIso e
    exact ⟨h₁, (Scheme.homeoOfIso ((Over.forget _).mapIso e')).connectedSpace_iff.mpr h₁⟩
  exact ⟨fun p hp hx => hconn (h.1 p hp hx), fun p hp hx => hconn (h.2 p hp hx)⟩

end Langlands.Ngo
