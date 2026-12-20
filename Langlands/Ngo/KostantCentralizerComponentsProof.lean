import Langlands.Ngo.KostantCentralizerComponents
import Langlands.Ngo.LieRegularGeometricProof
import Langlands.Ngo.RegularOrbitProof
import Langlands.Ngo.RegularCentralizerComponentsProof
import Langlands.Ngo.RegularCentralizerConnectedProof

/-! # Components of the regular centralizer along the Kostant section -/

universe u
open AlgebraicGeometry CategoryTheory Opposite
open Langlands.GroupScheme Langlands.GroupScheme.ActionStabilizer
open Langlands.GroupScheme.Descent

namespace Langlands.Ngo

/-- Transport surjectivity on connected components across a square with vertical isomorphisms. -/
private theorem surjective_of_square {S : Scheme.{u}} {Z H Z' H' : GroupScheme S}
    (f : Z ⟶ H) (g : Z' ⟶ H') (d : Z ≅ Z') (e : H ≅ H') (h : CommSq f d.hom e.hom g)
    (hg : Function.Surjective g.hom.hom.left.continuous.connectedComponentsMap) :
    Function.Surjective f.hom.hom.left.continuous.connectedComponentsMap := by
  intro c
  obtain ⟨v, hv⟩ := hg (e.hom.hom.hom.left.continuous.connectedComponentsMap c)
  refine ⟨d.inv.hom.hom.left.continuous.connectedComponentsMap v, ?_⟩
  have hs := congrArg e.inv.hom.hom.left.continuous.connectedComponentsMap hv
  obtain ⟨x, rfl⟩ := _root_.ConnectedComponents.surjective_coe v
  obtain ⟨y, rfl⟩ := _root_.ConnectedComponents.surjective_coe c
  change _root_.ConnectedComponents.mk ((g ≫ e.inv).hom.hom.left x) =
    _root_.ConnectedComponents.mk ((e.hom ≫ e.inv).hom.hom.left y) at hs
  rw [h.vert_inv.w, e.hom_inv_id] at hs
  exact hs

/-- The centre meets each geometric component of the Kostant pullback.
If the centre is connected, so are all geometric fibres. -/
theorem kostantCentralizerComponents : KostantCentralizerComponentsStatement.{u} := by
  intro k _ G _ p hc b hb χ hχ ε hε
  have hrange := (regularOrbit k G p hc b hb χ hχ ε hε).2.range_section
  obtain ⟨hker, hfamily⟩ := regularCentralizerConnected G b hb
  obtain ⟨_, hcomponents⟩ := regularCentralizerComponents G b hb
  refine ⟨hker, ?_⟩
  intro Z z hz C f
  obtain ⟨hinc, hpull, hconn⟩ := hfamily z hz ε
  refine ⟨hinc, hpull, ?_⟩
  intro K _ _ _ a
  let : Subsingleton ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K))).left :=
    inferInstanceAs (Subsingleton (PrimeSpectrum K))
  let t := IsLocalRing.closedPoint K
  have hdim := (lieRegularGeometric p b (a ≫ ε) t).2.1 (hrange ⟨a.left t, rfl⟩)
  have hsurj := (hcomponents z hz K (a ≫ ε)).1 p hc hdim
  refine ⟨hsurj, ?_, fun hZ => (hconn hZ K a).1 p hc hdim⟩
  exact surjective_of_square _ _ (pullbackComparison C.hom a.left _ a.w Z)
    (pullbackComparison ε.left a.left _ rfl (universalCentralizer b)) ⟨hpull a⟩ hsurj

end Langlands.Ngo
