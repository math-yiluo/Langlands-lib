import Langlands.AlgebraicGeometry.PointTopology.RationalPoints
import Langlands.GroupScheme.Adjoint.InnerAction
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.NumberTheory.LocalField.Basic

/-!
# Inner automorphisms from the adjoint group preserve Haar measure

Let `F` be a nonarchimedean local field and `p : G → G_ad` the adjoint quotient of a connected
reductive group `G` over `F`. A point `m ∈ G_ad(F)` acts on `G` by an automorphism `Ad(m)`,
which need not be conjugation by an element of `G(F)`. The proposition
`AdjointInnerHaarStatement` says that the induced automorphism of `G(F)` preserves every Haar
measure. Its modulus is `|det(Ad(m) | 𝔤)|_F`, and `det ∘ Ad` is a character of the semisimple
group `G_ad`, hence trivial. Consequently a Haar measure gives the same volume to a compact open
subgroup `K` and to `Ad(m)K`. The file states the proposition and does not prove it.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.HarmonicAnalysis

/-- **Haar invariance under adjoint inner automorphisms.** Let `F` be a nonarchimedean local
field and `p : G ⟶ Gad` an adjoint quotient (`IsAdjointQuotient p`) of a connected reductive
group `G` over `F`. Give `G(F)` the canonical topology `rationalPointTopology F G.X` and a Borel
measurable structure. For every Haar measure `dg` on `G(F)` and every `m ∈ G_ad(F)`, the
push-forward of `dg` along the automorphism `hp.innerAction.act m` of `G(F)` is `dg`. -/
def AdjointInnerHaarStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G Gad : GroupScheme (Spec (CommRingCat.of F))) (p : G ⟶ Gad) (hp : IsAdjointQuotient p),
    haveI := hp.isConnectedReductive.isAffineHom
    haveI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    ∀ [MeasurableSpace (rationalPoints G)] [BorelSpace (rationalPoints G)]
      (dg : Measure (rationalPoints G)) [dg.IsHaarMeasure] (m : rationalPoints Gad),
      dg.map (hp.innerAction.act m) = dg

end Langlands.HarmonicAnalysis
