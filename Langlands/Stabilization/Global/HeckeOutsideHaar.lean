import Langlands.Stabilization.Global.HeckeRamified
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Projecting the outside unit onto a finite set of places -/

noncomputable section
set_option autoImplicit false
open scoped CategoryTheory.MonObj Classical
open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.Global Langlands.Global.AdelicGroupPoints

namespace Langlands.Stabilization.Global

/-- With trivial central subgroup, the unit on the complementary factor
has compact support there. Restricting Haar measure by its support and
projecting to the displayed factors gives a positive Haar multiple. -/
def HeckeOutsideHaarStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {D : HeckeData F G} {τ : HeckeData.Symmetries F G} {S : Finset (Place F)}
    (B : D.ProductAt τ S), D.X = ⊥ →
    let u := D.outsideValue B.K (finitePlacesIn S)
    B.CentralUnits ∧ IsCompact B.outsideUnits ∧ IsOpen (Function.support u) ∧
    (∀ x, x ∈ Function.support u ↔ ∀ p ∉ finitePlacesIn S, atPlace F G (.inr p) x ∈ B.K p) ∧
    (∀ x ∈ Function.support u, u x = 1) ∧
    ∀ {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
      [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
      (e : (∀ v : S, PlaceGroupPoints F G v.val) ≃ₜ* H)
      (M : HaarData (AdelicGroupPoints F G)) (N : HaarData H),
      letI := M.measurable
      letI := N.measurable
      ∃ c : ℝ, 0 < c ∧ MeasurePreserving (fun x => e (finiteSetProjection F G S x))
        (M.vol.restrict (Function.support u)) (ENNReal.ofReal c • N.vol)

end Langlands.Stabilization.Global
