import Langlands.Stabilization.Geometric.MWOrdinaryComparison

/-! # From localized rows and integral formulas to the ordinary comparison -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.GroupScheme Langlands.BruhatTits.SpecialCompact

universe u

namespace Langlands.Stabilization

open Descent.GeometricCoefficients Descent.GeometricCoefficients.Input
open Langlands.Stabilization.Geometric

namespace OrdinaryComparison

attribute [local instance] localAffine localSchemeAffine localTopology

variable {F : Type} [Field F] [NumberField F] {V W : Finset (Place F)}

private theorem injective {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {ζ : Z.Character}
    {T : GeometricTests ζ V} (D : DistributionBasis ζ V T) (p : ζ.Part V) :
    Function.Injective (D.stableForm p) := by
  intro a b h
  exact Subtype.ext ((D.B p).injective (Subtype.ext h))

private theorem matchBasis {I J L : Type} {a : I → L} {b : J → L}
    (ha : Function.Injective a) (hb : Function.Injective b) (h : Set.range a = Set.range b) :
    ∃ e : I ≃ J, ∀ d, b (e d) = a d := by
  have H (d : I) : a d ∈ Set.range b := by rw [← h]; exact Set.mem_range_self d
  change ∀ d : I, ∃ d', b d' = a d at H
  choose f hf using H
  have hinj : Function.Injective f := by
    intro x y hxy
    apply ha
    rw [← hf, ← hf, hxy]
  have hsurj : Function.Surjective f := by
    intro y
    have hy : b y ∈ Set.range a := by rw [h]; exact Set.mem_range_self y
    obtain ⟨x, hx⟩ := hy
    exact ⟨x, hb ((hf x).trans hx)⟩
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, hf⟩

private theorem corrected (good : MWGoodPositionStatement)
    (pos : HyperspecialAdjointPositionStatement.{0}) (unit : HyperspecialUnitStatement.{0,0})
    (haar : HarmonicAnalysis.AdjointInnerHaarStatement.{0})
    {B C : Input F V} {e : B.X = C.X}
    {D : ∀ v : ↥(added V W), UnitPlace v.val (localGroup B.X v.val)}
    {Q : (∀ v : ↥(added V W), Units v.val) → Prop}
    (rows : B.PositionedTables C e W D Q)
    (m : ∀ v, rationalPoints (D v).adj)
    (hm : ∀ v, (D v).hp.innerAction.act (m v) '' (B.levels v.val (outside v)).val.K =
      (C.levelIn B.X e.symm v.val (outside v) : Set _)) :
    ∃ c : ∀ v, rationalPoints (D v).adj,
      (∀ v, (D v).hp.innerAction.act (c v) '' (B.levels v.val (outside v)).val.K =
        ((B.levels v.val (outside v)).val.K : Set _)) ∧ Q (ambientUnits B C e D m c) := by
  obtain ⟨A, i, hi, tables⟩ := rows
  obtain ⟨⟨g, h, hp⟩, change⟩ := good pos unit haar B C e D A i hi
  obtain ⟨c, hc, hr⟩ := change g h hp m hm
  exact ⟨c, hc, tables g h hp (fun v => m v * c v) (fun v => (hr v).2.1)
    (fun v => (hr v).1)⟩

private theorem pair (loc : MWClassLocalizationStatement.{u}) (good : MWGoodPositionStatement)
    (pos : HyperspecialAdjointPositionStatement.{0}) (unit : HyperspecialUnitStatement.{0,0})
    (haar : HarmonicAnalysis.AdjointInnerHaarStatement.{0}) (weight : MWWeightedTransportStatement)
    {S : System.{u} F V} {i j : S.Inner} {e : (S.input i.val).X = (S.input j.val).X}
    (Y : S.PresentedPair i j e) : Nonempty (S.OrdinaryPair i j e) := by
  choose basis stable using fun p => matchBasis (injective Y.D₁ p) (injective Y.D₂ p) (Y.stable p)
  refine ⟨⟨Y.G, Y.group, Y.q, Y.Z, Y.ζ, Y.T, Y.D₁, Y.D₂, Y.A, Y.B, ?_, basis, stable, ?_⟩⟩
  · intro O R h
    obtain ⟨P, a, b, cut, same, ⟨ha⟩, ⟨hb⟩⟩ := Y.classes O R h
    exact ⟨P, loc S i j O R h (Y.A.U.problem Y.A.i).C (Y.B.U.problem Y.B.i).C
      P a b cut same ha hb⟩
  · intro p W₀
    obtain ⟨W, hW, hV, rows⟩ := Y.rows p W₀
    refine ⟨W, hW, hV, ?_⟩
    intro agree
    obtain ⟨D, tables⟩ := rows agree
    refine ⟨D, ?_⟩
    intro m hm
    obtain ⟨c, hc, X, t, E, E', Λ, fin, P, b, hb, ⟨L⟩, hA, hB⟩ :=
      corrected good pos unit haar tables m hm
    have be : b = ⇑(basis p) :=
      funext fun d => injective Y.D₂ p ((hb d).trans (stable p d).symm)
    subst b
    exact ⟨c, hc, X, t, E, E', Λ, fin, P, ⟨(weight L).choose⟩, hA, hB⟩

end OrdinaryComparison

theorem mwOrdinaryComparison : MWOrdinaryComparisonStatement.{u} := by
  intro integral loc good pos unit haar weight F _ _ V S ord coord presented
  have H : S.OrdinaryUnitInputs := by
    refine ⟨ord, fun i j h => (integral _ (coord i)).2 _ h.1 (coord j), ?_⟩
    intro i j h
    obtain ⟨Y⟩ := presented i j h
    exact OrdinaryComparison.pair loc good pos unit haar weight Y
  refine ⟨H, ?_⟩
  intro comparison conj transfer restriction recursion independent ordinary
  exact comparison conj unit haar transfer restriction recursion independent ordinary S H

end Langlands.Stabilization
