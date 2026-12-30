import Langlands.Stabilization.Geometric.Descent.MeasuredLabels
import Langlands.Stabilization.Geometric.Descent.InductionExtension
import Langlands.Stabilization.Geometric.Descent.StrictReduction

/-! # Noncentral reduction for measured rational sums -/

noncomputable section

open Langlands.Global Filter
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Stabilization.Geometric.Descent

open CentralPeriod TrivialQuotient

namespace MeasuredOrbit

variable {F : Type} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T}
    {C : CoefficientFamilies.{0,0,0,0} A}
    {P : CoefficientSystem.{0,0,0,0} F} {W : P.Resolved}

/-- Unique normalized inner sums and both rational formulas, including
independence from arbitrary values where no bounded representative exists. -/
structure RationalFormula (N : W.RawFamilies)
    (h : (⟨G, q.globalKernel, χ, S, T, A, C⟩ : CoefficientCase F) ∈ W.cases)
    (a : A.Γ) : Prop where
  unique : ∃! g, LabelSelection N h a g ∧
    ∀ d, IsEmpty (RationalFibre.BoundedRep (N.K h) d) → g d = 0
  sum : ∀ g, LabelSelection N h a g →
    HasRationalSum (N.K h) (A.semisimple a) g (C.aEll a) ∧
    HasRationalSum (N.K h) (A.semisimple a) g (C.aEndEll a)

variable {N : W.RawFamilies}
    {h : (⟨G, q.globalKernel, χ, S, T, A, C⟩ : CoefficientCase F) ∈ W.cases} {a : A.Γ}

theorem RationalFormula.eq_zero_of_no_boundedRep (R : RationalFormula N h a)
    (he : ∀ d : RationalFibre q (A.semisimple a),
      IsEmpty (RationalFibre.BoundedRep (N.K h) d)) : C.aEll a = 0 ∧ C.aEndEll a = 0 := by
  have hs : LabelSelection N h a 0 := fun d hd => (he d).false hd.some |>.elim
  obtain ⟨hi, hj⟩ := R.sum _ hs
  have hz : HasRationalSum (N.K h) (A.semisimple a) (q := q) 0 0 := by
    intro b _
    simp [rationalDescentSum]
  exact ⟨hz.iff_eq.mp hi, hz.iff_eq.mp hj⟩

theorem RationalFormula.eq_zero_of_empty (R : RationalFormula N h a)
    [IsEmpty (RationalFibre q (A.semisimple a))] : C.aEll a = 0 ∧ C.aEndEll a = 0 :=
  R.eq_zero_of_no_boundedRep isEmptyElim

end MeasuredOrbit

/-- In the non-quasi-split case only the noncentral rational descent assertion
is needed over the trivial central subgroup of the extension. -/
theorem ZExtensionReduction.noncentral_of_single
    (hlevi : InvariantLeviTransportStatement) (hdim : DescendantDimensionStatement.{0})
    {F : Type} [Field F] [NumberField F] {G Q H R : GlobalKGroup F} {S : Finset (Place F)}
    {q : GlobalCentralExtension G Q} {r : GlobalCentralExtension H R}
    {ζ : q.globalKernel.Character} {ξ : r.globalKernel.Character}
    {T : GeometricTests ζ S} {U : GeometricTests ξ S} {V : GeometricTests (globalCharacter H) S}
    {D : DistributionBasis ζ S T} {E : DistributionBasis ξ S U}
    {B : DistributionBasis (globalCharacter H) S V}
    {M : CoefficientSystem.{0,0,0,0} F} (W : M.Resolved)
    {l : GlobalCentralExtension H G} {A : EllipticTransport M D E}
    (Z : ZExtensionReduction (q := q) (r := r) l A)
    {P : CentralPeriod ξ S} {m : P.Volume} {v : LiftVolume m}
    (J : CharacterReduction (q := r) M v B E)
    (ih : InductionHypothesis G (strictCases G (EllipticCase.toCoefficientCase ⁻¹' W.cases)))
    (hG : ¬ G.toMultipleGroup.IsQuasiSplit)
    (hd : ∀ i, (H.component i).derivedDimension = (G.component (l.index i)).derivedDimension)
    (htrace : Z.HasTraceSystem W.b)
    (hp : J.ProjectionData W.b (EllipticCase.toCoefficientCase ⁻¹' W.cases))
    (hplain : ¬ H.toMultipleGroup.IsQuasiSplit → H.toMultipleGroup.SimplyConnectedDerived →
      ∀ t ∈ (J.plain W.b).ΓEell, B.admissibleΓ t → ¬ CentralΓ (globalExtension H) B t →
        ∃ L : MeasuredSystem (q := globalExtension H) W (J.plain W.b) t
          rationalComponentRatio unipotentBounded, SingleDescent L.sum (J.plain W.b)) :
    NoncentralComparison q (A.left W.b) := by
  have hH : ¬ H.toMultipleGroup.IsQuasiSplit := mt A.quasi.mpr hG
  have hiH : InductionHypothesis H (strictCases H (EllipticCase.toCoefficientCase ⁻¹' W.cases)) := by
    apply ih.strict_extension l hd
    intro t ht hlt
    exact ⟨ht, fun j k => by
      obtain ⟨u, rfl⟩ := l.bijective.surjective k
      rw [← hd]
      exact hlt j u⟩
  obtain ⟨L, i, hi, hex, hk, hw, he⟩ := htrace
  apply Z.reduce hlevi W.solves L i hi hex hk hw he
  intro hsc
  apply hp.reduce A.inputs W.solves hiH
  refine ⟨?_, fun hq => (hH hq).elim⟩
  intro t ht had hnc
  obtain ⟨L', hL⟩ := hplain hH hsc t ht had hnc
  exact (L'.noncentral_strict_iff hiH hdim had hnc).mp ((singleDescent_iff L'.sum hsc).mp hL)

/-- For all sufficiently large sets of places, one normalized selection gives
both rational sums. Every selection gives the same two weighted sums. -/
theorem MeasuredOrbit.LabelData.eventually_reduction
    (hl : DescendantLevelsStatement.{0}) (hu : UnipotentRawProjectionStatement.{0,0,0,0,0})
    (hlevi : InvariantLeviTransportStatement) (hdim : DescendantDimensionStatement.{0})
    {F : Type} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    (q : GlobalCentralExtension G Q) :
    ∀ᶠ S : Finset (Place F) in atTop,
    ∀ {H R : GlobalKGroup F} {r : GlobalCentralExtension H R}
      {ζ : q.globalKernel.Character} {ξ : r.globalKernel.Character}
      {T : GeometricTests ζ S} {U : GeometricTests ξ S} {V : GeometricTests (globalCharacter H) S}
      {D : DistributionBasis ζ S T} {E : DistributionBasis ξ S U}
      {B : DistributionBasis (globalCharacter H) S V}
      {M : CoefficientSystem.{0,0,0,0} F} (W : M.Resolved) (N : W.RawFamilies)
      (l : GlobalCentralExtension H G) (A : EllipticTransport M D E)
      (Z : ZExtensionReduction (q := q) (r := r) l A)
      {P : CentralPeriod ξ S} {m : P.Volume} {v : LiftVolume m}
      (J : CharacterReduction (q := r) M v B E),
      let Y := EllipticCase.toCoefficientCase ⁻¹' W.cases
      let C := A.left W.b
      let h : (⟨G, q.globalKernel, ζ, S, T, D, C⟩ : CoefficientCase F) ∈ W.cases :=
        ⟨⟨_, A.src⟩, rfl⟩
      InductionHypothesis G (strictCases G Y) →
      (¬ G.toMultipleGroup.IsQuasiSplit →
        (∀ i, (H.component i).derivedDimension = (G.component (l.index i)).derivedDimension) ∧
        Z.HasTraceSystem W.b ∧ J.ProjectionData W.b Y) →
      (¬ H.toMultipleGroup.IsQuasiSplit → H.toMultipleGroup.SimplyConnectedDerived →
        ∀ t ∈ (J.plain W.b).ΓEell, B.admissibleΓ t → ¬ CentralΓ (globalExtension H) B t →
          ∃ L : MeasuredSystem (q := globalExtension H) W (J.plain W.b) t
            rationalComponentRatio unipotentBounded, SingleDescent L.sum (J.plain W.b)) →
      ∀ a ∈ C.ΓEell, ¬ CentralΓ q D a → MeasuredOrbit.LabelData N h a →
        MeasuredOrbit.RationalFormula N h a := by
  filter_upwards [RationalFibre.eventually_boundedRep q inducedClassNumber rationalComponentRatio]
    with S hs
  intro H R r ζ ξ T U V D E B M W N l A Z P m v J Y C h ih hdata hplain a ha hn O
  have hsm := SmallerUnipotentComparison.of_strict (G := G) N ih
  refine ⟨O.unique hl hu hdim hn hsm, fun g hg => ?_⟩
  have hrep := hs T.arch (N.K h) (N.source h).good
    (fun i => integral_of_adelicLevels (H := G) (i := i) ((N.source h).adelic i))
    ζ (D.semisimple a)
  have hsum := O.descent hl hu hdim hn hsm hrep hg
  refine ⟨hsum, hsum.iff_eq.mpr ?_⟩
  by_cases hG : G.toMultipleGroup.IsQuasiSplit
  · exact DFunLike.congr_fun (((coefficientRecursion C).2.2.2.2.1 hG .elliptic a.1).1) a.2
  obtain ⟨hd, htrace, hp⟩ := hdata hG
  exact (Z.noncentral_of_single hlevi hdim W J ih hG hd htrace hp hplain).1 a ha O.admissible hn

end Langlands.Stabilization.Geometric.Descent
