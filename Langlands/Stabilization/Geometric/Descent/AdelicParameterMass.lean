import Langlands.Stabilization.Geometric.Descent.AdelicClassWeight
import Langlands.Stabilization.Geometric.Descent.AdelicParameterTerm
import Langlands.Stabilization.Geometric.Descent.DescendantDimensionProof
import Langlands.Stabilization.Geometric.Descent.DescendantLevelsProof
import Langlands.Stabilization.Geometric.UnipotentRawProjectionProof

/-! # Matched parameters and the elliptic class mass -/

noncomputable section

open Langlands.Global Langlands.GroupScheme Filter
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

universe v w r s t

namespace Langlands.Stabilization.Geometric.Descent.MeasuredOrbit

open RationalFibre Parameter

variable {F : Type} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {c : χ.SS S} {K : ∀ i, Levels (G.component i).G}

/-- One family of descendant parameters at an anchor of each adelic class
admitting a bounded representative there. -/
structure AdelicParameters (K : ∀ i, Levels (G.component i).G) (c : χ.SS S) where
  anchor : AdelicImage q c → RationalFibre q c
  index : ∀ a, (anchor a).adelicClass = a.val
  J : ∀ a, Nonempty (BoundedRep K (anchor a)) → Type t
  term : ∀ a ha, J a ha → RationalTerm.{s} (Q.component (anchor a).val.1) (anchor a).val.2.rep
  factors : ∀ a ha j, (term a ha j).Factors
  support : ∀ a ha, (Function.support fun j => (term a ha j).reference).Finite

namespace AdelicParameters

/-- The ambient sum in one class, extended by zero at anchors with no bounded lift. -/
def row (R : AdelicParameters.{s,t} K c) (a : AdelicImage q c) : ℂ :=
  if ha : Nonempty (BoundedRep K (R.anchor a)) then ∑ᶠ j, (R.term a ha j).ambient else 0

theorem row_eq (R : AdelicParameters.{s,t} K c) (a : AdelicImage q c)
    (ha : Nonempty (BoundedRep K (R.anchor a))) :
    R.row a = ∑ᶠ z, ∑ᶠ j, (R.term a ha j).value z := by
  rw [row, dite_eq_left ha]
  exact RationalTerm.sum_family _ (R.factors a ha) (R.support a ha)

variable {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.Γ}
    {C : CoefficientFamilies.{0,v,w,r} A} {P : CoefficientSystem.{0,v,w,r} F} {W : P.Resolved}
    {B : W.RawFamilies}
    {h : (⟨G, q.globalKernel, χ, S, T, A, C⟩ : CoefficientCase F) ∈ W.cases}

/-- The remaining comparison is on individual unipotent descendants. It is
required only over classes with a bounded anchor. -/
def Matches (B : W.RawFamilies)
    (h : (⟨G, q.globalKernel, χ, S, T, A, C⟩ : CoefficientCase F) ∈ W.cases)
    (e : A.Γ) (R : AdelicParameters.{s,t} (B.K h) (A.semisimple e)) : Prop :=
  ∀ a ha z (Y : Presentation B h (e := e) ((R.anchor a).adelicBlockEquiv z).val),
    Y.X.atLabel e Y.X.C.aEndEll = ∑ᶠ j, (R.term a ha j).value z

variable (R : AdelicParameters.{s,t} (B.K h) (A.semisimple e)) (O : MassLabel B h e)
    (hQ : Q.toMultipleGroup.SimplyConnectedDerived) (hn : ¬ CentralΓ q A e)
    (ih : SmallerUnipotentComparison W G)
    (hr : ∀ d : RationalFibre q (A.semisimple e),
      fibreWeight q (A.semisimple e) (q.imageLevels (B.K h)) (fun u => u.val.2.rep) d ≠ 0 →
        Nonempty (BoundedRep (B.K h) d))

include O hQ hn ih hr in
/-- It suffices to verify the comparison on one presentation per rational
class. All presentations give the same endoscopic value by descent. -/
theorem matches_iff :
    R.Matches B h e ↔ ∀ a ha z,
      ∃ Y : Presentation B h (e := e) ((R.anchor a).adelicBlockEquiv z).val,
        Y.X.atLabel e Y.X.C.aEndEll = ∑ᶠ j, (R.term a ha j).value z := by
  constructor
  · intro hm a ha z
    have hb := ha.some.of_adelicClass hQ hr ((R.anchor a).adelicBlockEquiv z).property
    obtain ⟨Y⟩ := O.cover _ hb
    exact ⟨Y, hm a ha z Y⟩
  · intro hm a ha z Y
    obtain ⟨Y', he⟩ := hm a ha z
    rw [← he, ← O.eq_endoscopic descendantLevelsStatement unipotentRawProjection
      descendantDimension hn ih Y, ← O.eq_endoscopic descendantLevelsStatement
      unipotentRawProjection descendantDimension hn ih Y']

include hQ hn ih hr in
theorem row_eq_mass (hm : R.Matches B h e) (a : AdelicImage q (A.semisimple e)) :
    R.row a = adelicRow O.values a := by
  rw [adelicRow_eq _ _ (R.index a)]
  by_cases ha : Nonempty (BoundedRep (B.K h) (R.anchor a))
  · rw [R.row_eq a ha]
    apply finsum_congr
    intro z
    obtain ⟨Y, he⟩ := (R.matches_iff O hQ hn ih hr).mp hm a ha z
    exact he.symm.trans (O.eq_endoscopic descendantLevelsStatement
      unipotentRawProjection descendantDimension hn ih Y).symm
  · rw [row, dite_eq_right ha]
    symm
    apply finsum_eq_zero_of_forall_eq_zero
    intro z
    apply O.zero
    apply not_nonempty_iff.mp
    intro hp
    exact ha (hp.some.of_adelicClass hQ hr ((R.anchor a).adelicBlockEquiv z).property.symm)

include O hQ hn ih hr in
theorem sum (hm : R.Matches B h e) :
    (Function.support R.row).Finite ∧ C.aEll e = ∑ᶠ a, R.row a := by
  rw [funext (R.row_eq_mass O hQ hn ih hr hm)]
  exact ⟨support_adelicRow O.support, O.adelic_sum⟩

/-- The bound on the set of places depends only on the extension. -/
theorem eventually_sum (q : GlobalCentralExtension G Q)
    (hQ : Q.toMultipleGroup.SimplyConnectedDerived) :
    ∀ᶠ S : Finset (Place F) in atTop,
    ∀ {P : CoefficientSystem.{0,v,w,r} F} {W : P.Resolved} (B : W.RawFamilies)
      {χ : q.globalKernel.Character} {T : GeometricTests χ S} {A : DistributionBasis χ S T}
      {C : CoefficientFamilies.{0,v,w,r} A}
      (h : (⟨G, q.globalKernel, χ, S, T, A, C⟩ : CoefficientCase F) ∈ W.cases)
      (e : A.Γ), MassLabel B h e → ¬ CentralΓ q A e → SmallerUnipotentComparison W G →
      ∀ R : AdelicParameters.{s,t} (B.K h) (A.semisimple e), R.Matches B h e →
        (Function.support R.row).Finite ∧ C.aEll e = ∑ᶠ a, R.row a := by
  filter_upwards [RationalFibre.eventually_boundedRep q inducedClassNumber rationalComponentRatio]
    with S hs
  intro P W B χ T A C h e O hn ih R hm
  exact R.sum O hQ hn ih (hs T.arch (B.K h) (B.source h).good
    (fun i => integral_of_adelicLevels (H := G) (i := i) ((B.source h).adelic i)) χ _) hm

end AdelicParameters
end Langlands.Stabilization.Geometric.Descent.MeasuredOrbit
