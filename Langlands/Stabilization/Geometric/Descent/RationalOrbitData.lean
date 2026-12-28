import Langlands.Stabilization.Geometric.Descent.RawFibreValue

/-! # Normalized rational orbits at a fixed set of places -/

noncomputable section

open Langlands.Global Filter
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T}
    {C : CoefficientFamilies.{u,v,w,r} A}
    {P : CoefficientSystem.{u,v,w,r} F} {X : P.Resolved}

/-- Projection over the semisimple class and local and ordinary comparisons
at one lift of each class admitting a bounded representative. -/
structure RationalOrbitData (B : X.RawFamilies)
    (h : (⟨G, q.globalKernel, χ, S, T, A, C⟩ : CoefficientCase F) ∈ X.cases) (e : A.Γ) : Prop where
  admissible : A.admissibleΓ e
  projection : ∀ t ∈ A.Γell, A.semisimple t = A.semisimple e → t ∉ A.Γunip →
    (B.a h).Projection (q := q) C t (B.K h)
  cover : ∀ d : RationalFibre q (A.semisimple e), Nonempty (RationalFibre.BoundedRep (B.K h) d) →
    ∃ (p : RationalFibre.BoundedRep (B.K h) d) (Y : SystemSlice X T.arch p),
      Y.ComparisonInputs B (B.a h) ((B.source h).good p.i)

namespace RationalOrbitData

variable {e : A.Γ} {B : X.RawFamilies}
    {h : (⟨G, q.globalKernel, χ, S, T, A, C⟩ : CoefficientCase F) ∈ X.cases}
    (O : RationalOrbitData B h e)

include O in
theorem projectsOver : (B.a h).ProjectsOver (q := q) C e (B.K h) := by
  intro t ht he
  by_cases hu : t ∈ A.Γunip
  · apply (B.source h).projection_of_unipotent ht hu
    rw [DistributionBasis.admissibleΓ, he]
    exact O.admissible
  exact O.projection t ht he hu

/-- The rational terms from the ambient projection, before multiplication
by the outer weight. -/
def values : RationalFibre q (A.semisimple e) → ℂ :=
  RawInvariant.fibreValue (fun he => O.projectsOver e he rfl)

theorem support_values : (Function.support O.values).Finite :=
  RawInvariant.support_fibreValue _

theorem zero_of_no_lift (d : RationalFibre q (A.semisimple e))
    (hd : IsEmpty (RationalFibre.BoundedRep (B.K h) d)) : O.values d = 0 := by
  by_contra hn
  obtain ⟨p⟩ := RawInvariant.boundedRep_of_fibreValue_ne_zero _ hn
  exact hd.false p

theorem weighted_eq
    (b : ∀ d : RationalFibre q (A.semisimple e), (Q.component d.val.1).points)
    (hb : ∀ d, ConjClasses.mk (b d) = d.val.2.val)
    (g : RationalFibre q (A.semisimple e) → ℂ)
    (hg : ∀ d, fibreWeight q (A.semisimple e) (q.imageLevels (B.K h)) b d ≠ 0 →
      g d = O.values d) :
    (fun d => fibreWeight q (A.semisimple e) (q.imageLevels (B.K h)) b d * g d) = O.values := by
  refine Eq.trans ?_ (RawInvariant.weight_mul_fibreValue (fun he => O.projectsOver e he rfl) b hb)
  funext d
  by_cases hw : fibreWeight q (A.semisimple e) (q.imageLevels (B.K h)) b d = 0
  · rw [hw, zero_mul, zero_mul]
  · rw [hg d hw]
    rfl

theorem sum_values
    (b : ∀ d : RationalFibre q (A.semisimple e), (Q.component d.val.1).points)
    (hb : ∀ d, ConjClasses.mk (b d) = d.val.2.val) :
    C.aEll e = rationalDescentSum q (A.semisimple e) (q.imageLevels (B.K h)) b O.values :=
  RawInvariant.sum_fibreValue (fun he => O.projectsOver e he rfl) (X.elliptic h) b hb

variable (hl : DescendantLevelsStatement.{u}) (hu : UnipotentRawProjectionStatement.{u,v,w,r,u})
    (hdim : DescendantDimensionStatement.{u}) (hn : ¬ CentralΓ q A e)
    (ih : InductionHypothesis G (EllipticCase.toCoefficientCase ⁻¹' X.cases))

include hl hu in
theorem eq_value {d : RationalFibre q (A.semisimple e)}
    {p : RationalFibre.BoundedRep (B.K h) d} (Y : SystemSlice X T.arch p)
    (I : Y.ComparisonInputs B (B.a h) ((B.source h).good p.i)) :
    O.values d = Y.data.term.value :=
  Y.fibreValue_eq B h O.projectsOver hl hu O.admissible I

include hl hu hdim hn ih in
theorem eq_endoscopicValue {d : RationalFibre q (A.semisimple e)}
    {p : RationalFibre.BoundedRep (B.K h) d} (Y : SystemSlice X T.arch p)
    (I : Y.ComparisonInputs B (B.a h) ((B.source h).good p.i)) :
    O.values d = Y.data.term.endoscopicValue :=
  (O.eq_value hl hu Y I).trans (Y.endoscopicValue_eq B h hdim hn ih).symm

include O hl hu hdim hn ih in
/-- Uniqueness requires agreement with just one compatible orbit at each
bounded class. Existence gives agreement with every such orbit. -/
theorem unique :
    ∃! g : RationalFibre q (A.semisimple e) → ℂ,
      (∀ d, IsEmpty (RationalFibre.BoundedRep (B.K h) d) → g d = 0) ∧
      ∀ d, Nonempty (RationalFibre.BoundedRep (B.K h) d) →
        ∃ (p : RationalFibre.BoundedRep (B.K h) d) (Y : SystemSlice X T.arch p),
          Y.ComparisonInputs B (B.a h) ((B.source h).good p.i) ∧
          (g d = Y.data.term.value ∨ g d = Y.data.term.endoscopicValue) := by
  refine ⟨O.values, ⟨O.zero_of_no_lift, ?_⟩, ?_⟩
  · intro d hd
    obtain ⟨p, Y, I⟩ := O.cover d hd
    exact ⟨p, Y, I, Or.inl (O.eq_value hl hu Y I)⟩
  · intro g hg
    funext d
    cases isEmpty_or_nonempty (RationalFibre.BoundedRep (B.K h) d) with
    | inl hd => exact (hg.1 d hd).trans (O.zero_of_no_lift d hd).symm
    | inr hd =>
      obtain ⟨p, Y, I, he | he⟩ := hg.2 d hd
      · exact he.trans (O.eq_value hl hu Y I).symm
      · exact he.trans (O.eq_endoscopicValue hl hu hdim hn ih Y I).symm

end RationalOrbitData
end Langlands.Stabilization.Geometric.Descent
