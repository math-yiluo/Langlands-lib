import Langlands.Stabilization.Geometric.Descent.RationalOrbitData

/-! # Realizing individual orbit choices in a measured system -/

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
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.Γ}
    {C : CoefficientFamilies.{u,v,w,r} A}
    {P : CoefficientSystem.{u,v,w,r} F} {X : P.Resolved}

/-- An endoscopic coefficient evaluated on the orbit of any unipotent
coordinate giving the prescribed Jordan decomposition. -/
def InvariantTerm.OrbitValue (U : InvariantTerm.{u,v,w,r} A e) (z : ℂ) : Prop :=
  ∃ a : ↥(U.D.ΓunipAt (U.H.indices S U.l)), A.invariant e = U.R.ordinary a ∧
    z = U.d.normalizedRationalOrbit (q.index U.i) U.image U.compatible U.C.aEndEll a

theorem InvariantTerm.orbitValue_iff (U : InvariantTerm.{u,v,w,r} A e) (z : ℂ) :
    U.OrbitValue z ↔ z = U.endoscopicValue := by
  constructor
  · rintro ⟨a, ha, hz⟩
    exact hz.trans (U.endoscopicValue_eq a ha).symm
  · exact fun h => ⟨U.coordinate, U.jordan, h⟩

/-- A choice of endoscopic orbit sum at each class with a bounded lift.
`R` allows an extra condition on the chosen presentation, for instance
compatibility with a central translation. -/
def OrbitSelection (B : X.RawFamilies)
    (h : (⟨G, q.globalKernel, χ, S, T, A, C⟩ : CoefficientCase F) ∈ X.cases)
    (R : InvariantTerm.{u,v,w,r} A e → Prop) (g : RationalFibre q (A.semisimple e) → ℂ) : Prop :=
  ∀ d, Nonempty (RationalFibre.BoundedRep (B.K h) d) →
    ∃ (p : RationalFibre.BoundedRep (B.K h) d) (Y : SystemSlice X T.arch p),
      Y.ComparisonInputs B (B.a h) ((B.source h).good p.i) ∧ R Y.data.term ∧
      Y.data.term.OrbitValue (g d)

theorem OrbitSelection.exists_iff (B : X.RawFamilies)
    (h : (⟨G, q.globalKernel, χ, S, T, A, C⟩ : CoefficientCase F) ∈ X.cases)
    (R : InvariantTerm.{u,v,w,r} A e → Prop) :
    (∃ g, OrbitSelection B h R g) ↔
      ∀ d : RationalFibre q (A.semisimple e), Nonempty (RationalFibre.BoundedRep (B.K h) d) →
        ∃ (p : RationalFibre.BoundedRep (B.K h) d) (Y : SystemSlice X T.arch p),
          Y.ComparisonInputs B (B.a h) ((B.source h).good p.i) ∧ R Y.data.term := by
  constructor
  · rintro ⟨g, hg⟩ d hd
    obtain ⟨p, Y, I, hR, _⟩ := hg d hd
    exact ⟨p, Y, I, hR⟩
  · intro hY
    choose p Y hy using hY
    refine ⟨fun d => if hd : Nonempty (RationalFibre.BoundedRep (B.K h) d) then
      (Y d hd).data.term.endoscopicValue else 0, ?_⟩
    intro d hd
    exact ⟨p d hd, Y d hd, (hy d hd).1, (hy d hd).2,
      ((Y d hd).data.term.orbitValue_iff _).mpr (dite_eq_left hd)⟩

namespace RationalOrbitData

variable {B : X.RawFamilies}
    {h : (⟨G, q.globalKernel, χ, S, T, A, C⟩ : CoefficientCase F) ∈ X.cases}
    (O : RationalOrbitData B h e)

theorem selection (hl : DescendantLevelsStatement.{u}) (hu : UnipotentRawProjectionStatement.{u,v,w,r,u})
    (hdim : DescendantDimensionStatement.{u}) (hn : ¬ CentralΓ q A e)
    (ih : InductionHypothesis G (EllipticCase.toCoefficientCase ⁻¹' X.cases)) :
    OrbitSelection B h (fun _ => True) O.values := by
  intro d hd
  obtain ⟨p, Y, I⟩ := O.cover d hd
  exact ⟨p, Y, I, trivial, (Y.data.term.orbitValue_iff _).mpr
    (O.eq_endoscopicValue hl hu hdim hn ih Y I)⟩

theorem eq_of_selection (hl : DescendantLevelsStatement.{u})
    (hu : UnipotentRawProjectionStatement.{u,v,w,r,u})
    (hdim : DescendantDimensionStatement.{u}) (hn : ¬ CentralΓ q A e)
    (ih : InductionHypothesis G (EllipticCase.toCoefficientCase ⁻¹' X.cases))
    {R : InvariantTerm.{u,v,w,r} A e → Prop} {g : RationalFibre q (A.semisimple e) → ℂ}
    (hg : OrbitSelection B h R g) (d : RationalFibre q (A.semisimple e))
    (hd : Nonempty (RationalFibre.BoundedRep (B.K h) d)) : O.values d = g d := by
  obtain ⟨p, Y, I, _, he⟩ := hg d hd
  exact (O.eq_endoscopicValue hl hu hdim hn ih Y I).trans
    ((Y.data.term.orbitValue_iff _).mp he).symm

end RationalOrbitData

/-- A formula valid for every outer representative, with finite support
after applying the quotient indicator. -/
def HasRationalSum (K : ∀ i, Levels (G.component i).G) (c : χ.SS S)
    (g : RationalFibre q c → ℂ) (z : ℂ) : Prop :=
  ∀ b : ∀ d : RationalFibre q c, (Q.component d.val.1).points,
    (∀ d, ConjClasses.mk (b d) = d.val.2.val) →
    (Function.support fun d => fibreWeight q c (q.imageLevels K) b d * g d).Finite ∧
    z = rationalDescentSum q c (q.imageLevels K) b g

theorem InvariantSum.hasRationalSum {K : ∀ i, Levels (G.component i).G}
    (L : InvariantSum.{u,v,w,r} A e K)
    (g : RationalFibre q (A.semisimple e) → ℂ)
    (hg : ∀ d (hd : L.weight d ≠ 0), g d = (L.term d hd).endoscopicValue)
    (hs : L.EndoscopicDescent C) : HasRationalSum K (A.semisimple e) g (C.aEndEll e) := by
  intro b hb
  have hw : (fun d => fibreWeight q (A.semisimple e) (q.imageLevels K) b d * g d) =
      fun d => L.weight d * L.endoscopicInner d := by
    funext d
    rw [← L.weight_eq_image b hb]
    by_cases hd : L.weight d = 0
    · rw [hd, zero_mul, zero_mul]
    · rw [hg d hd, endoscopicInner, dite_eq_left hd]
  exact ⟨hw.symm ▸ hs.1, hs.2.trans (congrArg finsum hw.symm)⟩

/-- Realize all the selected orbits simultaneously. Values outside the
classes admitting bounded lifts are immaterial for the formula. -/
theorem OrbitSelection.eventually_measured (q : GlobalCentralExtension G Q)
    (hl : DescendantLevelsStatement.{u}) (hu : UnipotentRawProjectionStatement.{u,v,w,r,u}) :
    ∀ᶠ S : Finset (Place F) in atTop, ∀ {P : CoefficientSystem.{u,v,w,r} F} {X : P.Resolved}
      (B : X.RawFamilies) (χ : q.globalKernel.Character) (T : GeometricTests χ S)
      (A : DistributionBasis χ S T) (C : CoefficientFamilies.{u,v,w,r} A) (e : A.Γ)
      (h : (⟨G, q.globalKernel, χ, S, T, A, C⟩ : CoefficientCase F) ∈ X.cases),
      RationalOrbitData B h e → ∀ (R : InvariantTerm.{u,v,w,r} A e → Prop)
        (g : RationalFibre q (A.semisimple e) → ℂ), OrbitSelection B h R g →
        ∃ L : MeasuredSystem (q := q) X C e rationalComponentRatio unipotentBounded,
          L.K = B.K h ∧ L.f = B.a h ∧ (∀ d hd, R (L.sum.term d hd)) ∧
          (∀ d hd, g d = (L.sum.term d hd).endoscopicValue) ∧
          (L.sum.EndoscopicDescent C → HasRationalSum (B.K h) (A.semisimple e) g (C.aEndEll e)) := by
  filter_upwards [RationalFibre.eventually_boundedRep q inducedClassNumber rationalComponentRatio]
    with S hs
  intro P X B χ T A C e h O R g hg
  have hd := hs T.arch (B.K h) (B.source h).good
    (fun i => integral_of_adelicLevels (H := G) (i := i) ((B.source h).adelic i))
    χ (A.semisimple e)
  choose p Y hY using fun d hw => hg d (hd d hw)
  let L := MeasuredSystem.ofProjection B h hl hu O.admissible O.projectsOver p Y
    (fun d hw => (hY d hw).1)
  have he (d) (hw : L.sum.weight d ≠ 0) : g d = (L.sum.term d hw).endoscopicValue :=
    ((Y d hw).data.term.orbitValue_iff _).mp (hY d hw).2.2
  exact ⟨L, rfl, rfl, fun d hw => (hY d hw).2.1, he, L.sum.hasRationalSum g he⟩

end Langlands.Stabilization.Geometric.Descent
