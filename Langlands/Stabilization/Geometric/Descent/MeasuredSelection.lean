import Langlands.Stabilization.Geometric.Descent.MeasuredOrbitRows

/-! # Rational summation with independent local orbital scales -/

noncomputable section

open Langlands.Global Langlands.GroupScheme Filter
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent.MeasuredOrbit

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T}
    {K : ∀ i, Levels (G.component i).G} {C : CoefficientFamilies.{u,v,w,r} A}
    {f : RawInvariant χ S} {a : χ.OrbitalClass S}
    {d : RationalFibre q (A.semisimple (A.orbital a))} {p : RationalFibre.BoundedRep K d}

/-- The inner sum has only finitely many potentially nonzero coordinates,
independently of which coefficient family is used. -/
theorem finite_lines (X : MeasuredOrbit.{u,v,w,r} p) :
    (Function.support (X.R.lineScalar (A.invariant (A.orbital a)))).Finite := by
  obtain ⟨_, hr⟩ := X.measured.ratios
  exact (X.R.conjugateLines_of_ratios hr (X.R.lift_tests X.measured.inner)
    X.measured.other).finite _

/-- Conditions on the ambient coefficient, with no choice of a descendant. -/
structure ProjectionData (C : CoefficientFamilies.{u,v,w,r} A) (a : χ.OrbitalClass S)
    (K : ∀ i, Levels (G.component i).G) (f : RawInvariant χ S) : Prop where
  unramified : χ.TrivialOnBoundedOutside S
  admissible : A.admissibleΓ (A.orbital a)
  good : ∀ i, HyperspecialOutside S (K i)
  adelic : ∀ i, AdelicLevels (K i)
  elliptic : C.EllipticInputs
  projection : f.ProjectsOver (q := q) C (A.orbital a) K

/-- Each bounded class can use its own lift, descendant and measures. -/
def Selection (A : DistributionBasis χ S T) (a : χ.OrbitalClass S)
    (K : ∀ i, Levels (G.component i).G) (f : RawInvariant χ S)
    (g : RationalFibre q (A.semisimple (A.orbital a)) → ℂ) : Prop :=
  ∀ d, Nonempty (RationalFibre.BoundedRep K d) →
    ∃ (p : RationalFibre.BoundedRep K d) (X : MeasuredOrbit.{u,v,w,r} p),
      X.Inputs f ∧ X.value = g d

namespace ProjectionData

variable (O : ProjectionData (q := q) C a K f)
    (hl : DescendantLevelsStatement.{u}) (hp : UnipotentRawProjectionStatement.{u,v,w,r,u})
    {g : RationalFibre q (A.semisimple (A.orbital a)) → ℂ}

/-- Extend the projected masses by zero on classes admitting no bounded lift. -/
def values : RationalFibre q (A.semisimple (A.orbital a)) → ℂ :=
  RawInvariant.fibreValue (fun he => O.projection _ he rfl)

theorem support : (Function.support O.values).Finite := RawInvariant.support_fibreValue _

theorem zero (d) (hd : IsEmpty (RationalFibre.BoundedRep K d)) : O.values d = 0 := by
  by_contra hn
  obtain ⟨p⟩ := RawInvariant.boundedRep_of_fibreValue_ne_zero _ hn
  exact hd.false p

theorem sum : HasRationalSum K (A.semisimple (A.orbital a)) O.values (C.aEll (A.orbital a)) := by
  intro b hb
  have hw := RawInvariant.weight_mul_fibreValue (fun he => O.projection _ he rfl) b hb
  exact ⟨hw.symm ▸ O.support, RawInvariant.sum_fibreValue _ O.elliptic b hb⟩

include hl hp in
theorem eq_value (X : MeasuredOrbit.{u,v,w,r} p) (h : X.Inputs f) : O.values d = X.value :=
  X.fibreValue_of_inputs hl hp O.unramified O.admissible (O.good _) (O.adelic _) O.projection
    O.elliptic h

include hl hp in
theorem eq_of_selection (hg : Selection.{u,v,w,r} A a K f g) (d)
    (hd : Nonempty (RationalFibre.BoundedRep K d)) : O.values d = g d := by
  obtain ⟨_, X, h, he⟩ := hg d hd
  exact (O.eq_value hl hp X h).trans he

include O hl hp in
theorem unique (cover : ∀ d : RationalFibre q (A.semisimple (A.orbital a)),
    Nonempty (RationalFibre.BoundedRep K d) →
      ∃ (p : RationalFibre.BoundedRep K d) (X : MeasuredOrbit.{u,v,w,r} p), X.Inputs f) :
    ∃! g, Selection.{u,v,w,r} A a K f g ∧
      ∀ d, IsEmpty (RationalFibre.BoundedRep K d) → g d = 0 := by
  refine ⟨O.values, ⟨?_, O.zero⟩, ?_⟩
  · intro d hd
    obtain ⟨p, X, h⟩ := cover d hd
    exact ⟨p, X, h, (O.eq_value hl hp X h).symm⟩
  · rintro g ⟨hg, hz⟩
    funext d
    cases isEmpty_or_nonempty (RationalFibre.BoundedRep K d) with
    | inl hd => exact (hz d hd).trans (O.zero d hd).symm
    | inr hd => exact (O.eq_of_selection hl hp hg d hd).symm

include O in
theorem sum_of_eq
    (hr : ∀ d : RationalFibre q (A.semisimple (A.orbital a)),
      fibreWeight q (A.semisimple (A.orbital a)) (q.imageLevels K) (fun u => u.val.2.rep) d ≠ 0 →
        Nonempty (RationalFibre.BoundedRep K d))
    (he : ∀ d, Nonempty (RationalFibre.BoundedRep K d) → O.values d = g d) :
    HasRationalSum K (A.semisimple (A.orbital a)) g (C.aEll (A.orbital a)) := by
  intro b hb
  have hw : (fun d => fibreWeight q (A.semisimple (A.orbital a)) (q.imageLevels K) b d * g d) =
      fun d => fibreWeight q (A.semisimple (A.orbital a)) (q.imageLevels K) b d * O.values d := by
    funext d
    by_cases h : fibreWeight q (A.semisimple (A.orbital a)) (q.imageLevels K) b d = 0
    · rw [h, zero_mul, zero_mul]
    rw [RationalFibre.fibreWeight_eq b hb] at h
    rw [he d (hr d h)]
  obtain ⟨hfin, hs⟩ := O.sum b hb
  exact ⟨hw.symm ▸ hfin, hs.trans (congrArg finsum hw.symm)⟩

theorem eventually_descent (q : GlobalCentralExtension G Q)
    (hl : DescendantLevelsStatement.{u}) (hp : UnipotentRawProjectionStatement.{u,v,w,r,u}) :
    ∀ᶠ S : Finset (Place F) in atTop, ∀ {χ : q.globalKernel.Character} {T : GeometricTests χ S}
      {A : DistributionBasis χ S T} {C : CoefficientFamilies.{u,v,w,r} A}
      {K : ∀ i, Levels (G.component i).G} {f : RawInvariant χ S} {a : χ.OrbitalClass S},
      ProjectionData (q := q) C a K f → ∀ g, Selection.{u,v,w,r} A a K f g →
      HasRationalSum K (A.semisimple (A.orbital a)) g (C.aEll (A.orbital a)) := by
  filter_upwards [RationalFibre.eventually_boundedRep q inducedClassNumber rationalComponentRatio]
    with S hs
  intro χ T A C K f a O g hg
  exact O.sum_of_eq (hs T.arch K O.good
    (fun i => integral_of_adelicLevels (H := G) (i := i) (O.adelic i)) χ _)
    (O.eq_of_selection hl hp hg)

end ProjectionData
end Langlands.Stabilization.Geometric.Descent.MeasuredOrbit
