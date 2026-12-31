import Langlands.Stabilization.Geometric.Descent.ActiveTransport
import Langlands.Stabilization.Geometric.Descent.ClassMass
import Langlands.Stabilization.Geometric.Descent.MeasuredSystemSelection

/-! # Measured descent from finitely supported class masses at an orbital label -/

noncomputable section

open Langlands.Global Langlands.GroupScheme Filter
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent.MeasuredOrbit

open SimultaneousClass

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T}
    {C : CoefficientFamilies.{u,v,w,r} A} {P : CoefficientSystem.{u,v,w,r} F} {W : P.Resolved}
    (B : W.RawFamilies)
    (h : (⟨G, q.globalKernel, χ, S, T, A, C⟩ : CoefficientCase F) ∈ W.cases)
    (a : χ.OrbitalClass S)

/-- Only the target label has a specified class sum. Transport needs equality
of realized masses over its semisimple image where the weight is nonzero. -/
structure MassData (B : W.RawFamilies)
    (h : (⟨G, q.globalKernel, χ, S, T, A, C⟩ : CoefficientCase F) ∈ W.cases)
    (a : χ.OrbitalClass S) : Prop where
  admissible : A.admissibleΓ (A.orbital a)
  agrees : (B.a h).AgreesOver (q := q) (A.orbital a) (B.K h)
  expansion : ∃ m : ↥(atLabel q (A.orbital a) (B.K h)) → ℂ,
    (B.a h).ClassMass m ∧ (Function.support m).Finite ∧ C.aEll (A.orbital a) = ∑ᶠ c, m c

variable {B h a}

theorem SystemData.massData (O : SystemData B h a) : MassData B h a := by
  refine ⟨O.admissible, O.ambient.projection.agreesOver, ?_⟩
  by_cases ht : A.orbital a ∈ A.Γell
  · obtain ⟨hf, _, b, hb, hs⟩ := RawInvariant.projection_iff_factors.mp
      (O.ambient.projection _ ht rfl)
    let _ := hf.fintype
    exact ⟨_, hb.classMass, Set.toFinite _, hs⟩
  · have hz : C.aEll (A.orbital a) = 0 := by_contra fun hn =>
      ht (O.ambient.elliptic.1 _ hn).1
    refine ⟨fun _ => 0, ⟨fun _ _ => rfl, ?_⟩, by simp, by simp [hz]⟩
    intro y he hm _ hw
    have hell := ((invariantWeight_ne_zero_iff (G.component y.rep.i).reductive S
      (B.K h y.rep.i) y.rep.s).mp hw).1
    exact (ht (he ▸ y.rep.mem_Γell A ((elliptic_iff_isElliptic _ _ y.rep.jordan.1).mpr hell))).elim

namespace MassData

variable (O : MassData B h a)
    (hl : DescendantLevelsStatement.{u}) (hp : UnipotentRawProjectionStatement.{u,v,w,r,u})
    (hdim : DescendantDimensionStatement.{u}) (hn : ¬ CentralΓ q A (A.orbital a))
    (ih : SmallerUnipotentComparison W G)
    {m : ↥(atLabel q (A.orbital a) (B.K h)) → ℂ} (hm : (B.a h).ClassMass m)
    {d : RationalFibre q (A.semisimple (A.orbital a))}
    {p : RationalFibre.BoundedRep (B.K h) d} {X : MeasuredOrbit.{u,v,w,r} p}

include O hl hp hm in
theorem eq_value (J : X.Inputs (B.a h)) : fibreSum m d = X.value := by
  obtain ⟨s, _, _, _, hs, w, ⟨_, hw, I⟩, _⟩ := X.measured.normalize
  have ha := (B.source h).adelic p.i
  have hk := (B.source h).good p.i
  obtain ⟨Y⟩ := X.rows_of_agrees hs hw I hl hp (B.source h).unramified O.admissible hk ha O.agrees J
  exact X.fibreSum_eq hs hw I hm Y hk (integral_of_adelicLevels (H := G) (i := p.i) ha)

include O hl hp hdim hn ih hm in
theorem eq_endoscopicValue (J : X.SystemInput B (B.a h)) : fibreSum m d = X.endoscopicValue :=
  (O.eq_value hl hp hm J.inputs).trans (X.endoscopicValue_eq J.mem hdim hn ih).symm

include O hl hp hdim hn ih in
theorem unique (cover : ∀ d : RationalFibre q (A.semisimple (A.orbital a)),
    Nonempty (RationalFibre.BoundedRep (B.K h) d) →
    ∃ (p : RationalFibre.BoundedRep (B.K h) d) (X : MeasuredOrbit.{u,v,w,r} p),
      X.SystemInput B (B.a h)) :
    ∃! g, SystemSelection B h a g ∧
      ∀ d, IsEmpty (RationalFibre.BoundedRep (B.K h) d) → g d = 0 := by
  obtain ⟨m, hm, _, _⟩ := O.expansion
  refine ⟨fibreSum m, ⟨?_, fun d hd => hm.zero_of_no_lift d (not_nonempty_iff.mpr hd)⟩, ?_⟩
  · intro d hd
    obtain ⟨p, X, J⟩ := cover d hd
    exact ⟨p, X, J, (O.eq_endoscopicValue hl hp hdim hn ih hm J).symm⟩
  · rintro g ⟨hg, hz⟩
    funext d
    cases isEmpty_or_nonempty (RationalFibre.BoundedRep (B.K h) d) with
    | inl hd => exact (hz d hd).trans (hm.zero_of_no_lift d (not_nonempty_iff.mpr hd)).symm
    | inr hd =>
      obtain ⟨p, X, J, he⟩ := hg d hd
      exact ((O.eq_endoscopicValue hl hp hdim hn ih hm J).trans he).symm

theorem eventually_descent (q : GlobalCentralExtension G Q)
    (hl : DescendantLevelsStatement.{u}) (hp : UnipotentRawProjectionStatement.{u,v,w,r,u})
    (hdim : DescendantDimensionStatement.{u}) :
    ∀ᶠ S : Finset (Place F) in atTop,
    ∀ {P : CoefficientSystem.{u,v,w,r} F} {W : P.Resolved} (B : W.RawFamilies)
      {χ : q.globalKernel.Character} {T : GeometricTests χ S} {A : DistributionBasis χ S T}
      {C : CoefficientFamilies.{u,v,w,r} A}
      (h : (⟨G, q.globalKernel, χ, S, T, A, C⟩ : CoefficientCase F) ∈ W.cases)
      (a : χ.OrbitalClass S), MassData B h a → ¬ CentralΓ q A (A.orbital a) →
      SmallerUnipotentComparison W G → ∀ g, SystemSelection B h a g →
        HasRationalSum (B.K h) (A.semisimple (A.orbital a)) g (C.aEll (A.orbital a)) ∧
        (HasRationalSum (B.K h) (A.semisimple (A.orbital a)) g (C.aEndEll (A.orbital a)) ↔
          C.aEndEll (A.orbital a) = C.aEll (A.orbital a)) := by
  filter_upwards [RationalFibre.eventually_boundedRep q inducedClassNumber rationalComponentRatio]
    with S hs
  intro P W B χ T A C h a O hn ih g hg
  obtain ⟨m, hm, hf, he⟩ := O.expansion
  have ht : HasRationalSum (B.K h) (A.semisimple (A.orbital a)) g (C.aEll (A.orbital a)) := by
    rw [he]
    refine hm.rationalSum hf (hs T.arch (B.K h) (B.source h).good
      (fun i => integral_of_adelicLevels (H := G) (i := i) ((B.source h).adelic i)) χ _) ?_
    intro d hd
    obtain ⟨p, X, J, hx⟩ := hg d hd
    exact (O.eq_endoscopicValue hl hp hdim hn ih hm J).trans hx
  exact ⟨ht, ht.iff_eq⟩

end MassData
end Langlands.Stabilization.Geometric.Descent.MeasuredOrbit
