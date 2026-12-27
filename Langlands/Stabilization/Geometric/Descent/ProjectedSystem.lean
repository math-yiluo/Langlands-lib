import Langlands.Stabilization.Geometric.Descent.RawSystem
import Langlands.Stabilization.Geometric.Descent.ProjectedTransport

/-! # Invariant descent from projection on the elliptic labels of a fibre -/

noncomputable section

open Langlands.Global Filter
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w r

namespace Langlands.Stabilization.Geometric

open Descent

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.Γ}
    {K : ∀ i, Levels (G.component i).G} {C : CoefficientFamilies.{u,v,w,r} A}
    {P : CoefficientSystem.{u,v,w,r} F} {X : P.Resolved}

namespace Descent

namespace SystemSlice

variable {d : RationalFibre q (A.semisimple e)} {p : RationalFibre.BoundedRep K d}
    (Y : SystemSlice X T.arch p) (B : X.RawFamilies)

/-- Local inputs on a finite list of unipotent representatives and the ordinary
comparison with the descendant raw function in the same system. -/
structure ComparisonInputs (f : RawInvariant χ S) (hK : HyperspecialOutside S (K p.i)) : Prop where
  finite : Y.H.FiniteLocalUnipotent
  ratios : RepresentativeRatios Y.data.D (Y.H.indices S Y.l) (finite.representatives S)
  ordinary : Y.data.term.OrdinaryDescent K T.arch hK p.bounded f (B.a Y.mem)

/-- Choose the ratios once per component orbit and deduce row transport from
ambient central projection for the same raw function. -/
def measuredOfProjection (hl : DescendantLevelsStatement.{u})
    (hp : UnipotentRawProjectionStatement.{u,v,w,r,u}) {f : RawInvariant χ S}
    {hK : HyperspecialOutside S (K p.i)} (hζ : χ.TrivialOnBoundedOutside S)
    (hadm : A.admissibleΓ e) (ha : AdelicLevels (K p.i)) (hproj : f.ProjectsOver C e K)
    (I : Y.ComparisonInputs B f hK) :
    Y.data.MeasuredSlice f rationalComponentRatio unipotentBounded hK := by
  have hL := p.hyperspecial Y.E rationalComponentRatio hl hadm hK
  have ht := I.ratios.transportable Y.data.term.d
  have hm := Y.exists_ratios B hp unipotentClass rationalUnipotentRatio hζ unipotentBounded hL ht
  have hr := I.ordinary.comparison (B.source Y.mem) hp (B.finite Y.mem) Y.elliptic
    rationalComponentRatio unipotentClass hadm hm.choose
  let L := Y.data.descendantLevels hK ha (Y.levels B) (Y.levels_atLift B)
    (Y.levels_hyperspecial B hL) (fun V => ⟨I.finite.representatives V⟩)
  exact {
    L := L.L
    atLift := Y.levels_atLift B
    hyperspecial := L.hyperspecial
    reps := L.reps
    M := hm.choose
    a := B.a Y.mem
    projection := Y.projection B hp hL ha
    preserves := fun N => hr.preservesRows hproj p.elliptic N L unipotentOutside ha
      hm.choose_spec (fun _ => ht _)
    transport := fun _ _ => ht _
    comparison := hr }

end SystemSlice

namespace MeasuredSystem

variable (B : X.RawFamilies)
    (h : (⟨G, q.globalKernel, χ, S, T, A, C⟩ : CoefficientCase F) ∈ X.cases)
    (hl : DescendantLevelsStatement.{u}) (hp : UnipotentRawProjectionStatement.{u,v,w,r,u})

/-- Build the measured system using just the projections above the given semisimple class. -/
def ofProjection (ha : A.admissibleΓ e)
    (hproj : (B.a h).ProjectsOver (q := q) C e (B.K h))
    (R : ∀ d : RationalFibre q (A.semisimple e),
      fibreWeight q (A.semisimple e) (q.imageLevels (B.K h)) (fun a => a.val.2.rep) d ≠ 0 →
        RationalFibre.BoundedRep (B.K h) d)
    (W : ∀ d hd, SystemSlice X T.arch (R d hd))
    (I : ∀ d hd, (W d hd).ComparisonInputs B (B.a h) ((B.source h).good (R d hd).i)) :
    MeasuredSystem (q := q) X C e rationalComponentRatio unipotentBounded where
  ambient := h
  hS := T.arch
  unramified := (B.source h).unramified
  K := B.K h
  hK := (B.source h).good
  integral i := integral_of_adelicLevels (H := G) (i := i) ((B.source h).adelic i)
  f := B.a h
  projection he := hproj e he rfl
  rep := R
  slice := W
  measured d hd := ⟨(W d hd).measuredOfProjection B hl hp (B.source h).unramified ha
    ((B.source h).adelic (R d hd).i) hproj (I d hd)⟩

/-- For all sufficiently large sets of places, projection over the semisimple
class and comparison at bounded representatives give invariant descent. -/
theorem eventually_ofProjection (q : GlobalCentralExtension G Q) (hl : DescendantLevelsStatement.{u})
    (hp : UnipotentRawProjectionStatement.{u,v,w,r,u}) :
    ∀ᶠ S : Finset (Place F) in atTop, ∀ {P : CoefficientSystem.{u,v,w,r} F} {X : P.Resolved}
      (B : X.RawFamilies) (χ : q.globalKernel.Character) (T : GeometricTests χ S)
      (A : DistributionBasis χ S T) (C : CoefficientFamilies.{u,v,w,r} A) (e : A.Γ)
      (h : (⟨G, q.globalKernel, χ, S, T, A, C⟩ : CoefficientCase F) ∈ X.cases),
      A.admissibleΓ e →
      (∀ t ∈ A.Γell, A.semisimple t = A.semisimple e → t ∉ A.Γunip →
        (B.a h).Projection (q := q) C t (B.K h)) →
      (∀ (d : RationalFibre q (A.semisimple e)) (p : RationalFibre.BoundedRep (B.K h) d),
        ∃ Y : SystemSlice X T.arch p, Y.ComparisonInputs B (B.a h) ((B.source h).good p.i)) →
      ∃ Y : MeasuredSystem (q := q) X C e rationalComponentRatio unipotentBounded,
        Y.K = B.K h ∧ Y.f = B.a h ∧ ∀ b : ∀ d : RationalFibre q (A.semisimple e),
          (Q.component d.val.1).points, (∀ d, ConjClasses.mk (b d) = d.val.2.val) →
        (Function.support fun d => fibreWeight q (A.semisimple e) (q.imageLevels (B.K h)) b d *
          Y.sum.inner d).Finite ∧
        C.aEll e = rationalDescentSum q (A.semisimple e) (q.imageLevels (B.K h)) b Y.sum.inner := by
  filter_upwards [RationalFibre.eventually_boundedRep q inducedClassNumber rationalComponentRatio]
    with S hs
  intro P X B χ T A C e h ha hproj hY
  have hfull : (B.a h).ProjectsOver (q := q) C e (B.K h) := by
    intro t ht he
    by_cases hu : t ∈ A.Γunip
    · apply (B.source h).projection_of_unipotent ht hu
      rw [DistributionBasis.admissibleΓ, he]
      exact ha
    exact hproj t ht he hu
  let R := fun d hd => Classical.choice (hs T.arch (B.K h) (B.source h).good
    (fun i => integral_of_adelicLevels (H := G) (i := i) ((B.source h).adelic i))
    χ (A.semisimple e) d hd)
  let W := fun d hd => (hY d (R d hd)).choose
  let Y := ofProjection B h hl hp ha hfull R W (fun d hd => (hY d (R d hd)).choose_spec)
  refine ⟨Y, rfl, rfl, ?_⟩
  intro b hb
  have hd := Y.descent unipotentOutside rationalUnipotentRatio unipotentCentralProjection
    unipotentClass invariantDescent ha
  have hw := Y.sum.weight_eq_image b hb
  unfold InvariantSum.value rationalDescentSum at hd
  unfold rationalDescentSum
  unfold InvariantSum.weight at hw hd
  simp only [hw] at hd
  exact hd

end MeasuredSystem
end Descent
end Langlands.Stabilization.Geometric
