import Langlands.Stabilization.Geometric.Descent.MeasuredSystemSlice
import Langlands.Stabilization.Geometric.Descent.MeasuredSystem
import Langlands.Stabilization.Geometric.Descent.RepresentativeRatios
import Langlands.Stabilization.Geometric.Descent.RawAutomorphisms
import Langlands.Stabilization.Geometric.Descent.SliceHyperspecial
import Langlands.Stabilization.Geometric.Descent.InducedClassNumberProof
import Langlands.Stabilization.Geometric.Descent.InvariantDescentProof
import Langlands.Stabilization.Geometric.Descent.RationalComponentRatioProof
import Langlands.Stabilization.Geometric.UnipotentLocalClasses
import Langlands.Stabilization.Geometric.UnipotentClassProof
import Langlands.Stabilization.Geometric.UnipotentOutsideProof
import Langlands.Stabilization.Geometric.UnipotentCentralProjectionProof
import Langlands.Stabilization.Geometric.UnipotentBoundedProof
import Langlands.Stabilization.Geometric.RationalUnipotentRatioProof
import Langlands.Stabilization.Geometric.UnipotentLevelAgreement

/-! # Measured systems obtained from ordinary raw coefficients -/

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

namespace UnipotentSeries.RawSource

/-- For a unipotent label the projection in the ambient presentation is already available. -/
theorem projection_of_unipotent {f : RawInvariant χ S} (hf : RawSource C K f)
    (he : e ∈ A.Γell) (hu : e ∈ A.Γunip) (ha : A.admissibleΓ e) :
    f.Projection (q := q) C e K := by
  obtain ⟨k, hk⟩ := hu
  obtain ⟨i, rfl⟩ := G.onto S k
  exact (RawInvariant.projection_toKernel_iff (q := q) _ _ _ _).mp
    ((RawInvariant.throughQuotient_iff _ _ _ _).mp (hf.throughQuotient i) ⟨e, hk⟩ he ha)

end UnipotentSeries.RawSource

namespace Descent

namespace SystemSlice

variable {d : RationalFibre q (A.semisimple e)} {p : RationalFibre.BoundedRep K d}
    (Y : SystemSlice X T.arch p) (B : X.RawFamilies)

/-- Pointwise inputs on a slice. Both arithmetic properties refer to the raw
function of the same descendant case in the simultaneous system. -/
structure OrdinaryInputs (f : RawInvariant χ S) (hK : HyperspecialOutside S (K p.i)) : Prop where
  finite : Y.H.FiniteLocalUnipotent
  ratios : RepresentativeRatios Y.data.D (Y.H.indices S Y.l) (finite.representatives S)
  invariant : RawInvariant.AutomorphismInvariant (B.a Y.mem) Y.l unipotentBounded T.arch
  ordinary : Y.data.term.OrdinaryDescent K T.arch hK p.bounded f (B.a Y.mem)

variable {Y B} {f : RawInvariant χ S} {hK : HyperspecialOutside S (K p.i)}

theorem OrdinaryInputs.raw (I : Y.OrdinaryInputs B f hK) (hl : DescendantLevelsStatement.{u})
    (ha : A.admissibleΓ e) : Y.RawInputs B f unipotentBounded hK where
  hyperspecial := p.hyperspecial Y.E rationalComponentRatio hl ha hK
  reps V := ⟨I.finite.representatives V⟩
  localTransport := I.ratios.transportable Y.data.term.d
  invariant := Y.data.term.rawConjugation_of_automorphism I.invariant
  ordinary := I.ordinary

end SystemSlice

namespace MeasuredSystem

variable (B : X.RawFamilies)
    (h : (⟨G, q.globalKernel, χ, S, T, A, C⟩ : CoefficientCase F) ∈ X.cases)
    (hl : DescendantLevelsStatement.{u}) (hp : UnipotentRawProjectionStatement.{u,v,w,r,u})

/-- Choose measured slices using the raw family and levels of the ambient case. -/
def ofRaw (ha : A.admissibleΓ e)
    (hproj : e ∈ A.Γell → e ∉ A.Γunip → (B.a h).Projection (q := q) C e (B.K h))
    (R : ∀ d : RationalFibre q (A.semisimple e),
      fibreWeight q (A.semisimple e) (q.imageLevels (B.K h)) (fun a => a.val.2.rep) d ≠ 0 →
        RationalFibre.BoundedRep (B.K h) d)
    (W : ∀ d hd, SystemSlice X T.arch (R d hd))
    (I : ∀ d hd, (W d hd).OrdinaryInputs B (B.a h) ((B.source h).good (R d hd).i)) :
    MeasuredSystem (q := q) X C e rationalComponentRatio unipotentBounded where
  ambient := h
  hS := T.arch
  unramified := (B.source h).unramified
  K := B.K h
  hK := (B.source h).good
  integral i := integral_of_adelicLevels (H := G) (i := i) ((B.source h).adelic i)
  f := B.a h
  projection he := by
    by_cases hu : e ∈ A.Γunip
    · exact (B.source h).projection_of_unipotent he hu ha
    exact hproj he hu
  rep := R
  slice := W
  measured d hd := ⟨(W d hd).measured B hp unipotentClass rationalUnipotentRatio
    (B.source h).unramified rationalComponentRatio ha ((B.source h).adelic (R d hd).i)
    ((I d hd).raw hl ha)⟩

/-- Once the outside class groups vanish, pointwise data at bounded representatives
suffice uniformly in the ambient case. -/
theorem eventually_ofRaw (q : GlobalCentralExtension G Q) (hl : DescendantLevelsStatement.{u})
    (hp : UnipotentRawProjectionStatement.{u,v,w,r,u}) :
    ∀ᶠ S : Finset (Place F) in atTop, ∀ {P : CoefficientSystem.{u,v,w,r} F} {X : P.Resolved}
      (B : X.RawFamilies) (χ : q.globalKernel.Character) (T : GeometricTests χ S)
      (A : DistributionBasis χ S T) (C : CoefficientFamilies.{u,v,w,r} A) (e : A.Γ)
      (h : (⟨G, q.globalKernel, χ, S, T, A, C⟩ : CoefficientCase F) ∈ X.cases),
      A.admissibleΓ e →
      (e ∈ A.Γell → e ∉ A.Γunip → (B.a h).Projection (q := q) C e (B.K h)) →
      (∀ (d : RationalFibre q (A.semisimple e)) (p : RationalFibre.BoundedRep (B.K h) d),
        ∃ Y : SystemSlice X T.arch p, Y.OrdinaryInputs B (B.a h) ((B.source h).good p.i)) →
      ∃ Y : MeasuredSystem (q := q) X C e rationalComponentRatio unipotentBounded,
        Y.K = B.K h ∧ Y.f = B.a h ∧ ∀ b : ∀ d : RationalFibre q (A.semisimple e),
          (Q.component d.val.1).points, (∀ d, ConjClasses.mk (b d) = d.val.2.val) →
        (Function.support fun d => fibreWeight q (A.semisimple e) (q.imageLevels (B.K h)) b d *
          Y.sum.inner d).Finite ∧
        C.aEll e = rationalDescentSum q (A.semisimple e) (q.imageLevels (B.K h)) b Y.sum.inner := by
  filter_upwards [RationalFibre.eventually_boundedRep q inducedClassNumber rationalComponentRatio]
    with S hs
  intro P X B χ T A C e h ha hproj hY
  let R := fun d hd => Classical.choice (hs T.arch (B.K h) (B.source h).good
    (fun i => integral_of_adelicLevels (H := G) (i := i) ((B.source h).adelic i))
    χ (A.semisimple e) d hd)
  let W := fun d hd => (hY d (R d hd)).choose
  let Y := ofRaw B h hl hp ha hproj R W (fun d hd => (hY d (R d hd)).choose_spec)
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
