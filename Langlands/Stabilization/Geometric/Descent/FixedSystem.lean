import Langlands.Stabilization.Geometric.Descent.FixedUnipotentClasses
import Langlands.Stabilization.Geometric.Descent.RawSystem
import Langlands.Stabilization.Geometric.Descent.SingleRational

/-! # Measured descent for a quotient with simply connected derived group -/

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
    {K : ∀ i, Levels (G.component i).G} {C : CoefficientFamilies.{u,v,w,r} A}
    {P : CoefficientSystem.{u,v,w,r} F} {X : P.Resolved}

namespace SystemSlice

variable {d : RationalFibre q (A.semisimple e)} {p : RationalFibre.BoundedRep K d}
    (Y : SystemSlice X T.arch p) (B : X.RawFamilies)

/-- On a slice with fixed unipotent classes one can use the measures from
the raw source directly. -/
def measuredOfFixed (hl : DescendantLevelsStatement.{u})
    (hp : UnipotentRawProjectionStatement.{u,v,w,r,u}) {f : RawInvariant χ S}
    {hK : HyperspecialOutside S (K p.i)} (hadm : A.admissibleΓ e) (ha : AdelicLevels (K p.i))
    (hfix : Y.data.term.d.FixesUnipotentClasses) (hf : Y.H.FiniteLocalUnipotent)
    (ho : Y.data.term.OrdinaryDescent K T.arch hK p.bounded f (B.a Y.mem)) :
    Y.data.MeasuredSlice f rationalComponentRatio unipotentBounded hK := by
  have hL := p.hyperspecial Y.E rationalComponentRatio hl hadm hK
  let M := (B.source Y.mem).ratios hp (B.finite Y.mem) unipotentClass rationalUnipotentRatio
    Y.l unipotentBounded T.arch
  exact {
    L := Y.levels B
    atLift := Y.levels_atLift B
    hyperspecial := Y.levels_hyperspecial B hL
    reps := fun V => ⟨hf.representatives V⟩
    M := M
    a := B.a Y.mem
    projection := Y.projection B hp hL ha
    preserves := fun N => Y.data.term.preservesRows_of_fixed hfix N _
    transport := fun _ _ => hfix.transportable _
    comparison := ho.comparison (B.source Y.mem) hp (B.finite Y.mem) Y.elliptic
      rationalComponentRatio unipotentClass hadm M }

end SystemSlice

namespace InvariantSum

variable (Z : InvariantSum.{u,v,w,r} A e K)

/-- The invariant coefficient at the Jordan coordinate of each contributing class. -/
def singleInvariant (d : RationalFibre q (A.semisimple e)) : ℂ :=
  if h : Z.weight d ≠ 0 then
    let B := Z.term d h
    B.C.aEll B.coordinate.val
  else 0

theorem inner_eq_singleInvariant (hsc : Q.toMultipleGroup.SimplyConnectedDerived) :
    Z.inner = Z.singleInvariant := by
  funext d
  unfold inner singleInvariant
  split_ifs with hd
  · let B := Z.term d hd
    exact B.value_of_connected (B.imageCentralizer_connected hsc) B.coordinate B.jordan
  · rfl

end InvariantSum

namespace MeasuredSystem

variable (B : X.RawFamilies)
    (h : (⟨G, q.globalKernel, χ, S, T, A, C⟩ : CoefficientCase F) ∈ X.cases)
    (hl : DescendantLevelsStatement.{u}) (hp : UnipotentRawProjectionStatement.{u,v,w,r,u})

/-- The quotient condition supplies the fixed classes at all bounded representatives. -/
def ofSimplyConnectedDerived (hsc : Q.toMultipleGroup.SimplyConnectedDerived)
    (ha : A.admissibleΓ e)
    (hproj : e ∈ A.Γell → e ∉ A.Γunip → (B.a h).Projection (q := q) C e (B.K h))
    (R : ∀ d : RationalFibre q (A.semisimple e),
      fibreWeight q (A.semisimple e) (q.imageLevels (B.K h)) (fun a => a.val.2.rep) d ≠ 0 →
        RationalFibre.BoundedRep (B.K h) d)
    (W : ∀ d hd, SystemSlice X T.arch (R d hd))
    (I : ∀ d hd, (W d hd).H.FiniteLocalUnipotent ∧
      (W d hd).data.term.OrdinaryDescent (B.K h) T.arch ((B.source h).good (R d hd).i)
        (R d hd).bounded (B.a h) (B.a (W d hd).mem)) :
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
  measured d hd := ⟨(W d hd).measuredOfFixed B hl hp ha ((B.source h).adelic (R d hd).i)
    ((W d hd).data.term.fixed_of_simplyConnectedDerived hsc) (I d hd).1 (I d hd).2⟩

theorem eventually_of_simplyConnectedDerived (q : GlobalCentralExtension G Q)
    (hsc : Q.toMultipleGroup.SimplyConnectedDerived) (hl : DescendantLevelsStatement.{u})
    (hp : UnipotentRawProjectionStatement.{u,v,w,r,u}) :
    ∀ᶠ S : Finset (Place F) in atTop, ∀ {P : CoefficientSystem.{u,v,w,r} F} {X : P.Resolved}
      (B : X.RawFamilies) (χ : q.globalKernel.Character) (T : GeometricTests χ S)
      (A : DistributionBasis χ S T) (C : CoefficientFamilies.{u,v,w,r} A) (e : A.Γ)
      (h : (⟨G, q.globalKernel, χ, S, T, A, C⟩ : CoefficientCase F) ∈ X.cases),
      A.admissibleΓ e →
      (e ∈ A.Γell → e ∉ A.Γunip → (B.a h).Projection (q := q) C e (B.K h)) →
      (∀ (d : RationalFibre q (A.semisimple e)) (p : RationalFibre.BoundedRep (B.K h) d),
        ∃ Y : SystemSlice X T.arch p, Y.H.FiniteLocalUnipotent ∧
          Y.data.term.OrdinaryDescent (B.K h) T.arch ((B.source h).good p.i)
            p.bounded (B.a h) (B.a Y.mem)) →
      ∃ Y : MeasuredSystem (q := q) X C e rationalComponentRatio unipotentBounded,
        Y.K = B.K h ∧ Y.f = B.a h ∧
        (∀ b : ∀ d : RationalFibre q (A.semisimple e), (Q.component d.val.1).points,
          (∀ d, ConjClasses.mk (b d) = d.val.2.val) →
          (Function.support fun d => fibreWeight q (A.semisimple e) (q.imageLevels (B.K h)) b d *
            Y.sum.singleInvariant d).Finite ∧
          C.aEll e = rationalDescentSum q (A.semisimple e) (q.imageLevels (B.K h)) b
            Y.sum.singleInvariant) ∧
        (InductionHypothesis G (EllipticCase.toCoefficientCase ⁻¹' X.cases) →
          Y.Smaller → Y.sum.singleInvariant = Y.sum.singleInner) := by
  filter_upwards [RationalFibre.eventually_boundedRep q inducedClassNumber rationalComponentRatio]
    with S hs
  intro P X B χ T A C e h ha hproj hY
  let R := fun d hd => Classical.choice (hs T.arch (B.K h) (B.source h).good
    (fun i => integral_of_adelicLevels (H := G) (i := i) ((B.source h).adelic i))
    χ (A.semisimple e) d hd)
  let W := fun d hd => (hY d (R d hd)).choose
  let Y := ofSimplyConnectedDerived B h hl hp hsc ha hproj R W
    (fun d hd => (hY d (R d hd)).choose_spec)
  refine ⟨Y, rfl, rfl, ?_, ?_⟩
  · intro b hb
    have hd := Y.descent unipotentOutside rationalUnipotentRatio unipotentCentralProjection
      unipotentClass invariantDescent ha
    have hw := Y.sum.weight_eq_image b hb
    unfold InvariantSum.value rationalDescentSum at hd
    unfold rationalDescentSum
    unfold InvariantSum.weight at hw hd
    simp only [hw, Y.sum.inner_eq_singleInvariant hsc] at hd
    exact hd
  · intro ih hsmall
    rw [← Y.sum.inner_eq_singleInvariant hsc, ← Y.sum.endoscopicInner_eq_singleInner hsc,
      Y.endoscopicInner_eq_inner ih hsmall coefficientRecursion]

end MeasuredSystem

namespace TrivialQuotient

/-- The noncentral quasi-split case of the simple rational formula, with
ordinary comparison and projection as inputs and arbitrary outer representatives. -/
theorem eventually_single_of_quasiSplit (G : GlobalKGroup F)
    (hsc : G.toMultipleGroup.SimplyConnectedDerived) (hg : G.toMultipleGroup.IsQuasiSplit)
    (hl : DescendantLevelsStatement.{u}) (hp : UnipotentRawProjectionStatement.{u,v,w,r,u})
    (hdim : DescendantDimensionStatement.{u}) :
    let q := globalExtension G
    ∀ᶠ S : Finset (Place F) in atTop, ∀ {P : CoefficientSystem.{u,v,w,r} F} {X : P.Resolved}
      (B : X.RawFamilies) (χ : q.globalKernel.Character) (T : GeometricTests χ S)
      (A : DistributionBasis χ S T) (C : CoefficientFamilies.{u,v,w,r} A) (e : A.Γ)
      (h : (⟨G, q.globalKernel, χ, S, T, A, C⟩ : CoefficientCase F) ∈ X.cases),
      A.admissibleΓ e → ¬ CentralΓ q A e →
      InductionHypothesis G (EllipticCase.toCoefficientCase ⁻¹' X.cases) →
      (e ∈ A.Γell → e ∉ A.Γunip → (B.a h).Projection (q := q) C e (B.K h)) →
      (∀ (d : RationalFibre q (A.semisimple e)) (p : RationalFibre.BoundedRep (B.K h) d),
        ∃ Y : SystemSlice X T.arch p, Y.H.FiniteLocalUnipotent ∧
          Y.data.term.OrdinaryDescent (B.K h) T.arch ((B.source h).good p.i)
            p.bounded (B.a h) (B.a Y.mem)) →
      ∃ Y : MeasuredSystem (q := q) X C e rationalComponentRatio unipotentBounded,
        Y.K = B.K h ∧ Y.f = B.a h ∧
        ∀ b : ∀ d : RationalFibre q (A.semisimple e), (G.component d.val.1).points,
          (∀ d, ConjClasses.mk (b d) = d.val.2.val) →
          (Function.support fun d => fibreWeight q (A.semisimple e) (B.K h) b d *
            Y.sum.singleInner d).Finite ∧
          C.aEndEll e = rationalDescentSum q (A.semisimple e) (B.K h) b Y.sum.singleInner := by
  let q := globalExtension G
  filter_upwards [MeasuredSystem.eventually_of_simplyConnectedDerived q hsc hl hp] with S hs
  intro P X B χ T A C e h ha hn ih hproj hY
  obtain ⟨Y, hK, hf, hd, he⟩ := hs B χ T A C e h ha hproj hY
  refine ⟨Y, hK, hf, fun b hb => ?_⟩
  have hlev : q.imageLevels (B.K h) = B.K h :=
    by rw [← hK, ← Y.sum.levels_eq_image, levels_eq]
  have hsum := hd b hb
  rw [he ih (Y.smaller_of_noncentral hdim hn), hlev] at hsum
  have heq : C.aEndEll e = C.aEll e :=
    DFunLike.congr_fun (((coefficientRecursion C).2.2.2.2.1 hg .elliptic e.1).1) e.2
  exact ⟨hsum.1, heq.trans hsum.2⟩

end TrivialQuotient
end Langlands.Stabilization.Geometric.Descent
