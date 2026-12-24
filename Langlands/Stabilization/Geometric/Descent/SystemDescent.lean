import Langlands.Stabilization.Geometric.Descent.SystemSlice

/-! # Invariant descent and independence of the individual rational terms -/

open Langlands.Global Langlands.GroupScheme Filter
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

/-- Descent at sufficiently large sets of places, from the raw scalar formulas,
measure and slice inputs, with uniqueness after extension by zero at weight zero. -/
def SystemDescentStatement : Prop :=
  ∀ (hc : RationalComponentRatioStatement.{u}) (hb : UnipotentBoundedStatement.{u}),
    InducedClassNumberStatement.{u} → UnipotentOutsideStatement.{u} →
    RationalUnipotentRatioStatement.{u} → UnipotentCentralProjectionStatement.{u,v,w,r,u} →
    UnipotentClassStatement.{u} →
    ∀ (F : Type u) [Field F] [NumberField F] (G Q : GlobalKGroup F)
      (q : GlobalCentralExtension G Q), ∀ᶠ S : Finset (Place F) in atTop,
      ∀ (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S)
        (K : ∀ i, Levels (G.component i).G) (hK : ∀ i, HyperspecialOutside S (K i)),
        (∀ i, ∀ᶠ v in cofinite, G.integralLevels i v ≤ K i v) →
        ∀ (χ : q.globalKernel.Character), χ.TrivialOnBoundedOutside S →
        ∀ (T : GeometricTests χ S) (A : DistributionBasis χ S T) (C : CoefficientFamilies.{u,v,w,r} A)
          (P : CoefficientSystem.{u,v,w,r} F) (X : P.Resolved),
          (⟨G, q.globalKernel, χ, S, T, A, C⟩ : CoefficientCase F) ∈ X.cases →
          ∀ (e : A.Γ), e ∈ A.Γell → A.admissibleΓ e →
          ∀ (f : RawInvariant χ S), f.Projection C e K →
          (∀ (d : RationalFibre q (A.semisimple e)) (p : RationalFibre.BoundedRep K d),
            ∃ W : SystemSlice X hS p, Nonempty (W.data.MeasuredSlice f hc hb (hK p.i))) →
          let c := A.semisimple e
          let w := fibreWeight q c (q.imageLevels K) (fun d => d.val.2.rep)
          let terms := fun a : RationalFibre q c → ℂ =>
            ∀ d, (w d = 0 → a d = 0) ∧ (w d ≠ 0 → ∃ (p : RationalFibre.BoundedRep K d)
              (W : SystemSlice X hS p), Nonempty (W.data.MeasuredSlice f hc hb (hK p.i)) ∧
                a d = W.data.term.value)
          (∃! a, terms a) ∧ ∀ a, terms a →
            ∀ (b : ∀ d : RationalFibre q c, (Q.component d.val.1).points),
              (∀ d, ConjClasses.mk (b d) = d.val.2.val) →
              (Function.support fun d => fibreWeight q c (q.imageLevels K) b d * a d).Finite ∧
              C.aEll e = rationalDescentSum q c (q.imageLevels K) b a

end Langlands.Stabilization.Geometric.Descent
