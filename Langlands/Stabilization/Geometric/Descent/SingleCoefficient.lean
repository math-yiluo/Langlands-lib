import Langlands.Stabilization.Geometric.Descent.InnerValues

/-! # The single unipotent coefficient in noncentral rational descent -/

noncomputable section

open Langlands.Global Filter
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

/-- With trivial central data, one compatible lift per bounded class suffices.
The single coefficient is independent of that choice. The endoscopic formula
upstairs is asserted for quasi-split groups. -/
def SingleCoefficientStatement : Prop :=
  DescendantLevelsStatement.{u} → UnipotentRawProjectionStatement.{u,v,w,r,u} →
  DescendantDimensionStatement.{u} →
  ∀ (F : Type u) [Field F] [NumberField F] (G : GlobalKGroup F)
    (hsc : G.toMultipleGroup.SimplyConnectedDerived),
    let q := TrivialQuotient.globalExtension G
    ∀ᶠ S : Finset (Place F) in atTop, ∀ {P : CoefficientSystem.{u,v,w,r} F} {X : P.Resolved}
      (B : X.RawFamilies) (χ : q.globalKernel.Character) (T : GeometricTests χ S)
      (A : DistributionBasis χ S T) (C : CoefficientFamilies.{u,v,w,r} A) (e : A.Γ)
      (h : (⟨G, q.globalKernel, χ, S, T, A, C⟩ : CoefficientCase F) ∈ X.cases),
      A.admissibleΓ e → ¬ CentralΓ q A e →
      InductionHypothesis G (EllipticCase.toCoefficientCase ⁻¹' X.cases) →
      (e ∈ A.Γell → e ∉ A.Γunip → (B.a h).Projection (q := q) C e (B.K h)) →
      (∀ d : RationalFibre q (A.semisimple e), Nonempty (RationalFibre.BoundedRep (B.K h) d) →
        ∃ (p : RationalFibre.BoundedRep (B.K h) d) (Y : InnerSlice X p),
          Y.Compares hsc B ((B.source h).good p.i) (B.a h)) →
      ∃! f : RationalFibre q (A.semisimple e) → ℂ,
        (∀ d, IsEmpty (RationalFibre.BoundedRep (B.K h) d) → f d = 0) ∧
        (∀ d (p : RationalFibre.BoundedRep (B.K h) d) (Y : InnerSlice X p),
          Y.Compares hsc B ((B.source h).good p.i) (B.a h) →
          f d = Y.C.aEll (Y.coordinate hsc).val ∧ f d = Y.C.aEndEll (Y.coordinate hsc).val) ∧
        ∀ b : ∀ d : RationalFibre q (A.semisimple e), (G.component d.val.1).points,
          (∀ d, ConjClasses.mk (b d) = d.val.2.val) →
          (Function.support fun d => fibreWeight q (A.semisimple e) (B.K h) b d * f d).Finite ∧
          C.aEll e = rationalDescentSum q (A.semisimple e) (B.K h) b f ∧
          (G.toMultipleGroup.IsQuasiSplit →
            C.aEndEll e = rationalDescentSum q (A.semisimple e) (B.K h) b f)

end Langlands.Stabilization.Geometric.Descent
