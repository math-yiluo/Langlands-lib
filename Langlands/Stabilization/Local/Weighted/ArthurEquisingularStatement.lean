import Langlands.Stabilization.Local.Weighted.ArthurResidualStatement
import Langlands.Stabilization.Local.Weighted.ArthurStableStatement
import Langlands.Stabilization.Local.TwistedGeometric
import Langlands.Stabilization.Local.Weighted.RadicalSupportStatement
import Langlands.Stabilization.Local.Weighted.CentralComparison
import Langlands.LocalField.CharZeroPadicRealization

/-! # Stable comparison for equisingular support and for small root multiplicities -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology Classical Langlands.CharZeroLocalField
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open TraceFormula.Local GMFamily Twisted Endoscopy.Weighted.OrbitalGerm
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe w

def ArthurEquisingularLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {M : SourceSpace F},
    (∀ {X : SourceSpace F} (L : SourceLevi X M) (δ : sourceGeom M),
      δ.val ∈ regularGeom L ⊔ equisingularSupport L →
        ∃ O, Carried (M := M) δ O ∧ ∀ y ∈ closure O, 0 < L.L.jac y) ∧
    ∀ {N : Type} [PartialOrder N] [Fintype N] {G : N → SourceSpace F}
      {L : ∀ g, SourceLevi (G g) M} {D : PointFamily.{w} L} (P : PointMeasures D)
      (g : N) (t : LocalTriplet (G g)), (G g).α = Iso.refl _ → M.α = Iso.refl _ →
    ∀ (S : StableInputs t (L g)) (B : LocalSystemB (G g))
      (H : Submodule ℂ (Dist M.tests)) (V : ArthurStableData S),
    let A := fun p => D.A p g
    let Q := fun p => D.Q p g
    let U := S.invariant B.unit
    let J := fun p => (A p).D.arthurWeightedJ (A p).jordan (Q p) (A p).C (A p).measure (G g).D.ω
    let Z := fun p => 0 < (L g).L.jac p ∧
      ∀ β ∈ (Q p).roots, ¬ (Q p).U β ≤ (A p).jordan.extensionLevi (Q p).K
    let R := fun p => (restrictedRoots (A p).a (A p).R).erase 0
    let Y := fun p => 6 < residueChar F ∧
      IndivisibleSystem (Q p).roots (indivisibleRoots (Q p).roots) ∧
      ∀ α ∈ indivisibleRoots (R p), (7 : ℕ) • α ∉ R p ∧
        ∀ n : ℕ, 0 < n → n • α ∈ R p → (A p).D.χ (n • α) = n • (A p).D.χ α
    P.Presentation → U.J = P.weighted g →
    (∀ p, Z p → (Q p).roots = ∅) ∧
    (∀ p, Z p ∨ Y p → ∀ f, U.J (P.generator p) f = J p f ∧
      Tendsto ((A p).D.arthurSum (A p).jordan (Q p) (A p).C (A p).measure (G g).D.ω f)
        (𝓝[(A p).directions] 1) (𝓝 (U.J (P.generator p) f))) ∧
    (((H ≤ regularGeom (L g) ⊔ equisingularSupport (L g) ∧
        ∀ p, 0 < (L g).L.jac p → Z p) ∨ (∀ p, Y p)) →
      (∀ p, Z p ∨ Y p → ∀ f, V.invariant.J (P.generator p) f = J p f) →
      (∀ δ : sourceGeom M, δ.val ∈ H → U.J δ = V.invariant.J δ) ∧
      (V.Matched B H → V.ProperLevis B H → ∀ I E, V.Equations H I E →
        MeasuredAgreement M (G g) (H ⊓ stableSourceGeom M S.levi) (S.integral B.unit) E))

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.ArthurEquisingularLaws
