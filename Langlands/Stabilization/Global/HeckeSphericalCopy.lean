import Langlands.Stabilization.Global.HeckeSphericalTensor
import Langlands.Stabilization.Global.HeckeMultiplicity

/-! # The spherical action on a realized discrete copy -/

noncomputable section
set_option autoImplicit false
open scoped CategoryTheory.MonObj Classical
open CategoryTheory AlgebraicGeometry
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Stabilization.Global
open HeckeSpectrum

universe r

/-- For a realized copy, visibility in a covered Hecke fibre detects
precisely the presence of outside fixed vectors. On these vectors the
spherical character is the one in the joint level label. -/
def HeckeSphericalCopyStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom] (D : HeckeDiscrete X)
    {Q : Type r} (q : ↥(X.U.CA X.D) → Q) (t : ℝ) (c : Q), D.Covers q t c →
  ∀ (p : D.parts q t c) {σ : HeckeData.Symmetries F X.G}
    (π : TestAction.{0} (HeckeDiscrete.volume X) (X.D.symmetric σ)), D.Realizes p.val σ π →
    π.PreservesInner ∧ ∀ {S : Finset (Place F)} (B : X.D.ProductAt σ S),
      (∀ v, Sum.inl v ∈ S) → (∀ v ∉ finitePlacesIn S, B.K v = X.U.K v) →
      ∀ h : X.V ⊆ finitePlacesIn S,
      let J := D.level (finitePlacesIn S) h
      (D.Visible (finitePlacesIn S) p.val ↔ ∃ x : π.V, x ≠ 0 ∧ π.Fixed B.outsideUnits x) ∧
      (D.Visible (finitePlacesIn S) p.val → ∃ a : J.fibre (q ∘ classOf) t c,
        p.val ∈ J.ordinaryParts D.reductive a.val ∧
        HasSphericalCharacter π.algebraic B.unitSubgroup (awayKernel F X.G S) (J.label a.val).c ⊤)

end Langlands.Stabilization.Global
