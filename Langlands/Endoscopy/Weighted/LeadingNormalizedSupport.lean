import Langlands.Endoscopy.Weighted.LeadingAbsolute
import Langlands.Endoscopy.Weighted.FacetNormalization

/-! # Absolute support under inherited word normalization -/

namespace Langlands.Endoscopy.Weighted.Facet

open _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u

/-- Absolute support for charts built from words implies the same conclusion
for charts inheriting their root vectors from an ambient word system. -/
def LeadingAbsoluteNormalizedStatement : Prop :=
  LeadingAbsoluteStatement.{i,x,y,r,u} →
  ∀ {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    (C : Chart R P) {U : Set D.I} (W : Words U), C.NormalizedBy W →
    IsUnit (Nat.card C.p.toSplitPinning.rootDatum.weylGroup : k) →
    ∀ {Z₀ X₀ : ToralPoint D B.tameField} {d : ℚ} {Z : ToralPoint D (AlgebraicClosure k)},
      LeadingPair P.graded R Z₀ X₀ d Z →
    ∀ (v : ToralPoint D ℚ) (g : GeometricLie.Points (SeparableClosure F) C.G),
      let z := C.expand (B.geometricPoint Z₀, 0)
      let x := C.expand (B.geometricPoint (Z₀ + X₀), 0)
      C.splitBound v d (adjoint C.G (SeparableClosure F) g⁻¹ x) →
      ∃ h : GeometricLie.Points (SeparableClosure F) C.G,
        adjoint C.G (SeparableClosure F) h z = z ∧ h⁻¹ * g ∈ C.splitStabilizer v

end Langlands.Endoscopy.Weighted.Facet
