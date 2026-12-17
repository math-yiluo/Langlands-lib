import Langlands.Ngo.DeltaCodimension.SplitDefect
import Langlands.Ngo.Hitchin.JetInterpolation
import Langlands.Ngo.Hitchin.Curve
import Langlands.Ngo.DeltaStrata
import Langlands.AlgebraicGeometry.PositiveSupport
import Langlands.AlgebraicGeometry.OpenBlockEvaluation

/-! # The incidence estimate for a scheme of sections with local defects -/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.AlgebraicSpace
open Langlands.AlgebraicGeometry.Picard
open scoped ENat

universe u v w z

namespace Langlands.Ngo.DeltaCodimension

open Hitchin

/-- Each positive local weight is the split defect of the actual section in some
invariant coordinates along the prescribed formal disc. The chart and the generators
are defined over the field of the disc, which may be smaller than the parameter field. -/
def HasLocalDefectCharts {k : Type u} [Field k] {X : Over (Spec (.of k))}
    {ι : Type v} [Finite ι] {M : Type w} {M' : Type z} [AddCommGroup M] [AddCommGroup M']
    [Module.Free ℤ M] [Module.Finite ℤ M] (P : RootDatum ι M M')
    {C : Over X.left} {A U : Over (Spec (.of k))}
    (e : (schemeYoneda (Spec (.of k))).obj A ≅ base X C) (j : U ⟶ A)
    (W : GeometricWeight X U) : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ Spec (.of k))
    (δ : FormalDisc X t) (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (φ : K →+* Ω)
    (b : Spec (.of Ω) ⟶ U.left) (hb : b ≫ U.hom = Spec.map (CommRingCat.ofHom φ) ≫ t)
    (x : Over.mk (b ≫ U.hom) ⟶ X),
    Spec.map (CommRingCat.ofHom φ) ≫ δ.point = x.left → 0 < W Ω b x →
    ∃ (F : ToralGenerators K P)
      (τ : DiscTrivialization C δ (ULift.{u} (Fin (Module.finrank ℤ M)))),
      let s := pointSection e (b ≫ j.left) (by simpa using hb :
        (b ≫ j.left) ≫ A.hom = Spec.map (CommRingCat.ofHom φ) ≫ t)
      HasSplitDefect φ F (fun i => localArc φ δ rfl τ s (ULift.up i)) (W Ω b x)

/-- For a fixed family of linear coefficient spaces and split root datum the degree
threshold is uniform over all representations of the section functor and all opens
whose geometric defect is a sum of local defects in split charts. -/
def SectionIncidenceStatement : Prop :=
  ∀ (k : Type u) [Field k] (X : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [GeometricallyConnected X.hom]
    (ι : Type v) [Finite ι] (M : Type w) (M' : Type z) [AddCommGroup M] [AddCommGroup M']
    [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ M'] [Module.Finite ℤ M']
    (P : RootDatum ι M M') [P.IsReduced] (β : P.Base), GoodCharacteristic k β →
    ∀ c : LineBundle X.left → Over X.left, IsLinearCoefficientFamily X c →
    ∀ d : ℕ, ∃ N : ℕ, ∀ D : LineBundle X.left, (N : ℤ) < Curve.degree X D →
    ∀ (A U : Over (Spec (.of k))) [IsLocallyNoetherian U.left]
      (e : (schemeYoneda (Spec (.of k))).obj A ≅ base X (c D))
      (j : U ⟶ A) [IsOpenImmersion j.left] (W : GeometricWeight X U)
      (Δ : GeometricDeltaFunction U.left), DeltaExtensionInvariant U.left Δ →
      (∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (b : Spec (.of Ω) ⟶ U.left),
        ∃ s : Finset (Over.mk (b ≫ U.hom) ⟶ X),
          (∀ x, x ∈ s ↔ 0 < W Ω b x) ∧ ∑ x ∈ s, W Ω b x = Δ Ω b) →
      HasLocalDefectCharts P e j W →
      let S := deltaStratum (A := U.left) (deltaAtPoint U.left Δ) d
      S = ⋃ p : Composition d, partitionLocus W p ∧ (d : ℕ∞) ≤ schemeCodim S

end Langlands.Ngo.DeltaCodimension
