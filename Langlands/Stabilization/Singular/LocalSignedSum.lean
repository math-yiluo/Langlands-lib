import Langlands.Stabilization.Singular.LocalWeightParameter

/-! # Local signed orbital sums on the finite parameter quotient -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Stabilization.Singular
open GroupScheme GroupScheme.AlgebraicFundamentalGroup Endoscopy.LocalDuality
open Endoscopy.StableOrbit Geometric.Descent TwistedElliptic
open Langlands.AlgebraicGeometry.PointTopology
set_option autoImplicit false
set_option maxHeartbeats 1500000

section
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
  (hG : IsConnectedReductive G) (x : rationalPoints G)
  (hx : IsConnectedReductive (fullCentralizer hG x).group)

/-- A weight indexed by the parameter class. The statement below specifies
it uniquely on every fixed representative. -/
def localClassWeight
    (r : LocalParameterQuotient F (AlgebraicClosure F) hx hG (fullCentralizer hG x).hom) :
    RationalClasses (Geom G) (conjugationBase x) → ℂˣ :=
  Classical.epsilon fun W => ∃ κ,
    localParameterClass F (AlgebraicClosure F) hx hG (fullCentralizer hG x).hom κ = r ∧
    IsSingularWeight hG x hx κ W

/-- Signed orbital integral at one representative, using the given compatible measures. -/
def signedLocalTerm [TopologicalSpace (rationalPoints G)] [IsTopologicalGroup (rationalPoints G)]
    [MeasurableSpace (rationalPoints G)] [BorelSpace (rationalPoints G)]
    (y : rationalPoints G) {dg : Measure (rationalPoints G)}
    (m : ConjugacyMeasures dg y) (f : rationalPoints G → ℂ) : ℂ :=
  ((centralizerSign hG y : ℤ) : ℂ) * m.integral f

/-- The local κ-orbital sum with the signs of the connected centralizers. -/
def localSignedSum [TopologicalSpace (rationalPoints G)] [IsTopologicalGroup (rationalPoints G)]
    [MeasurableSpace (rationalPoints G)] [BorelSpace (rationalPoints G)]
    (y : RationalClasses (Geom G) (conjugationBase x) → rationalPoints G)
    {dg : Measure (rationalPoints G)} (m : ∀ c, ConjugacyMeasures dg (y c))
    (f : rationalPoints G → ℂ)
    (r : LocalParameterQuotient F (AlgebraicClosure F) hx hG (fullCentralizer hG x).hom) : ℂ :=
  ∑ᶠ c, (localClassWeight hG x hx r c : ℂ) * signedLocalTerm hG (y c) (m c) f
end

/-- Well-defined character weights, the stable sum at the unit parameter,
and finite Fourier recovery of each signed orbital integral. -/
def LocalSignedSumStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G)
    (x : rationalPoints G) (hx : IsConnectedReductive (fullCentralizer hG x).group),
    let K := AlgebraicClosure F
    let I := fullCentralizer hG x
    let C := RationalClasses (Geom G) (conjugationBase x)
    let R := LocalParameterQuotient F K hx hG I.hom
    let W := localClassWeight hG x hx
    let q := localParameterClass F K hx hG I.hom
    letI : IsAffineHom G.X.hom := hG.isAffineHom
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    letI : Smooth G.X.hom := hG.smooth
    letI : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
    Finite C ∧ Finite R ∧ (∃ y, RepresentsLocalClasses x y) ∧
    (∀ κ w, IsSingularWeight hG x hx κ w ↔ w = W (q κ)) ∧
    W 1 = 1 ∧ (∀ r s, W (r * s) = W r * W s) ∧
    ∀ [MeasurableSpace (rationalPoints G)] [BorelSpace (rationalPoints G)]
      (dg : Measure (rationalPoints G)) [dg.IsHaarMeasure] [dg.Regular] [dg.IsMulRightInvariant]
      (y : C → rationalPoints G), RepresentsLocalClasses x y →
      ∀ (m : ∀ c, ConjugacyMeasures dg (y c)) (f : rationalPoints G → ℂ),
        let O := localSignedSum hG x hx y m f
        O 1 = ∑ᶠ c, signedLocalTerm hG (y c) (m c) f ∧
        ∀ c, (Nat.card R : ℂ)⁻¹ * (∑ᶠ r : R, ((W r c)⁻¹ : ℂˣ) * O r) =
          signedLocalTerm hG (y c) (m c) f

end Langlands.Stabilization.Singular
