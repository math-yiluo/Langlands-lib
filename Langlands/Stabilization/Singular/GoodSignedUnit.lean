import Langlands.Stabilization.Singular.LocalSignedSum
import Langlands.Stabilization.Singular.NeutralUnit

/-! # The signed sums on the hyperspecial unit at a good point -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.QuotientIntegration Langlands.TraceFormula
open scoped CategoryTheory.MonObj ValuativeRel Classical
namespace Langlands.Stabilization.Singular
open GroupScheme Endoscopy.StableOrbit Geometric.Descent TwistedElliptic
open Langlands.AlgebraicGeometry.PointTopology
set_option autoImplicit false
set_option maxHeartbeats 2200000

/-- One rational class contributes. Its sign and all its character values
are one. With normalized measures every local signed sum equals one. -/
def GoodSignedUnitStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G)
    (N : IntegralModel ↥𝒪[F] F G), IsReductive N.group →
    letI : IsAffineHom G.X.hom := hG.isAffineHom
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    letI : Smooth G.X.hom := hG.smooth
    letI : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
    ∀ x : rationalPoints G, IsGoodIntegralPoint N x →
    ∀ hx : IsConnectedReductive (fullCentralizer hG x).group,
      let C := RationalClasses (Geom G) (conjugationBase x)
      let K := N.integralPoints
      let f : rationalPoints G → ℂ := (K : Set (rationalPoints G)).indicator (fun _ => 1)
      centralizerSign hG x = 1 ∧
      ∀ y : C → rationalPoints G, RepresentsLocalClasses x y →
      ∃ c : C, IsConj x (y c) ∧ (∀ d, IsConj x (y d) → d = c) ∧
        centralizerSign hG (y c) = 1 ∧ (∀ r, localClassWeight hG x hx r c = 1) ∧
        ∀ [MeasurableSpace (rationalPoints G)] [BorelSpace (rationalPoints G)]
          (dg : Measure (rationalPoints G)) [dg.IsHaarMeasure] [dg.Regular]
          (m : ∀ d, ConjugacyMeasures dg (y d)),
          (∀ d, let J := Subgroup.centralizer ({y d} : Set (rationalPoints G))
                letI := borel (LeftQuotient J)
                Integrable (Local.conjugationOrbit (y d) (H := J) le_rfl f) (m d).quotient) ∧
          (∀ d, d ≠ c → (m d).integral f = 0) ∧
          ∀ t : rationalPoints G, t⁻¹ * y c * t = x →
            let mass := (m c).di {b | t⁻¹ * b.val * t ∈ K}
            (∀ r, localSignedSum hG x hx y m f r = ((dg (K : Set (rationalPoints G)) / mass).toReal : ℂ)) ∧
            (dg (K : Set (rationalPoints G)) = 1 → mass = 1 →
              ∀ r, localSignedSum hG x hx y m f r = 1)

end Langlands.Stabilization.Singular
