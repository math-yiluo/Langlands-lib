import Langlands.GroupScheme.Rational.NumberFieldHasseKernelGalois
import Langlands.Stabilization.Elliptic.TorusPlacePairing

/-! # Global realization of local torus cocycles -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.NumberFieldHasseKernel
open Langlands.Endoscopy Langlands.Endoscopy.LocalDuality
open Langlands.Stabilization.Elliptic Langlands.Stabilization.Elliptic.LocalTorusComparison

namespace Langlands.Stabilization.Ordinary.Local

variable (F : Type) [Field F] [NumberField F] (T : CommGroupScheme (Spec (CommRingCat.of F)))

/-- Local duality in the global lattice coordinates at a finite place. -/
def finiteTwistPairing (hT : IsTorus T.toGrp) (v : HeightOneSpectrum (𝓞 F)) :
    LocalTorusH1 F (v.adicCompletion F) T ≃*
      (LocalComponents F T (finiteDecomposition F v) →* ℂˣ) :=
  MulEquiv.ofBijective ((finite_family F v).choose T)
    (((finite_family F v).choose_spec.2 T hT).1)

/-- Local duality in the global lattice coordinates at a real place. -/
def realTwistPairing (hT : IsTorus T.toGrp) (w : {w : NumberField.InfinitePlace F // w.IsReal}) :
    LocalTorusH1 F w.1.Completion T ≃* (LocalComponents F T (realDecomposition F w) →* ℂˣ) :=
  MulEquiv.ofBijective ((real_family F w).choose T)
    (((real_family F w).choose_spec.2 T hT).1)

/-- The given classes are exactly the components of a single global cocycle. -/
def RealizesTorusTwist
    (c : ∀ v : HeightOneSpectrum (𝓞 F), LocalTorusH1 F (v.adicCompletion F) T)
    (r : ∀ w : {w : NumberField.InfinitePlace F // w.IsReal}, LocalTorusH1 F w.1.Completion T) :
    Prop :=
  ∃ z : TwistedConjugacy.Cocycle Gal(AlgebraicClosure F/F) (GeometricPoints T.toGrp),
    IsLocallyConstant z.val ∧
    (∀ v, IsFiniteComponent F T v (fun σ => geometricDiagonal F T.toGrp (z.val σ)) (c v)) ∧
    ∀ w, IsRealComponent F T w (fun σ => geometricDiagonal F T.toGrp (z.val σ)) (r w)

/-- Exactness at the direct sum of local cohomology groups of a torus over a number field. -/
def TorusTwistExactStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hT : IsTorus T.toGrp) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (c : ∀ v : HeightOneSpectrum (𝓞 F), LocalTorusH1 F (v.adicCompletion F) T)
    (r : ∀ w : {w : NumberField.InfinitePlace F // w.IsReal}, LocalTorusH1 F w.1.Completion T),
    (∀ v ∉ S, c v = 1) →
    (RealizesTorusTwist F T c r ↔ ∀ κ : fixedDual (geometricAction F T),
      (∏ v ∈ S, finiteTwistPairing F T hT v (c v) (localComponent F T (finiteDecomposition F v) κ)) *
        (∏ᶠ w, realTwistPairing F T hT w (r w) (localComponent F T (realDecomposition F w) κ)) = 1)

end Langlands.Stabilization.Ordinary.Local
