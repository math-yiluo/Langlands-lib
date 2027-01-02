import Langlands.Stabilization.Geometric.Descent.TransferBoundaryPairing
import Langlands.Stabilization.Elliptic.AdelicTorusDualityProof
import Langlands.Stabilization.TwistedElliptic.FactoredZExtensionProof
import Langlands.Stabilization.TwistedElliptic.ZExtensionHasseLift

/-! # Hasse pairings and simultaneous lifts to a cocenter -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Endoscopy.LocalDuality
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Stabilization.Geometric.Descent.Transfer

open Elliptic Singular TwistedElliptic.HasseFinite NumberFieldHasseKernel Parameter

variable {F : Type} [Field F] [NumberField F]
    {G I J : GroupScheme (Spec (CommRingCat.of F))} {hI : IsConnectedReductive I}
    {R T D : CommGroupScheme (Spec (CommRingCat.of F))}

/-- Evaluation with the arithmetic fundamental class normalization. -/
def tate (hR : IsTorus R.toGrp) : TorusAdeleH1 F R ≃* (Components (geometricAction F R) →* ℂˣ) :=
  (globalTorusTateNakayama F R hR).2.exists.choose

theorem tate_spec (hR : IsTorus R.toGrp) (x : TorusAdeleH1 F R)
    (κ : fixedDual (geometricAction F R)) (v : ℂˣ) :
    tate hR x (component _ κ) = v ↔ HasAdelicTorusValue F R x κ v :=
  (globalTorusTateNakayama F R hR).2.exists.choose_spec x κ v

/-- Compatibility required of one family of Hasse pairings over `F`. -/
structure HasseFamily (F : Type) [Field F] [NumberField F] where
  pairing : ∀ {H : GroupScheme (Spec (CommRingCat.of F))} (hH : IsConnectedReductive H),
    NumberFieldHasseKernel F H ≃ AddChar (DualCentreSha hH) ℂ
  finite : ∀ {H : GroupScheme (Spec (CommRingCat.of F))} (hH : IsConnectedReductive H), Finite (DualCentreSha hH)
  neutral : ∀ {H : GroupScheme (Spec (CommRingCat.of F))} (hH : IsConnectedReductive H), pairing hH trivial = 1
  torus : ∀ {H : GroupScheme (Spec (CommRingCat.of F))} (hH : IsConnectedReductive H) {D : CommGroupScheme (Spec (CommRingCat.of F))}
    (hD : IsTorus D.toGrp) (p : H ⟶ D.toGrp) (x : NumberFieldHasseKernel F H) (a),
    pairing hD.isConnectedReductive_of_fieldSplitting (NumberFieldHasseKernel.map p x) a =
      pairing hH x (dualCentreShaMap hH hD.isConnectedReductive_of_fieldSplitting p a)
  cover : ∀ {H : GroupScheme (Spec (CommRingCat.of F))} (hH : IsConnectedReductive H) (z : ZExtension H)
    (x : NumberFieldHasseKernel F z.H) (a),
    pairing hH (NumberFieldHasseKernel.map z.p x) a = pairing z.isZExtension.source_reductive x
      (dualCentreShaMap z.isZExtension.source_reductive hH z.p a)
  adjoint : ∀ {R T D : CommGroupScheme (Spec (CommRingCat.of F))}
    {i : R ⟶ T} {p : T ⟶ D} (S : TorusSequence i p) [IsAffine D.toGrp.X.left],
    S.Adjoint (tate S.kernelTorus) (pairing S.red)

/-- A single family supplies all three pairings in the comparison of the
 Hasse kernels of a group and its centralizer. -/
def HasseFamily.data (A : HasseFamily F) (hI : IsConnectedReductive I)
    (hG : IsConnectedReductive G) (i : I ⟶ G) (j : J ⟶ G) (hj : IsDerivedSubgroup j)
    (hJ : IsSimplyConnected J) (q : G ⟶ D.toGrp) (hD : IsTorus D.toGrp)
    (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range j) q) : HasseData hI hG i (D := J) :=
  let h := hD.isConnectedReductive_of_fieldSplitting
  ⟨j, hj, hJ, D, hD, q, hq, A.pairing hG, A.pairing hI, A.pairing h,
    A.finite hG, A.finite hI, A.finite h, A.neutral hG, A.neutral hI, A.neutral h,
    A.torus hG hD q, A.torus hI hD (i ≫ q)⟩

/-- The two maps used to compare the pairing of a reductive group with
 that of a torus via a z-extension. -/
structure HasseCover (I : GroupScheme (Spec (CommRingCat.of F))) where
  z : ZExtension I
  J : GroupScheme (Spec (CommRingCat.of F))
  j : J ⟶ z.H
  derived : IsDerivedSubgroup j
  sc : IsSimplyConnected J
  D : CommGroupScheme (Spec (CommRingCat.of F))
  torus : IsTorus D.toGrp
  q : z.H ⟶ D.toGrp
  quotient : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range j) q

namespace HasseCover

theorem nonempty (h : IsConnectedReductive I) : Nonempty (HasseCover I) := by
  obtain ⟨z, -⟩ := exists_factored_zExtension h
  obtain ⟨J, j, hj, hJ⟩ := z.isZExtension.derived_simplyConnected
  obtain ⟨D, q, _, hq, hD, _⟩ := cocenterQuotientExistence F z.H J j z.isZExtension.source_reductive hj
  exact ⟨⟨z, J, j, hj, hJ, D, hD, q, hq⟩⟩

variable (C : HasseCover I)

abbrev red := C.torus.isConnectedReductive_of_fieldSplitting
abbrev source := C.z.isZExtension.source_reductive

theorem surjective : Function.Surjective (NumberFieldHasseKernel.map (F := F) C.z.p) := by
  obtain ⟨A, m, r, hm, hr⟩ := zExtensionFactorization C.z
  exact surjective_zExtension C.z hm r hr

theorem bijective : Function.Bijective (dualCentreShaMap C.source C.red C.q) :=
  sha_bijective _ _ _ (cocenterClasses torusFundamental F (AlgebraicClosure F) C.z.H C.J C.source
    C.j C.derived C.sc C.D C.torus C.q C.quotient).1

def lift (x : NumberFieldHasseKernel F I) : NumberFieldHasseKernel F C.z.H := (C.surjective x).choose

def project (x : NumberFieldHasseKernel F I) : NumberFieldHasseKernel F C.D.toGrp :=
  NumberFieldHasseKernel.map C.q (C.lift x)

def dual (a : DualCentreSha hI) : DualCentreSha C.red :=
  (C.bijective.surjective (dualCentreShaMap C.source hI C.z.p a)).choose

theorem lift_spec (x : NumberFieldHasseKernel F I) :
    NumberFieldHasseKernel.map C.z.p (C.lift x) = x := (C.surjective x).choose_spec

theorem dual_spec (a : DualCentreSha hI) :
    dualCentreShaMap C.source C.red C.q (C.dual a) = dualCentreShaMap C.source hI C.z.p a :=
  (C.bijective.surjective _).choose_spec

theorem pairing (A : HasseFamily F) (x : NumberFieldHasseKernel F I) (a : DualCentreSha hI) :
    A.pairing C.red (C.project x) (C.dual a) = A.pairing hI x a := by
  unfold project
  rw [A.torus C.source C.torus C.q, C.dual_spec, ← A.cover hI C.z, C.lift_spec]

end HasseCover
end Langlands.Stabilization.Geometric.Descent.Transfer
