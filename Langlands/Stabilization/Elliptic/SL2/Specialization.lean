import Langlands.Stabilization.Elliptic.RegularStabilization
import Langlands.Stabilization.Elliptic.SL2.Transfer
import Langlands.Stabilization.Elliptic.SL2.Normalization
import Langlands.Stabilization.Elliptic.SL2.Matching

/-! # The regular stabilization formula for SL₂ in Labesse–Langlands coordinates -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.SL2

open Global GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.Generic Endoscopy.EllipticSL2
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {F : Type} [Field F] [NumberField F] {p : ∀ E : Quadratics F, Presentation E}
  {I : TraceIndex p} {e : EllipticTrace F ≃ StrongClass F (group F)}
  {L : MatrixLGroup Gal(AlgebraicClosure F/F)} {M : DualModel F (group F) L}
  {R : TripleSection F L}

/-- Use the identity twisting in the general stabilization formula. -/
def setting (a : Choice F (group F)) (hq : IsQuasiSplit (group F))
    (hsc : IsSimplyConnected a.derived) : RegularSetting F (group F) where
  J := group F
  e := InnerIdentification.refl (group F)
  a := a
  quasi := hq
  reductive := hq.isConnectedReductive
  sc := hsc

namespace TransferIndex

variable (B : TransferIndex I e M R) (T : R.Tests)

/-- Stable value of the transfer to the identity triple. -/
def neutralValue (t : EllipticTrace F) : ℂ :=
  let u := T (B.index none)
  u.measures.stableOrbital u.f (B.neutral.classes t).val

/-- Pull the transferred test function back to the norm-one torus. -/
def torusTests : TorusFunctions p := fun E x =>
  (T (B.index (some E))).f
    (affinePointsTarget (schemeTorus (p E).d).toGrp (B.torus E).iso.hom
      (CommAlgCat.of F (Adeles F)) x)

/-- Volume of the endoscopic group for the transferred test function. -/
def mass (E : Quadratics F) : ℂ := (T (B.index (some E))).measures.dg.covolume

/-- The two matching equations with independent ambient measures. -/
def TraceMatching {dg : AdelicVolume F (group F)} (N : OrbitalData I dg)
    (V : TorusVolumes p) (f : AdelicGroupPoints F (group F) → ℂ) : Prop :=
  (∀ t, B.neutralValue T t = traceVolume I V t * N.stable f t / 2) ∧
  ∀ (E : Quadratics F) (z : RegularPoints (p E).d),
    letI : Fact (¬ IsSquare (p E).d) := ⟨(p E).nonsquare⟩
    let t := I.tr ⟨E, z⟩
    ∀ P : Labels z.val,
      B.mass T E * torusValue (B.torusTests T) E z =
        traceVolume I V t *
          ∑' a, sign (p E).d (P.adelic (I.atPoint E z a)) * N.value f t a

end TransferIndex

/-- Comparison of the general matching predicate and the two sides of the
regular elliptic identity with their determinant and trace expressions. -/
def SpecializationStatement : Prop :=
  GlobalTorusTateNakayamaStatement →
  ∀ (F : Type) [Field F] [NumberField F] (p : ∀ E : Quadratics F, Presentation E)
    (I : TraceIndex p) (e : EllipticTrace F ≃ StrongClass F (group F)),
    (∀ t, (e t).geometric = I.cl t) →
    ∀ (a : Choice F (group F)) (hq : IsQuasiSplit (group F)) (hsc : IsSimplyConnected a.derived)
      (L : MatrixLGroup Gal(AlgebraicClosure F/F)) (M : DualModel F (group F) L)
      (R : TripleSection F L) (B : TransferIndex I e M R) (T : R.Tests),
      let S := setting a hq hsc
      ∀ (m : RegularOrbitalData (InnerIdentification.refl (group F)))
        (V : TorusVolumes p) (N : OrbitalData I m.dg), N.Transported V →
        ∀ (f : AdelicGroupPoints F (group F) → ℂ), Continuous f → HasCompactSupport f →
          (R.Matches S M m f T ↔ B.TraceMatching T N V f) ∧
          (∀ (E : Quadratics F) (z : RegularPoints (p E).d),
            let u := T (B.index (some E))
            u.measures.stableOrbital u.f ((B.torus E).classes z).val =
              B.mass T E * torusValue (B.torusTests T) E z / 2) ∧
          m.regularTerm f = N.elliptic f V ∧
          (R.Matches S M m f T →
            R.stableTerm S M T (B.index none) =
              (∑' t, traceVolume I V t * N.stable f t) / 2 ∧
            (∀ E, R.stableTerm S M T (B.index (some E)) =
              B.mass T E * ∑' z, torusValue (B.torusTests T) E z) ∧
            m.regularTerm f = ∑ᶠ i, (R.coefficient i : ℂ) * R.stableTerm S M T i ∧
            (∑ᶠ i, (R.coefficient i : ℂ) * R.stableTerm S M T i) =
              (∑' t, traceVolume I V t * N.stable f t) / 2 +
                ∑' E, (1 / 4 : ℂ) * B.mass T E * ∑' z, torusValue (B.torusTests T) E z)

end Langlands.Stabilization.Elliptic.SL2
