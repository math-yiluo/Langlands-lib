import Langlands.Stabilization.Elliptic.RegularExpansion
import Langlands.Stabilization.Elliptic.GaloisTransfer.RegularCoefficient
import Langlands.Stabilization.Elliptic.GaloisTransfer.EndoscopicPairCorrespondence
import Langlands.Stabilization.Elliptic.GaloisTransfer.EndoscopicPairExistence
import Langlands.Global.AdelicLocalFinitenessStatement

/-! # Stabilization on strongly regular elliptic classes -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.GaloisTransfer

open _root_.AlgebraicGeometry Global Endoscopy.Generic
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {L : MatrixLGroup Gal(AlgebraicClosure F/F)}

/-- Orbital measures and a test function on the endoscopic group. -/
structure EndoscopicTest (A : GaloisEllipticTriple F L) where
  measures : RegularOrbitalData (InnerIdentification.refl A.H)
  f : AdelicGroupPoints F A.H → ℂ
  test : letI := measures.affine
         AdelicGroupPoints.IsAdelicTestFunction F A.H f

namespace TripleSection

variable (E : TripleSection F L)

/-- Endoscopic test functions for the chosen representatives. -/
abbrev Tests := ∀ i : E.reps, EndoscopicTest i.val

/-- The coefficient of §9.4, in the normalization of the global dictionary. -/
def coefficient (i : E.reps) : ℚ := i.val.D.value (E.coeff i)

variable (S : RegularSetting F G) (M : DualModel F S.J L)
  (m : RegularOrbitalData S.e) (f : AdelicGroupPoints F G → ℂ) (t : E.Tests)

/-- The matching identity (9.3.1) restricted to the classes in question. -/
def Matches : Prop :=
  ∀ (i : E.reps) (w : EndoscopicClasses M i.val) (p : RegularPair F S.J),
    ComesFrom M i.val w p →
      (t i).measures.stableOrbital (t i).f w.val = S.kappaOrbital m f p

/-- The stable term of the endoscopic group on classes with strongly regular image. -/
def stableTerm (i : E.reps) : ℂ :=
  ((E.coeff i).H.tau : ℂ) *
    ∑ᶠ w : EndoscopicClasses M i.val, (t i).measures.stableOrbital (t i).f w.val

end TripleSection

/-- The unstarred regular identity of §9.6, with arbitrary centralizer measures.
When the ambient group is a torus this includes the central classes omitted in §9.5.
Only the two torus dualities and the matching identity enter as inputs. -/
def RegularStabilizationStatement : Prop :=
  GlobalTorusTateNakayamaStatement → TorusShaDualityStatement →
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] (S : RegularSetting F G)
    {L : MatrixLGroup Gal(AlgebraicClosure F/F)} (M : DualModel F S.J L)
    (E : TripleSection F L) (m : RegularOrbitalData S.e) (f : AdelicGroupPoints F G → ℂ)
    (t : E.Tests), AdelicGroupPoints.IsAdelicTestFunction F G f → E.Matches S M m f t →
      {q : Σ i : E.reps, EndoscopicClasses M i.val |
        (t q.1).measures.stableOrbital (t q.1).f q.2.val ≠ 0}.Finite ∧
      (Function.support (E.stableTerm S M t)).Finite ∧
      m.regularTerm f = ∑ᶠ i, (E.coefficient i : ℂ) * E.stableTerm S M t i

end Langlands.Stabilization.Elliptic.GaloisTransfer
