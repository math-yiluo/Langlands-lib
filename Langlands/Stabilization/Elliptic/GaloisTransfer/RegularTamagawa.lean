import Langlands.Stabilization.Elliptic.RegularTamagawa
import Langlands.Stabilization.Elliptic.GaloisTransfer.RegularStabilization

/-! # Tamagawa volume evaluations for general Galois endoscopic triples -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.GaloisTransfer

open _root_.AlgebraicGeometry GroupScheme Global Endoscopy.Generic
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {L : MatrixLGroup Gal(AlgebraicClosure F/F)}

namespace TripleSection

variable (E : TripleSection F L) (S : RegularSetting F G) (M : DualModel F S.J L)
  (m : RegularOrbitalData S.e) (f : AdelicGroupPoints F G → ℂ) (t : E.Tests)

/-- Stable orbital integral with the chosen centralizer measures themselves. -/
def ordinaryStable (i : E.reps) (w : StrongClass F i.val.H) : ℂ :=
  ∑ᶠ a, (t i).measures.orbital (t i).f w a

/-- The matching condition with unscaled orbital integrals. -/
def OrdinaryMatches : Prop :=
  ∀ (i : E.reps) (w : EndoscopicClasses M i.val) (p : RegularPair F S.J),
    ComesFrom M i.val w p → E.ordinaryStable t i w.val = S.ordinaryKappa m f p

/-- The two ambient volume evaluations used for the coefficients. -/
def GroupVolumes : Prop :=
  KottwitzVolume S.a m.dg ∧ ∀ i : E.reps,
    KottwitzVolume (AlgebraicFundamentalGroup.chosenChoice F i.val.H
      i.val.quasiSplit.isConnectedReductive) (t i).measures.dg

/-- The coefficient with the full Tamagawa numbers of `G` and `H`. -/
def volumeCoefficient (i : E.reps) : ℝ :=
  m.dg.covolume * (t i).measures.dg.covolume⁻¹ * (Nat.card i.val.D.Out : ℝ)⁻¹

/-- The stable term with the full Tamagawa number of the endoscopic group. -/
def volumeStableTerm (i : E.reps) : ℂ :=
  ((t i).measures.dg.covolume : ℂ) *
    ∑ᶠ w : EndoscopicClasses M i.val, E.ordinaryStable t i w.val

end TripleSection

/-- The measure comparison and regular stabilization in the Tamagawa convention for
triples with individual Galois lifts in the endoscopic extension. -/
def RegularTamagawaStatement : Prop :=
  GlobalTorusTateNakayamaStatement → TorusShaDualityStatement →
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] (S : RegularSetting F G)
    {L : MatrixLGroup Gal(AlgebraicClosure F/F)} (M : DualModel F S.J L)
    (E : TripleSection F L) (m : RegularOrbitalData S.e) (f : AdelicGroupPoints F G → ℂ)
    (t : E.Tests), AdelicGroupPoints.IsAdelicTestFunction F G f →
    m.Ono → (∀ i : E.reps, (t i).measures.Ono) →
      m.regularTerm f = S.torusTerm m f ∧
      (E.Matches S M m f t ↔ E.OrdinaryMatches S M m f t) ∧
      (E.OrdinaryMatches S M m f t →
        S.torusTerm m f = ∑ᶠ i, (E.coefficient i : ℂ) * E.stableTerm S M t i) ∧
      (E.GroupVolumes S m t →
        (∀ i, (E.coefficient i : ℝ) = E.volumeCoefficient S m t i ∧
          E.stableTerm S M t i = E.volumeStableTerm S M t i) ∧
        (E.OrdinaryMatches S M m f t →
          S.torusTerm m f = ∑ᶠ i, (E.volumeCoefficient S m t i : ℂ) * E.volumeStableTerm S M t i))

end Langlands.Stabilization.Elliptic.GaloisTransfer
