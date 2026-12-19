import Langlands.Ngo.Local.PinnedCentrePoints
import Langlands.Ngo.Local.WeilCentre
import Langlands.Ngo.Local.ArcComparison
import Langlands.Ngo.KostantCentralizerComponents
import Langlands.GroupScheme.Loop.NormalizedLoops

/-! # Constant central sections along a regular centralizer arc -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.GroupScheme.Loop Langlands.GroupScheme.ActionStabilizer
open scoped CategoryTheory.MonObj Langlands.GroupScheme.HenselianComponents

namespace Langlands.Ngo.Local
open Langlands.Endoscopy.ConnectedCentreDatum

set_option maxHeartbeats 1500000 in
/-- Constant sections meet every special fibre component. Their generic
comparison is the constant character on the cameral algebra. -/
def ArcCentreStatement : Prop :=
  KostantCentralizerComponentsStatement.{u} →
  ∀ {K : Type u} [Field K] [IsAlgClosed K] {G : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom G.X.hom] (p : SplitPinning G), GoodCharacteristic K p.base →
    ∀ b : SchemeAction G (Lie.vectorScheme G), Lie.RepresentsAdjoint G b →
    ∀ χ : Lie.vectorScheme G ⟶ toralBase K p.rootDatum, IsCharacteristicMap p χ →
    ∀ ε : toralBase K p.rootDatum ⟶ Lie.vectorScheme G, IsKostantSection p χ ε →
    ∀ (j : affinePointFunctor (regularCentralizer b ε) ⟶ Cameral.fixed K p.rootDatum),
      Cameral.IsComparison p b ε j →
    ∀ (a : toralInvariants K p.rootDatum →ₐ[K] PowerSeries K)
      [Module.Finite (PowerSeries K) (cameralAlgebra a)],
    let D := datumOfPinning p
    let C := toralBase K p.rootDatum
    letI := a.toRingHom.toAlgebra
    let A := Spec.algebraMap (toralInvariants K p.rootDatum) (PowerSeries K)
    let H := (baseChange A).obj (regularCentralizer b ε)
    let l := FixedWeil.baseComparison (PowerSeries K) (toralInvariantAction K p.rootDatum)
      (characterAction p.rootDatum) j
    ∀ [IsAffine H.X.left] [Smooth H.X.hom] [IsAffineHom H.X.hom],
    IsIso (Functor.whiskerLeft (AffineWeil.restrictScalars (PowerSeries K) (LaurentSeries K)) l) →
    letI := discResidue K
    let F := CommAlgCat.of (CommRingCat.of (PowerSeries K)) (LaurentSeries K)
    ∃ (hk : center G ≤ b.kernel) (Z : GroupScheme (Spec (CommRingCat.of K))) (z : Z ⟶ G)
      (hz : IsSchemeTheoreticCenter z) (s : (Multiplicative (D.X ⧸ Q D) →* Kˣ) → rationalPoints Z),
    let f := centerToRegularCentralizer b ε z hz hk
    let sec := constantSection C.hom A f ∘ s
    Function.Bijective s ∧ Function.Surjective (reductionComponent K H ∘ sec) ∧
      ∀ ψ, weilLoop l (sectionLoop H (sec ψ)) = weilCentre D (cameralAction a) F
        ((Units.map (algebraMap K (LaurentSeries K)).toMonoidHom).comp ψ)

end Langlands.Ngo.Local
