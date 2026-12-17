import Langlands.Ngo.Local.CameralNormalization
import Langlands.Ngo.Local.ConductorRank
import Langlands.GroupScheme.FixedWeil.Rank
import Langlands.GroupScheme.IntegralModel.AffineComparison

/-! # Split rank of the special fibre of the normalized fixed Weil group -/

set_option autoImplicit false
noncomputable section

universe u v z

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme

namespace Langlands.Ngo.Local

variable {K : Type u} [Field K]

/-- Pull a disc group back along the constant coefficient map. -/
abbrev specialFibre (H : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))) :
    GroupScheme (Spec (CommRingCat.of K)) :=
  letI := discResidue K
  (baseChange (Spec.algebraMap (PowerSeries K) K)).obj H

theorem isAffine_specialFibre (H : GroupScheme (Spec (CommRingCat.of (PowerSeries K))))
    [IsAffine H.X.left] : IsAffine (specialFibre H).X.left := by
  let _ := discResidue K
  change IsAffine (Limits.pullback H.X.hom (Spec.algebraMap (PowerSeries K) K))
  infer_instance

/-- A representation on the disc represents the restricted functor on the special fibre. -/
def specialPointsIso {H : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))}
    {F : CommAlgCat.{u} (CommRingCat.of (PowerSeries K)) ⥤ GrpCat.{u}}
    (d : affinePointFunctor H ≅ F) :
    letI := discResidue K
    affinePointFunctor (specialFibre H) ≅ AffineWeil.restrictScalars (PowerSeries K) K ⋙ F := by
  letI := discResidue K
  exact AffinePointComparison.scalarIso K H ≪≫
    Functor.isoWhiskerLeft (AffineWeil.restrictScalars (PowerSeries K) K) d

/-- For the normalized cameral fixed Weil group the toric rank drops by the conductor. -/
def CameralRankStatement : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (ι : Type v) [Finite ι]
    (X : Type u) (Y : Type z) [AddCommGroup X] [AddCommGroup Y]
    [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    (P : RootDatum ι X Y) [P.IsReduced] (b : P.Base), GoodCharacteristic K b →
    ∀ (a : toralInvariants K P →ₐ[K] PowerSeries K), a (rootDiscriminant K P) ≠ 0 →
    ∀ x, IsCameralLift a x → ∀ h : HasFreeOrbit (LaurentSeries K) (toralAction K P) x,
    ∀ (H : CommGroupScheme (Spec (CommRingCat.of (PowerSeries K)))) [IsAffine H.toGrp.X.left],
      (affinePointFunctor H.toGrp ≅ FixedWeil.pointFunctor (normalizedAction a) (characterAction P)) →
      splitRank (specialFibre H.toGrp) + ↑(cameralConductor P x h) = ↑(Module.finrank ℤ X)

end Langlands.Ngo.Local
