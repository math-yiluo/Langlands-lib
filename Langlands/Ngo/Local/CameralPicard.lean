import Langlands.Ngo.Local.NormalizedPicard
import Langlands.Ngo.Local.RootDifferential
import Langlands.Ngo.Local.LieDefect
import Langlands.Ngo.Local.CameralRank

/-! # Local Picard comparison and dimension on the cameral disc -/

noncomputable section

universe u v z

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.GroupScheme.IntegralModel

namespace Langlands.Ngo.Local

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- The Néron model, geometric Picard quotient, dimension and conductor
formulas for a specified comparison over the disc. -/
def CameralPicardResult {K : Type u} [Field K] {I : Type v} [Finite I]
    {X : Type u} {Y : Type z} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum I X Y}
    (a : toralInvariants K P →ₐ[K] PowerSeries K)
    (G : CommGroupScheme (Spec (CommRingCat.of (PowerSeries K))))
    [IsAffine G.toGrp.X.left] [Smooth G.toGrp.X.hom]
    (j : affinePointFunctor G.toGrp ⟶ FixedWeil.pointFunctor (cameralAction a) (characterAction P))
    (hj : IsIso (Functor.whiskerLeft
      (AffineWeil.restrictScalars (PowerSeries K) (LaurentSeries K)) j)) : Prop :=
    ∃ _ : Module.Finite (PowerSeries K) (cameralAlgebra a),
    haveI : IsAffineHom G.toGrp.X.hom := isAffineHom_of_isAffine _
    HasNormalizedPicard (cameralAction a) (characterAction P) G j hj ∧
    Module.Finite K (lieDefect a) ∧
    (∃ D : IndSchemePresentation (k := CommRingCat.of K) (grassmannian G.toGrp), D.FiniteType) ∧
    (∀ D : IndSchemePresentation (k := CommRingCat.of K) (grassmannian G.toGrp),
      D.dim = (↑(↑(lieDefectDimension a) : ℕ∞) : WithBot ℕ∞)) ∧
    (∀ (H : CommGroupScheme (Spec (CommRingCat.of (PowerSeries K))))
      [IsAffine H.toGrp.X.left] [Smooth H.toGrp.X.hom]
      (d : affinePointFunctor H.toGrp ≅
        FixedWeil.pointFunctor (normalizedAction a) (characterAction P)),
      haveI : IsAffineHom H.toGrp.X.hom := isAffineHom_of_isAffine _
      (∃ U : IndSchemePresentation (k := CommRingCat.of K) (grassmannian H.toGrp), U.FiniteType) ∧
      lieColength (AffinePointComparison.map
        (normalizedComparison (LaurentSeries K) (cameralAction a) (characterAction P) j d)) =
        ↑(lieDefectDimension a) ∧
      ∀ x, IsCameralLift a x → ∀ h : HasFreeOrbit (LaurentSeries K) (toralAction K P) x,
        splitRank (specialFibre H.toGrp) + ↑(cameralConductor P x h) = ↑(Module.finrank ℤ X)) ∧
    (∃ x, IsCameralLift a x) ∧
    ∀ x, IsCameralLift a x → ∃ h : HasFreeOrbit (LaurentSeries K) (toralAction K P) x,
      let π := cameralMonodromy P x h
      (∃! f : TameInertia K →* P.weylGroup, f.comp (tameProjection K) = π) ∧
      2 * lieDefectDimension a + cameralConductor P x h = discriminantOrder a ∧
      ∀ ζ : K, IsPrimitiveRoot ζ (Nat.card P.weylGroup) →
        (∃ σ : Inertia K, ActsBy K σ (Nat.card P.weylGroup) ζ) ∧
        ∀ σ : Inertia K, ActsBy K σ (Nat.card P.weylGroup) ζ →
          Subgroup.zpowers (π σ) = π.range ∧
          cameralConductor P x h = generatorConductor (lieAction K P) (π σ)

/-- Local Picard comparison for a generically regular arc and a smooth
affine commutative group with the integral tangent and generic comparisons. -/
def CameralPicardStatement : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (I : Type v) [Finite I]
    (X : Type u) (Y : Type z) [AddCommGroup X] [AddCommGroup Y]
    [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    (P : RootDatum I X Y) [P.IsReduced] (b : P.Base), GoodCharacteristic K b →
    ∀ (a : toralInvariants K P →ₐ[K] PowerSeries K), a (rootDiscriminant K P) ≠ 0 →
    ∀ (G : CommGroupScheme (Spec (CommRingCat.of (PowerSeries K))))
      [IsAffine G.toGrp.X.left] [Smooth G.toGrp.X.hom]
      (j : affinePointFunctor G.toGrp ⟶
        FixedWeil.pointFunctor (cameralAction a) (characterAction P))
      (hj : IsIso (Functor.whiskerLeft
        (AffineWeil.restrictScalars (PowerSeries K) (LaurentSeries K)) j)),
        FixedWeil.TangentComparison j → CameralPicardResult a G j hj

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- Specialization to the pullback of a group representing the cameral
root functor on the toral quotient. -/
theorem CameralPicardStatement.of_root (h : CameralPicardStatement.{u,v,z}) :
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (I : Type v) [Finite I]
    (X : Type u) (Y : Type z) [AddCommGroup X] [AddCommGroup Y]
    [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    (P : RootDatum I X Y) [P.IsReduced] (b : P.Base), GoodCharacteristic K b →
    ∀ (a : toralInvariants K P →ₐ[K] PowerSeries K), a (rootDiscriminant K P) ≠ 0 →
    ∀ (J : CommGroupScheme (Spec (CommRingCat.of (toralInvariants K P))))
      [IsAffine J.toGrp.X.left] [Smooth J.toGrp.X.hom]
      (e : affinePointFunctor J.toGrp ≅ Cameral.rootFunctor K P),
    let G := arcGroup a J
    let j := arcRootComparison a e
    ∃ (_ : Module.Finite (PowerSeries K) (cameralAlgebra a))
      (_ : IsAffine G.toGrp.X.left) (_ : Smooth G.toGrp.X.hom)
      (hj : IsIso (Functor.whiskerLeft
        (AffineWeil.restrictScalars (PowerSeries K) (LaurentSeries K)) j)),
    haveI : IsAffineHom G.toGrp.X.hom := isAffineHom_of_isAffine _
    HasNormalizedPicard (cameralAction a) (characterAction P) G j hj ∧
    Module.Finite K (lieDefect a) ∧
    (∃ D : IndSchemePresentation (k := CommRingCat.of K) (grassmannian G.toGrp), D.FiniteType) ∧
    (∀ D : IndSchemePresentation (k := CommRingCat.of K) (grassmannian G.toGrp),
      D.dim = (↑(↑(lieDefectDimension a) : ℕ∞) : WithBot ℕ∞)) ∧
    (∀ (H : CommGroupScheme (Spec (CommRingCat.of (PowerSeries K))))
      [IsAffine H.toGrp.X.left] [Smooth H.toGrp.X.hom]
      (d : affinePointFunctor H.toGrp ≅
        FixedWeil.pointFunctor (normalizedAction a) (characterAction P)),
      haveI : IsAffineHom H.toGrp.X.hom := isAffineHom_of_isAffine _
      (∃ U : IndSchemePresentation (k := CommRingCat.of K) (grassmannian H.toGrp), U.FiniteType) ∧
      lieColength (AffinePointComparison.map
        (normalizedComparison (LaurentSeries K) (cameralAction a) (characterAction P) j d)) =
        ↑(lieDefectDimension a) ∧
      ∀ x, IsCameralLift a x → ∀ h : HasFreeOrbit (LaurentSeries K) (toralAction K P) x,
        splitRank (specialFibre H.toGrp) + ↑(cameralConductor P x h) = ↑(Module.finrank ℤ X)) ∧
    (∃ x, IsCameralLift a x) ∧
    ∀ x, IsCameralLift a x → ∃ h : HasFreeOrbit (LaurentSeries K) (toralAction K P) x,
      let π := cameralMonodromy P x h
      (∃! f : TameInertia K →* P.weylGroup, f.comp (tameProjection K) = π) ∧
      2 * lieDefectDimension a + cameralConductor P x h = discriminantOrder a ∧
      ∀ ζ : K, IsPrimitiveRoot ζ (Nat.card P.weylGroup) →
        (∃ σ : Inertia K, ActsBy K σ (Nat.card P.weylGroup) ζ) ∧
        ∀ σ : Inertia K, ActsBy K σ (Nat.card P.weylGroup) ζ →
          Subgroup.zpowers (π σ) = π.range ∧
          cameralConductor P x h = generatorConductor (lieAction K P) (π σ) := by
  intro K _ _ I _ X Y _ _ _ _ _ _ P _ b hb a ha J _ _ e
  let G := arcGroup a J
  let j := arcRootComparison a e
  have hA : IsAffine G.toGrp.X.left := by
    let _ := a.toRingHom.toAlgebra
    change IsAffine (Limits.pullback J.toGrp.X.hom
      (Spec.algebraMap (toralInvariants K P) (PowerSeries K)))
    infer_instance
  have hS : Smooth G.toGrp.X.hom := by
    let _ := a.toRingHom.toAlgebra
    change Smooth (Limits.pullback.snd J.toGrp.X.hom
      (Spec.algebraMap (toralInvariants K P) (PowerSeries K)))
    infer_instance
  have hj := isIso_arcRootComparison (J := J) a e hb ha
  have hp := h K I X Y P b hb a ha G j hj (tangentComparison_arcRoot a e)
  exact ⟨hp.choose, hA, hS, hj, hp.choose_spec⟩

end Langlands.Ngo.Local
