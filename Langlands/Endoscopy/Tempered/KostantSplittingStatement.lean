import Langlands.Endoscopy.Weighted.KostantNormalization
import Langlands.Endoscopy.Weighted.LieSplitting
import Langlands.Endoscopy.Weighted.RootFactorVariation

/-! # Lie splitting factors on rational conjugates of a Kostant value -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo
open Weighted LocalDuality StableOrbit TwistedConjugacy
open scoped _root_.CategoryTheory.MonObj

universe u v w i j

set_option maxHeartbeats 1600000 in
/-- With the pinned inversion-set correction and root-value a-data, the
inverse splitting class is neutral and the ordinary Lie factor is one
on the full rational conjugacy class of the Kostant value. -/
def KostantSplittingStatement : Prop :=
  ∀ (F K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]
    (T : CommGroupScheme (Spec (CommRingCat.of F))), IsTorus T.toGrp →
  ∀ (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffineHom G.X.hom]
    (p : SplitPinning G), GoodCharacteristic K p.base →
  ∀ (B : Type v) [Group B] [MulDistribMulAction (K ≃ₐ[F] K) B]
    (X : Type w) [MulAction (K ≃ₐ[F] K) X] [MulAction B X]
    [SMulDistribClass (K ≃ₐ[F] K) B X] (Y : MulAction.fixedPoints (K ≃ₐ[F] K) X)
    (S : LieSplitting B Y (affinePoints T.toGrp (CommAlgCat.of F K)))
    (z : RegularCartan p) (D : KostantChart (K ≃ₐ[F] K) B X z),
    IsKostantValue p z.vector (D.lie Y.val) → S.g • Y.val = D.lie.symm z.vector →
    ∀ c, IsPrincipalExpansion p c → ∀ r : KostantRootMaps p c,
    (∀ (σ : K ≃ₐ[F] K) w, IsCartanTranslate z w (D.lie (σ • D.lie.symm z.vector)) →
      ∀ L, IsReducedSimpleWord p w L →
        D.group (S.g * ((S.r σ).val * S.n σ) * S.g⁻¹) = r.correction z w L) →
    lcClass S.inverse S.inverse_lc = 1 ∧
    ∀ (χ : LocallyConstantH1 (K ≃ₐ[F] K) (affinePoints T.toGrp (CommAlgCat.of F K)) →* ℂˣ)
      (b : B), (∀ σ : K ≃ₐ[F] K, σ • b = b) →
      (∀ L : ℂˣ, (S.orbit χ L).factor (b • Y.val) = (L : ℂ)) ∧
      ∀ {I : Type i} [Fintype I] {E : I → Type j} [∀ h, NormedField (E h)]
        (R : ∀ h, RootFactor (E h)) (s : ∀ h, E h) (a : ∀ h, (E h)ˣ) (d : ∀ h, E h),
        (∀ h, d h = (a h).val) → ∀ L : ℂˣ, (L : ℂ) = rootLinearProduct R s a d →
          (S.orbit χ L).factor (b • Y.val) = 1

end Langlands.Endoscopy.Tempered
