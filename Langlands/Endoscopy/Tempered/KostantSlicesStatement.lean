import Langlands.Endoscopy.Tempered.KostantSplittingStatement
import Langlands.Endoscopy.Tempered.WhittakerRayStatement

/-! # Lie factors and regular slices for a row containing a Kostant value -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo
open Weighted LocalDuality StableOrbit TwistedConjugacy MeasureTheory HarmonicAnalysis
open scoped _root_.CategoryTheory.MonObj

universe u v w i j g l o k

set_option maxHeartbeats 2400000 in
/-- On an orbital row with explicit Lie root and pairing data, compute both
conventions of the splitting weight and the distinguished regular coefficient. -/
def KostantSlicesStatement : Prop :=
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
    ∀ (χ : LocallyConstantH1 (K ≃ₐ[F] K) (affinePoints T.toGrp (CommAlgCat.of F K)) →* ℂˣ)
      {I : Type i} [Fintype I] {E : I → Type j} [∀ h, NormedField (E h)]
      (P : ∀ h, RootFactor (E h)) (v₀ : ∀ h, E h) (a : ∀ h, (E h)ˣ) (d : ∀ h, E h),
      (∀ h, d h = (a h).val) →
    ∀ {M : Type g} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
      [MeasurableSpace M] [BorelSpace M] {ν : Measure M}
      {V : Type} [AddCommGroup V] [Module F V] [TopologicalSpace V] [ContinuousSMul F V]
      [MulAction M V] (ρ : M →* B) (incl : V → X),
      (∀ g (σ : K ≃ₐ[F] K), σ • ρ g = ρ g) → (∀ g y, incl (g • y) = ρ g • incl y) →
    ∀ {H : Type l} {O : Type o} (A : OrbitRow ν V) (D₀ : CharacterGerm.{l,0,o,k} H V O)
      (s : Fˣ) (u₀ : Fin A.count → ℂ) (R : O → Fin A.count) (r₀ : O),
      (∀ w : Fin A.count → ℂ,
        (A.withWeights (fun j => u₀ j * w j)).RegularSlices D₀ s (fun r => w (R r))) →
      (∃ g : M, incl (g • (A.term (R r₀)).x) = Y.val) →
    ∀ {Q U : Type} (Δ : Outer.WhittakerFactors Q U) (t : Fin A.count → Q)
      (δ : Fin A.count → U) (b : Fin A.count → Transporter B Y),
      (∀ j, (b j).val • Y.val = incl (A.term j).x) →
      (∀ j, (Δ.splitting (t j) (δ j) * Δ.pairing (t j) (δ j))⁻¹ =
        χ (lcClass (S.atTransporter (b j)) (S.atTransporter_lc (b j)))) →
      (∀ j, (Δ.roots (t j) (δ j) : ℂ) = rootLinearProduct P v₀ a d) →
      let w := fun j => splittingWeight Δ (t j) (δ j)
      let Λ := fun r => w (R r)
      let L := fun j => (S.orbit χ (Δ.roots (t j) (δ j))).factor (incl (A.term j).x)
      (∀ j, w j = if Δ.prime then L j else (L j)⁻¹) ∧
      (A.withWeights (fun j => u₀ j * w j)).RegularSlices D₀ s Λ ∧ Λ r₀ = 1 ∧
      (A.withWeights (fun j => u₀ j * Δ.weight (t j) (δ j))).RegularSlices D₀ s
        (fun r => (Δ.epsilon : ℂ) * Λ r) ∧
      Δ.weight (t (R r₀)) (δ (R r₀)) = (Δ.epsilon : ℂ)

end Langlands.Endoscopy.Tempered
