import Langlands.Endoscopy.Tempered.OrdinaryKostantPointStatement
import Langlands.Endoscopy.Tempered.KostantSlicesStatement
import Langlands.Endoscopy.Tempered.WeilTransferStatement

/-! # Whittaker normalization on an ordinary row through the Kostant point -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Weighted StableOrbit
open LieKernel LieTrace LocalDuality TwistedConjugacy
open scoped _root_.CategoryTheory.MonObj RationalLie GeometricLie

universe u i j

private local instance affineBaseChange {F K : Type u} [Field F] [Field K] [Algebra F K]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj M).X.hom := by
  change IsAffineHom (Limits.pullback.snd M.X.hom (algebraBaseMap F K))
  infer_instance

set_option maxHeartbeats 1200000 in
/-- Remove the absolute splitting class from the factor along an ordinary row.
The change of splitting contributes its quadratic sign in either convention. -/
def OrdinaryKostantFactorStatement : Prop :=
  ∀ {F K : Type u} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]
    {M H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType M.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : OrdinaryContext K M M H) {D : OrdinaryData M H} (r : OrdinaryRow K D),
    let p := C.pinS.toSplitPinning
    let B := GeometricLie.Points K M
    let J := GeometricLie.extend K M
    ∀ (z : RegularCartan p) (W : KostantChart (K ≃ₐ[F] K) B (Additive (lieKernel M K)) z)
      (y : RationalLie.Space M) (b : Fin r.X.n → Transporter B (J y)) (i₀ : Fin r.X.n),
      IsKostantValue p z.vector (W.lie (J y).val) →
      (∀ i, (b i).val • (J y).val = (J (r.X.point i)).val) →
      (∀ σ : K ≃ₐ[F] K, σ • (b i₀).val = (b i₀).val) →
    ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))), IsTorus T.toGrp →
    ∀ (S : LieSplitting B (J y) (affinePoints T.toGrp (CommAlgCat.of F K))),
      S.g • (J y).val = W.lie.symm z.vector →
    ∀ c, IsPrincipalExpansion p c → ∀ m : KostantRootMaps p c,
      (∀ (σ : K ≃ₐ[F] K) w, IsCartanTranslate z w (W.lie (σ • W.lie.symm z.vector)) →
        ∀ L, IsReducedSimpleWord p w L →
          W.group (S.g * ((S.r σ).val * S.n σ) * S.g⁻¹) = m.correction z w L) →
    ∀ (χ : LocallyConstantH1 (K ≃ₐ[F] K) (affinePoints T.toGrp (CommAlgCat.of F K)) →* ℂˣ)
      {I : Type i} [Fintype I] {E : I → Type j} [∀ h, NormedField (E h)]
      (P : ∀ h, RootFactor (E h)) (v : ∀ h, E h) (a : ∀ h, (E h)ˣ) (d : ∀ h, E h),
      (∀ h, d h = (a h).val) →
    ∀ {Q U : Type} (Δ : Outer.WhittakerFactors Q U) (t : Fin r.X.n → Q) (δ : Fin r.X.n → U)
      (Δw Δs Δopp : ℂ) (extra : ℤˣ),
      Δopp ≠ 0 → Δw = (Δ.epsilon : ℂ) * Δs → Δs = ((extra : ℤ) : ℂ) * Δopp →
      (∀ i, D.Δ r.y (r.X.point i) = Δ.weight (t i) (δ i)) →
      (∀ i, (Δ.roots (t i) (δ i) : ℂ) = rootLinearProduct P v a d) →
      (∀ i (q : Transporter B (J y)), q.val • (J y).val = (J (r.X.point i)).val →
        (((Δ.splitting (t i) (δ i) * Δ.pairing (t i) (δ i))⁻¹ : ℂˣ) : ℂ) =
          ((extra : ℤ) : ℂ) * (χ (lcClass (S.atTransporter q) (S.atTransporter_lc q)) : ℂ)) →
      let κ := fun i => (χ ((S.orbit χ 1).classOf (b i)) : ℂ)
      let Λ := fun i => if Δ.prime then κ i else (κ i)⁻¹
      lcClass S.inverse S.inverse_lc = 1 ∧ Λ i₀ = 1 ∧
      (∀ i, D.Δ r.y (r.X.point i) = normalizedNilpotentFactor Δw Δopp (Λ i)) ∧
      D.Δ r.y (r.X.point i₀) = normalizedNilpotentFactor Δw Δopp 1

end Langlands.Endoscopy.Tempered
