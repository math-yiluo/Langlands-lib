import Langlands.Endoscopy.Cover.AuxiliaryTorus
import Langlands.Endoscopy.Cover.RootFactor
import Langlands.Endoscopy.Cover.ZPairCorrection

/-! # Prime comparison on the torus of a z-pair -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open CategoryTheory AlgebraicGeometry

namespace Langlands.Endoscopy.Cover

open Langlands.GroupTheory Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open Data Parameter Generic TransferFactor TwistedTransferFactor LocalDuality
open TwistedTransferFactor.CentreLattice TwistedTransferFactor.ZPair

universe u

/-- The comparison at a torus projection `P`, with `u` the correction on its source
and `tx` the label of the endoscopic cover on its target. -/
def TorusComparisonAt {Γ M N W : Type u} [Group Γ] [TopologicalSpace Γ]
    [AddCommGroup M] [AddCommGroup N] [Group W] [TopologicalSpace W]
    {ρ : Representation ℤ Γ M} {τ : Representation ℤ Γ N} (f : Representation.IntertwiningMap τ ρ)
    (q : W →ₜ* Γ) {S S₁ B : Type u} [CommGroup S] [CommGroup S₁] [Group B]
    [TopologicalSpace S] [TopologicalSpace S₁] (P : GroupExtension B S₁ S) (lam : B →* ℂˣ)
    (tx : TwoCocycle ρ) (u : W → AnalyticDual τ)
    (J : ordinaryCocycles τ q →* (S₁ →ₜ* ℂˣ)) : Prop :=
  ∀ (L : ordinaryCocycles ρ q →* (S →ₜ* ℂˣ))
    (hP : Continuous P.rightHom),
    let d : S₁ →ₜ* S := ⟨P.rightHom, hP⟩
    ∀ (hL : IsOrdinaryTorusLLC ρ q L) (hJ : IsOrdinaryTorusLLC τ q J)
      (hn : IsNaturalTorusLLC f q L J d) (hd : BoundedCochainLifting ρ q)
      (hd₁ : BoundedCochainLifting τ q), TorusCoverAt ρ q L hL hd →
    ∀ (n : ℕ) [NeZero n] (x y : PontryaginDual (TwoCocycle ρ) →ₜ* rootsOfUnity n ℂ)
      (tr : TwoCocycle ρ), Represents ρ x tr → Represents ρ y tx →
      let U := universalTorusExtension ρ q L hL hd
      let U₁ := universalTorusExtension τ q J hJ hd₁
      let R := torusExtension ρ q L hL hd x
      let X := torusExtension ρ q L hL hd y
      let X₁ := pullbackExtension X P.rightHom
      let i := toFinitePushout U (universalTorusCentral ρ q L hL hd) x
      let g := toFinitePushout U (universalTorusCentral ρ q L hL hd) y
      let h := pullbackLift R.rightHom X.rightHom i g rfl
      let π := universalTorusMap f q L J d hL hJ hn
      let g₁ := pullbackLift X.rightHom P.rightHom (g.comp π.toMonoidHom) U₁.rightHom rfl
      ∃ u₁ : ParameterCochain (adjointCocycle f tx) q, (∀ w, u₁.val w = u w) ∧
        (∃! μ, HasFiniteParameter X₁ g₁ u₁ μ) ∧
        ∀ (r : ParameterCochain tr q) (k : ParameterCochain (tr / tx) q),
        (∃! χ, HasFiniteParameter R i r χ) ∧ (∃! I, HasRelativeParameter R X h k I) ∧
        ∃ z : ordinaryCocycles τ q,
          (∀ w, z.val w = analyticPull f (k.val w) * u w / analyticPull f (r.val w)) ∧
          (∀ b, J z (P.inl b) = (lam b)⁻¹) ∧
          ∀ χ I μ, HasFiniteParameter R i r χ → HasRelativeParameter R X h k I →
            HasFiniteParameter X₁ g₁ u₁ μ →
            IsToralComparison R X P (rootsOfUnity n ℂ).subtype lam I.toMonoidHom
              χ.val.toMonoidHom (J z).toMonoidHom μ.val.toMonoidHom

open scoped CategoryTheory.MonObj

/-- The correction cochain of the section gives the prime comparison on every
compatible torus diagram, including the sign of the actual z-pair character. -/
def ZPairTorusStatement : Prop :=
  ZProjectionStatement.{u,u} → ZParameterStatement.{u,u} → ZPairCorrectionStatement.{u,u} →
  AuxiliaryTorusStatement.{u,u,u,u} → TorusFunctorStatement.{u,u,u,u} →
  RelativeCharacterStatement.{u,u,u} → WeilEvaluationStatement.{u,u,u} →
  RootFactorStatement.{u,0,u,u,u,u} → DescentStatement.{u,0,u,0,u} → DescentStatement.{u,0,u,u,u} →
  ∀ (F K W : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    [Group W] [TopologicalSpace W] [IsTopologicalGroup W] (q : W →ₜ* (K ≃ₐ[F] K))
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} (D : EndoscopicDatum L a)
    (H : GroupScheme (Spec (CommRingCat.of F))) (Z : ZExtension H)
    (J : MatrixLGroup W) (d : DualRealization D K Z J),
    IsClosed (J.dual : Set (ComplexGL J.n)) → RespectsGalois d q.toMonoidHom →
    ∀ (ξ : ZPair.Hom d) (e : W → D.group) (t : TwoCocycle (oldCentreAction K Z)),
    Continuous e → (∀ w, source D (e w) = w) →
    (∀ w (h k : (source D).ker), e w * h.val = k.val * e w →
      d.s w * d.i h = d.i k * d.s w) →
    (∀ w v, e w * e v = (d.old (TwoCocycle.eval _ t (q w, q v))).val * e (w * v)) →
    ∃ u₁ : ParameterCochain (adjointCocycle (zCentreMap K Z) t) q,
      (∀ w, ξ.ξ (e w) = d.new ((AnalyticDual.character (newAction K Z) (u₁.val w))⁻¹) * d.s w) ∧
      ∀ {M N : Type u} [AddCommGroup M] [AddCommGroup N]
        (ρ : Representation ℤ (K ≃ₐ[F] K) M) (τ : Representation ℤ (K ≃ₐ[F] K) N)
        (f : Representation.IntertwiningMap τ ρ)
        (g : Representation.IntertwiningMap ρ (oldCentreAction K Z))
        (l : Representation.IntertwiningMap τ (newAction K Z))
        (i : Representation.IntertwiningMap (centralAction K Z) τ),
        (∀ a, zCentreMap K Z (l a) = g (f a)) →
        (∀ a, l (i a) = inclusion K Z a) → (∀ a, f (i a) = 0) →
        ∀ {S S₁ : Type u} [CommGroup S] [CommGroup S₁] [TopologicalSpace S] [TopologicalSpace S₁]
          (P : GroupExtension (rationalPoints Z.Z.toGrp) S₁ S)
          (A : ordinaryCocycles τ q →* (S₁ →ₜ* ℂˣ)) (Q : TorusPairingFamily F K W),
          (∀ (c : ordinaryCocycles τ q) b, A c (P.inl b) =
            CentralPairing.torus Q Z.isZExtension.induced.isTorus
              (fun w => AnalyticDual.character (centralAction K Z) (analyticPull i (c.val w))) b) →
          TorusComparisonAt f q P (ξ.lambdaH Q .prime) (adjointCocycle g t)
            (fun w => analyticPull l (u₁.val w)) A

end Langlands.Endoscopy.Cover
