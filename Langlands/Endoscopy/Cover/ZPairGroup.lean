import Langlands.Endoscopy.Cover.GroupFibre
import Langlands.Endoscopy.Cover.LocalCharacter
import Langlands.Endoscopy.Cover.ZPairCharacter
import Langlands.Endoscopy.Cover.GaugeInflation
import Langlands.GroupScheme.GaloisPointRational

/-! # The comparing character and descent for an auxiliary group -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Endoscopy.Cover

open Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup Langlands.GroupTheory
open Data Parameter Generic TransferFactor TwistedTransferFactor LocalDuality TorusLLC
open TwistedTransferFactor.CentreLattice TwistedTransferFactor.ZPair

/-- The projection of the auxiliary group to the rational points used in the
local cover. Its domain is in the coordinates used by the central pairing. -/
def zProjection {F : Type} [Field F] {H : GroupScheme (Spec (CommRingCat.of F))}
    (Z : ZExtension H) : rationalPoints Z.H →* ReductivePoints F H :=
  (GaloisPointComparison.rationalCoeffEquiv F H).toMonoidHom.comp (rationalPoints.map Z.p)

/-- The root expression on every compared fibre, and its image under a
single descent map to functions on the auxiliary group. -/
def ComparesOnGroup {F : Type} [Field F] [TopologicalSpace F] [CharZero F]
    {W : Type} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    {q : W →ₜ* Gal(AlgebraicClosure F/F)} {recip : Reciprocity q}
    (N : NormalizedFamily q recip)
    (hd : ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))), IsTorus T.toGrp →
      BoundedCochainLifting (torusAction F (AlgebraicClosure F) T) q)
    {H : GroupScheme (Spec (CommRingCat.of F))} (Z : ZExtension H)
    {t : TwoCocycle (oldCentreAction (AlgebraicClosure F) Z)} (ht : t ^ 2 = 1)
    (u : ParameterCochain t q) {Y : Type} [Group Y] [TopologicalSpace Y]
    (C : GroupExtension (rootsOfUnity 2 ℂ) Y (ReductivePoints F H))
    (A : LocalTorusMaps N hd H Z.isZExtension.target_reductive (signEvaluation t ht) (Y := Y))
    (ψ : GenuineCharacter C.inl)
    (P : GroupExtension (rationalPoints Z.Z.toGrp) (rationalPoints Z.H) (ReductivePoints F H))
    (lam : rationalPoints Z.Z.toGrp →* ℂˣ) (ν : rationalPoints Z.H →* ℂˣ)
    (T : antiGenuineSpace C (rootsOfUnity 2 ℂ).subtype ≃ₗ[ℂ] antiGenuineSpace P lam) : Prop :=
  ∀ b : Choice F H,
    let M := localInput N b.torus b.isMaximal.1 (hd b.torus b.isMaximal.1)
    let ρ := torusAction F (AlgebraicClosure F) b.torus
    let p := latticeProjection F (AlgebraicClosure F) H Z.isZExtension.target_reductive b
    let y := (signEvaluation t ht).comp (torusKernelHom p)
    let X := finiteExtension M.row M.central y
    let d := maximalInclusion F H b
    ∃ ha : CartesianCover C X d (A b).toMonoidHom,
    ∀ {V B : Type} [Group V] [Group B] [TopologicalSpace B]
      {tr tG tH : TwoCocycle ρ} (hr : tr ^ 2 = 1) (r : ParameterCochain tr q)
      (j : AnalyticDual ρ →* B) (g : weilPullback tG q →ₜ* B) (h : weilPullback tH q →ₜ* B)
      (E : GroupExtension (rootsOfUnity 2 ℂ) V (TorusPoints F b.torus))
      (θ : V →* ℂˣ) (s : TorusPoints F b.torus) (pin : V → ℂ) (Δ : ℂ),
      ComparesAtPosition r (pullParameter p u) j g h E θ s pin Δ M.llc M.ordinary M.lifting →
      let x := signEvaluation tr hr
      let R := finiteExtension M.row M.central x
      let i := toFinitePushout M.row M.central x
      let m := toFinitePushout M.row M.central y
      let v₀ := pullbackLift R.rightHom X.rightHom i m rfl
      let pos := fun I => ∀ a c (k : ParameterCochain (tr / adjointCocycle p t) q),
        HasSectionRatio j g h a c k → HasRelativeParameter R X v₀ k I
      (∃! χ, HasFiniteParameter R i r χ) ∧ (∃! I, pos I) ∧
      ∀ χ, HasFiniteParameter R i r χ →
        (∃! e, IdentifiesCharacters R E χ.val.toMonoidHom θ e) ∧
        ∀ e, IdentifiesCharacters R E χ.val.toMonoidHom θ e →
        ∀ I, pos I → ∀ ε : ℂ,
          let dx := groupPrimeAt R X C d (A b).toMonoidHom ha s (pin ∘ e) I.toMonoidHom ε
          ∃ hdx : dx ∈ antiGenuineSpace C (rootsOfUnity 2 ℂ).subtype,
            (∀ v : Pullback R.rightHom X.rightHom, X.rightHom v.val.2 = s →
              dx (A b v.val.2) = ε * (pin (e v.val.1))⁻¹ * (I v : ℂ)) ∧
            (∀ c, C.rightHom c = d s → ε * Δ = dx c * (ψ.val c : ℂ)) ∧
            ∀ a, (T ⟨dx,hdx⟩).val a = if P.rightHom a = d s then ε * Δ * (ν a : ℂ) else 0

/-- Starting from the group parameter, use the z-pair and the classical
splitting to construct a comparing character and descend all compared fibres. -/
def ZPairGroupStatement : Prop :=
  ZPairCharacterStatement.{0} → GroupFibreStatement.{0,0,0,0,0} →
  ∀ (F W : Type) [Field F] [TopologicalSpace F] [CharZero F]
    [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    (q : W →ₜ* Gal(AlgebraicClosure F/F)) {recip : Reciprocity q} (N : NormalizedFamily q recip)
    (hd : ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))), IsTorus T.toGrp →
      BoundedCochainLifting (torusAction F (AlgebraicClosure F) T) q)
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} (D : EndoscopicDatum L a)
    (H : GroupScheme (Spec (CommRingCat.of F))) (Z : ZExtension H)
    (J : MatrixLGroup W) (d : DualRealization D (AlgebraicClosure F) Z J),
    IsClosed (J.dual : Set (ComplexGL J.n)) → RespectsGalois d q.toMonoidHom →
    ∀ (ξ : ZPair.Hom d) (s : W →ₜ* D.group), (∀ w, source D (s w) = w) →
    (∀ w (h k : (source D).ker), s w * h.val = k.val * s w →
      d.s w * d.i h = d.i k * d.s w) →
    ∀ (art : Subgroup W → W → (AlgebraicClosure F)ˣ) (Q : TorusPairingFamily F (AlgebraicClosure F) W),
      TransferFactor.Toral.IsTorusCorrespondence F (AlgebraicClosure F) q.toMonoidHom art Q →
      let coord := AnalyticDual.character (newAction (AlgebraicClosure F) Z)
      let lam := ξ.lambdaH Q .prime
      ∃ P : GroupExtension (rationalPoints Z.Z.toGrp) (rationalPoints Z.H) (ReductivePoints F H),
        P.inl = rationalPoints.map Z.i ∧ P.rightHom = zProjection Z ∧
        ∃ z : ordinaryCocycles (newAction (AlgebraicClosure F) Z) q,
          (∀ w, ξ.ξ (s w) = d.new ((coord (z.val w))⁻¹) * d.s w) ∧
          ∃ ν : rationalPoints Z.H →* ℂˣ,
            CentralPairing.ViaTorus q.toMonoidHom Q Z.isZExtension.source_reductive
              (fun w => coord (z.val w)) ν ∧
            ν.comp P.inl = lam⁻¹ ∧
            ∀ (t : TwoCocycle (oldCentreAction (AlgebraicClosure F) Z)) (ht : t ^ 2 = 1)
              (u : ParameterCochain t q) {Y : Type} [Group Y] [TopologicalSpace Y]
              (C : GroupExtension (rootsOfUnity 2 ℂ) Y (ReductivePoints F H))
              (A : LocalTorusMaps N hd H Z.isZExtension.target_reductive (signEvaluation t ht) (Y := Y))
              (ψ : GenuineCharacter C.inl),
              HasGroupParameter N hd H Z.isZExtension.target_reductive (signEvaluation t ht) C A u ψ →
              let ψ₁ := comparisonTwist C P ψ.val.toMonoidHom ν
              let sign := (rootsOfUnity 2 ℂ).subtype
              IsComparingCharacter C P sign lam ψ₁ ∧
              ∃ T : antiGenuineSpace C sign ≃ₗ[ℂ] antiGenuineSpace P lam,
                (∀ f (v : Pullback C.rightHom P.rightHom),
                  (T f).val v.val.2 = f.val v.val.1 * (ψ₁ v : ℂ)) ∧
                ComparesOnGroup N hd Z ht u C A ψ P lam ν T

end Langlands.Endoscopy.Cover
