import Langlands.Endoscopy.Cover.CharacterSquare
import Langlands.Endoscopy.Cover.MatrixPosition
import Langlands.Endoscopy.Cover.ParameterFibre

/-! # The two prime comparisons for an aligned classical choice -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.TransferFactor Langlands.GroupTheory
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

universe u

/-- The characters are specified separately by their parameters, including the
relative character common to all conjugate positions. The comparison uses the
unique identification of the algebraic root extension preserving characters. -/
def ComparesAtPosition {Γ M W S V B : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M]
    [Group W] [TopologicalSpace W] [CommGroup S] [TopologicalSpace S] [Group V]
    [Group B] [TopologicalSpace B] {ρ : Representation ℤ Γ M} {q : W →ₜ* Γ}
    {tr tx tG tH : TwoCocycle ρ} (r : ParameterCochain tr q) (u₀ : ParameterCochain tx q)
    (j : AnalyticDual ρ →* B) (g : weilPullback tG q →ₜ* B) (h : weilPullback tH q →ₜ* B)
    (E : GroupExtension (rootsOfUnity 2 ℂ) V S) (θ : V →* ℂˣ) (t : S) (pin : V → ℂ) (Δ : ℂ)
    (L : ordinaryCocycles ρ q →* (S →ₜ* ℂˣ)) (hL : IsOrdinaryTorusLLC ρ q L)
    (hd : BoundedCochainLifting ρ q) : Prop :=
  ∀ {N S₁ Z : Type u} [AddCommGroup N] [CommGroup S₁] [TopologicalSpace S₁] [Group Z]
    {τ : Representation ℤ Γ N} (f : Representation.IntertwiningMap τ ρ)
    (P : GroupExtension Z S₁ S) (lam : Z →* ℂˣ) (u' : W → AnalyticDual τ)
    (J : ordinaryCocycles τ q →* (S₁ →ₜ* ℂˣ)), TorusComparisonAt f q P lam tx u' J →
    ∀ (hP : Continuous P.rightHom),
      let d : S₁ →ₜ* S := ⟨P.rightHom, hP⟩
      ∀ (hJ : IsOrdinaryTorusLLC τ q J) (hn : IsNaturalTorusLLC f q L J d)
        (hd₁ : BoundedCochainLifting τ q)
        (x y : PontryaginDual (TwoCocycle ρ) →ₜ* rootsOfUnity 2 ℂ),
        Represents ρ x tr → Represents ρ y tx →
        let U := universalTorusExtension ρ q L hL hd
        let U₁ := universalTorusExtension τ q J hJ hd₁
        let R := torusExtension ρ q L hL hd x
        let X := torusExtension ρ q L hL hd y
        let X₁ := pullbackExtension X P.rightHom
        let i := toFinitePushout U (universalTorusCentral ρ q L hL hd) x
        let l := toFinitePushout U (universalTorusCentral ρ q L hL hd) y
        let v := pullbackLift R.rightHom X.rightHom i l rfl
        let π := universalTorusMap f q L J d hL hJ hn
        let l₁ := pullbackLift X.rightHom P.rightHom (l.comp π.toMonoidHom) U₁.rightHom rfl
        let pos := fun I => ∀ a b (k : ParameterCochain (tr / tx) q),
          HasSectionRatio j g h a b k → HasRelativeParameter R X v k I
        ∃ (u₁ : ParameterCochain (adjointCocycle f tx) q) (z : ordinaryCocycles τ q),
          (∀ w, u₁.val w = u' w) ∧ (∀ w, z.val w = u' w / analyticPull f (u₀.val w)) ∧
          (∃! χ, HasFiniteParameter R i r χ) ∧ (∃! I, pos I) ∧
          (∃! mu, HasFiniteParameter X l u₀ mu) ∧ (∃! mu₁, HasFiniteParameter X₁ l₁ u₁ mu₁) ∧
          ∀ χ, HasFiniteParameter R i r χ →
            (∃! e, IdentifiesCharacters R E χ.val.toMonoidHom θ e) ∧
            ∀ e, IdentifiesCharacters R E χ.val.toMonoidHom θ e →
            ∀ I mu mu₁, pos I → HasFiniteParameter X l u₀ mu → HasFiniteParameter X₁ l₁ u₁ mu₁ →
              ComparedFibre R X P t (pin ∘ e) Δ lam I.toMonoidHom mu.val.toMonoidHom
                mu₁.val.toMonoidHom (J z).toMonoidHom

/-- The aligned prime comparison, with the ordinary torus pairing evaluated on
the square of the χ-cochain ratio using the signed root model. -/
def AlignedComparisonStatement : Prop :=
  FibreComparisonStatement.{u} → MatrixPositionStatement.{u} → ParameterFibreStatement.{u} →
  CharacterSquareStatement.{u} → TorusCoverStatement.{u,u} →
  ComparisonMatricesStatement.{u,u,u,u,u,u} → RelativeSectionsStatement.{u,u,u,u} →
  RelativeCharacterStatement.{u,u,u} → WeilEvaluationStatement.{u,u,u} →
  TorusDualityStatement.{u} → DeltaIIIOneValueEqStatement.{u} →
  TransferFactor.Weil.ChoiceCentralizerLeTorusStatement.{u} →
  ChoicePinningStatement.{u} →
  ComparisonRootsStatement.{u} → DifferenceCoverStatement.{u} → VerticalCharacterStatement.{u,u} →
  RootPinningStatement.{u} → ConjugatingIsoMaximalTorusStatement.{u} →
  TransferFactor.Weil.DeltaIADataChangeStatement.{u} →
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [IsSepClosure F K]
    (W : Type u) [Group W] [TopologicalSpace W] [IsTopologicalGroup W] (L : TwistedMatrixLGroup W)
    (aL : W → ComplexGL L.n) (D D' : EndoscopicDatum L aL) (q : W →ₜ* (K ≃ₐ[F] K))
    (G H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (a₀ : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a₀.cover.X.hom]
    [LocallyOfFiniteType a₀.cover.X.hom] (d : GaloisPinningData F K a₀.cover)
    (dG : GaloisPinningData F K G) (dH : GaloisPinningData F K H)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
    (pair : TorusPairingFamily F K W) (art : Subgroup W → W → Kˣ)
    (jH : PinnedDualTorus dH →* ComplexGL L.n) (s₀ sH : W → ComplexGL L.n),
    IsInverseDatum D D' →
    TransferFactor.Weil.IsQuasiSplitTransferData D' q.toMonoidHom a₀ d dG dH ℓ pair art jH s₀ sH →
    ∀ (γH : affinePoints H (CommAlgCat.of F F)) (γG : affinePoints G (CommAlgCat.of F F))
      (c : QuasiSplitChoice F K L G H),
      IsStronglyRegularPoint F K γG →
      IsQuasiSplitChoice D' q.toMonoidHom a₀ d dG dH ℓ pair art jH s₀ sH γH γG c →
      IsIso c.embedding →
      affinePointsTarget c.torus.toGrp c.inclusion (CommAlgCat.of F F) c.image = γG →
      let ρ := characterLattice.galoisRepresentation F K c.torus
      let τ := cocharacterLattice.galoisRepresentation F K c.torus
      let S := rootFinset K c.inclusion \ rootFinsetFrom K c.inclusion c.inclusionH c.embedding
      let A := choiceWithTorus a₀ c.inclusion c.isMaximal
      (∀ α ∈ S, rootValue (pointValues F K c.torus c.image) α ≠ 1) →
      c.dualTorus c.sT = D.s⁻¹ ∧ choiceDeltaIIIOne a₀ γG c = 1 ∧
      ∃ a, IsDeltaIIITwoCocycle D' c.rootDatum c.base c.rootDatumH c.baseH ρ τ q.toMonoidHom
        c.weilChi c.dualTorus c.rootHom c.rootHomH s₀ sH a ∧
        let η₃ := (pair c.torus a).comp Abelianization.of
        choiceDeltaIIITwo D' q.toMonoidHom pair s₀ sH c = (η₃ c.image : ℂ) ∧
        ∃ (hT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus).toGrp)
          (hS : IsGaloisRootSet ρ S),
          let B := CoverDatum.ofRootSet hT hS
          ∃ E : GroupExtension (rootsOfUnity 2 ℂ) B.DoubleCover (Lie.AffinePoints c.torus.toGrp F),
            E.inl = B.inl ∧ E.rightHom = B.projection ∧
            ∃ θ P, B.HasAlgebraicChiCharacter (c.chi ∘ Subtype.val) θ ∧
              B.HasRootPinning c.image c.aData (deltaI F K A d c.aData c.sT) P ∧
              ∃ cG cH : W → ComplexGL L.n,
                let Gcoord := ChiCoordinates L.group c.rootDatum c.base ρ τ q.toMonoidHom
                  c.weilChi c.dualTorus c.rootHom s₀ cG
                let Hcoord := ChiCoordinates D'.group c.rootDatumH c.baseH ρ τ q.toMonoidHom
                  c.weilChi c.dualTorus c.rootHomH sH cH
                (∀ w, cH w = c.dualTorus (a w) * cG w) ∧
                (∃ rG mG, Gcoord rG mG) ∧ (∃ rH mH, Hcoord rH mH) ∧
                ∀ rG mG rH mH, Gcoord rG mG → Hcoord rH mH →
                ∀ (tr tx tG tH : TwoCocycle τ), tr / tx = tG / tH →
                ∀ (r : ParameterCochain tr q) (u₀ : ParameterCochain tx q),
                  (∀ w, AnalyticDual.character τ (r.val w) = rG w / rH w) →
                  (∀ v : B.lifts, B.orbitProduct (c.chi ∘ Subtype.val) v ^ 2 =
                    pair c.torus (fun w => (rG w / rH w) ^ 2) (Abelianization.of (B.forgetLift v))) →
                ∀ (J : AnalyticDual τ →* L.group), Topology.IsEmbedding J →
                  (∀ z, (J z).val = (c.dualTorus (AnalyticDual.character τ z), 1)) →
                ∀ (g : weilPullback tG q →ₜ* L.group) (h : weilPullback tH q →ₜ* L.group),
                  let p := (MonoidHom.snd (ComplexGL L.n) W).comp L.group.subtype
                  IsTorusLMap p J g → IsTorusLMap p J h →
                  (∀ w, coveredSection g w = mG w * s₀ w) →
                  (∀ w, coveredSection h w = c.dualTorus ((AnalyticDual.character τ (u₀.val w))⁻¹) *
                    (mH w * sH w)) →
                  ∀ (M : ordinaryCocycles τ q →* (TorusPoints F c.torus →ₜ* ℂˣ))
                    (hM : IsOrdinaryTorusLLC τ q M) (hd : BoundedCochainLifting τ q),
                    (∀ z, (M z).toMonoidHom = (pair c.torus
                      (fun w => AnalyticDual.character τ (z.val w))).comp Abelianization.of) →
                    ComparesAtPosition r u₀ J g h E θ c.image P
                      (pinnedWithoutIV D' q.toMonoidHom a₀ d pair s₀ sH γG c) M hM hd

end Langlands.Endoscopy.Cover
