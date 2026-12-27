import Langlands.Endoscopy.Cover.ChoicePosition
import Langlands.Endoscopy.Cover.ZPairGroup

/-! # The group comparison for an aligned classical choice -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.TransferFactor Langlands.GroupTheory
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover
open AlgebraicFundamentalGroup TorusLLC

/-- Realization by the relative position and the pinning formula, including
evaluation using every lift in the signed root cover. -/
def RealizesGroupPrime {Γ M₀ W S G Y V B : Type} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M₀]
    [Group W] [TopologicalSpace W] [CommGroup S] [TopologicalSpace S] [Group G]
    [Group Y] [TopologicalSpace Y] [Group V] [Group B] [TopologicalSpace B]
    {ρ : Representation ℤ Γ M₀} {q : W →ₜ* Γ} {tr tx tG tH : TwoCocycle ρ}
    (M : TorusInput ρ q S) (y : PontryaginDual (TwoCocycle ρ) →ₜ* rootsOfUnity 2 ℂ)
    (C : GroupExtension (rootsOfUnity 2 ℂ) Y G) (d : S →* G) (a : FinitePushout M.row M.central y →ₜ* Y)
    (hr : tr ^ 2 = 1) (r : ParameterCochain tr q) (u : ParameterCochain tx q)
    (j : AnalyticDual ρ →* B) (g : weilPullback tG q →ₜ* B) (h : weilPullback tH q →ₜ* B)
    (E : GroupExtension (rootsOfUnity 2 ℂ) V S) (θ : V →* ℂˣ) (s : S) (pin : V → ℂ)
    (ε : ℂ) (f : Y → ℂ) : Prop :=
  let x := signEvaluation tr hr
  let X := finiteExtension M.row M.central y
  let R := finiteExtension M.row M.central x
  let i := toFinitePushout M.row M.central x
  let m := toFinitePushout M.row M.central y
  let v₀ := pullbackLift R.rightHom X.rightHom i m rfl
  ∃ ha : CartesianCover C X d a.toMonoidHom, ∃ χ e I,
    HasFiniteParameter R i r χ ∧ IdentifiesCharacters R E χ.val.toMonoidHom θ e ∧
    (∀ b c (k : ParameterCochain (tr / tx) q),
      HasSectionRatio j g h b c k → HasRelativeParameter R X v₀ k I) ∧
    (∃ φ, HasFiniteParameter X m u φ) ∧
    f = groupPrimeAt R X C d a.toMonoidHom ha s (pin ∘ e) I.toMonoidHom ε ∧
    ∀ v : Pullback R.rightHom X.rightHom, X.rightHom v.val.2 = s →
      f (a v.val.2) = ε * (pin (e v.val.1))⁻¹ * (I v : ℂ)

/-- Transport the torus of an aligned choice into the endoscopic group and
realize the prime factor there. Compare with the pinned classical value on
all lifts, including those in the auxiliary group. -/
def ChoiceGroupStatement : Prop :=
  ChoicePositionStatement.{0} →
  AbsoluteEmbeddingStatement.{0} → TitsParameterStatement.{0} → OrbitSquareStatement.{0} →
  AlignedComparisonStatement.{0} → CharacterSquareStatement.{0} →
  TransferFactor.Weil.DeltaIChoiceValueEqStatement.{0} →
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (W : Type) [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    (L : TwistedMatrixLGroup W) (aL : W → ComplexGL L.n) (D D' : EndoscopicDatum L aL)
    (q : W →ₜ* Gal(AlgebraicClosure F/F)),
    let K := AlgebraicClosure F
    ∀ (G H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (a₀ : Choice F G) [IsAffineHom a₀.cover.X.hom]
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
      (∀ α ∈ pairingRootFinset c.rootDatum,
        Continuous fun w : plusStabilizer q.toMonoidHom ρ α => c.weilChi α w) →
      ∀ (recip : Reciprocity q) (N : NormalizedFamily q recip)
        (hd : ∀ (U : CommGroupScheme (Spec (CommRingCat.of F))), IsTorus U.toGrp →
          BoundedCochainLifting (torusAction F K U) q),
        (∀ z, (N.correspondence c.torus c.isMaximal.1 z).toMonoidHom =
          (pair c.torus (fun w => AnalyticDual.character τ (z.val w))).comp Abelianization.of) →
        ∀ (b₀ : Choice F H) (Z : ZExtension H) (t : TwoCocycle (oldCentreAction K Z))
          (ht : t ^ 2 = 1) (u : ParameterCochain t q) {Y : Type} [Group Y] [TopologicalSpace Y]
          (C : GroupExtension (rootsOfUnity 2 ℂ) Y (ReductivePoints F H))
          (lifts : LocalTorusMaps N hd H Z.isZExtension.target_reductive (signEvaluation t ht) (Y := Y))
          (ψ : GenuineCharacter C.inl)
          (P : GroupExtension (rationalPoints Z.Z.toGrp) (rationalPoints Z.H) (ReductivePoints F H))
          (lam : rationalPoints Z.Z.toGrp →* ℂˣ) (ν : rationalPoints Z.H →* ℂˣ)
          (T : antiGenuineSpace C (rootsOfUnity 2 ℂ).subtype ≃ₗ[ℂ] antiGenuineSpace P lam),
          HasGroupParameter N hd H Z.isZExtension.target_reductive (signEvaluation t ht) C lifts u ψ →
          ComparesOnGroup N hd Z ht u C lifts ψ P lam ν T →
          let Δ := pinnedWithoutIV D' q.toMonoidHom a₀ d pair s₀ sH γG c
          ∃ (i : c.torus.toGrp ⟶ H) (hi : IsMaximalTorus i),
            CommGroupScheme.groupHom c.embedding ≫ i = c.inclusionH ∧
            let b := choiceWithTorus b₀ i hi
            let incl := maximalInclusion F H b
            let p := latticeProjection F K H Z.isZExtension.target_reductive b
            let y := (signEvaluation t ht).comp (torusKernelHom p)
            let M := localInput N c.torus c.isMaximal.1 (hd c.torus c.isMaximal.1)
            incl c.image = γH ∧
            ∃ (hT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus).toGrp)
              (hS : IsGaloisRootSet ρ S),
              let B := CoverDatum.ofRootSet hT hS
              ∃ E : GroupExtension (rootsOfUnity 2 ℂ) B.DoubleCover (TorusPoints F c.torus),
                E.inl = B.inl ∧ E.rightHom = B.projection ∧
                ∃ θ pin, B.HasAlgebraicChiCharacter (c.chi ∘ Subtype.val) θ ∧
                  B.HasRootPinning c.image c.aData (deltaI F K A d c.aData c.sT) pin ∧
                  ∃ (tG tH : TwoCocycle τ) (hr : (tG / tH) ^ 2 = 1)
                    (r : ParameterCochain (tG / tH) q) (j : AnalyticDual τ →* L.group)
                    (g : weilPullback tG q →ₜ* L.group)
                    (h : weilPullback (tH * adjointCocycle p t) q →ₜ* L.group),
                    HasTitsLabel c.rootDatum c.base tG ∧ HasTitsLabel c.rootDatumH c.baseH tH ∧
                    (∀ z, (j z).val = (c.dualTorus (AnalyticDual.character τ z), 1)) ∧
                    let pr := (MonoidHom.snd (ComplexGL L.n) W).comp L.group.subtype
                    IsTorusLMap pr j g ∧ IsTorusLMap pr j h ∧
                    ComparesAtPosition r (pullParameter p u) j g h E θ c.image pin Δ
                      M.llc M.ordinary M.lifting ∧
                    ∀ ε : ℂ, ∃ f : antiGenuineSpace C (rootsOfUnity 2 ℂ).subtype,
                      RealizesGroupPrime M y C incl (lifts b) hr r (pullParameter p u) j g h E θ
                        c.image pin ε f.val ∧
                      (∀ a, C.rightHom a = γH → ε * Δ = f.val a * (ψ.val a : ℂ)) ∧
                      ∀ a, (T f).val a = if P.rightHom a = γH then ε * Δ * (ν a : ℂ) else 0

end Langlands.Endoscopy.Cover
