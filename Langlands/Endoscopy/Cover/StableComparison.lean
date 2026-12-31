import Langlands.Endoscopy.Cover.ChoiceGroup
import Langlands.Endoscopy.Cover.PrimeComparison
import Langlands.Endoscopy.Cover.StablePrime

/-! # Realizing the global prime factor by the root formula -/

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

/-- For every regular admissible choice, the signed root formula with the
stable displacement realizes precisely the restriction of the global cover
function to the given fibre, extended by zero to the other fibres. -/
def StableComparisonStatement : Prop :=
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
    ∀ data : TransferFactor.Weil.IsQuasiSplitTransferData D' q.toMonoidHom a₀ d dG dH ℓ pair art jH s₀ sH,
    let F₀ := classicalPrime D' q.toMonoidHom a₀ d dG dH ℓ pair art jH s₀ sH
    ∀ (γH : affinePoints H (CommAlgCat.of F F)) (γG : affinePoints G (CommAlgCat.of F F))
      (c : QuasiSplitChoice F K L G H),
      IsStronglyRegularPoint F K γG →
      IsQuasiSplitChoice D' q.toMonoidHom a₀ d dG dH ℓ pair art jH s₀ sH γH γG c →
      IsIso c.embedding →
      let ρ := characterLattice.galoisRepresentation F K c.torus
      let τ := cocharacterLattice.galoisRepresentation F K c.torus
      let S := rootFinset K c.inclusion \ rootFinsetFrom K c.inclusion c.inclusionH c.embedding
      let A := choiceWithTorus a₀ c.inclusion c.isMaximal
      (∀ α ∈ pairingRootFinset c.rootDatum,
        Continuous fun w : plusStabilizer q.toMonoidHom ρ α => c.weilChi α w) →
      ∀ (recip : Reciprocity q) (N : NormalizedFamily q recip)
        (hd : ∀ (U : CommGroupScheme (Spec (CommRingCat.of F))), IsTorus U.toGrp →
          BoundedCochainLifting (torusAction F K U) q),
        (∀ z, (N.correspondence c.torus c.isMaximal.1 z).toMonoidHom =
          (pair c.torus (fun w => AnalyticDual.character τ (z.val w))).comp Abelianization.of) →
        ∀ (b₀ : Choice F H) (t : TwoCocycle (fundamentalGroupGalois F H K data.reductiveH))
          (ht : t ^ 2 = 1) (u : ParameterCochain t q) {Y : Type} [Group Y] [TopologicalSpace Y]
          (C : GroupExtension (rootsOfUnity 2 ℂ) Y (ReductivePoints F H))
          (lifts : LocalTorusMaps N hd H data.reductiveH (signEvaluation t ht) (Y := Y))
          (ψ : GenuineCharacter C.inl),
          HasGroupParameter N hd H data.reductiveH (signEvaluation t ht) C lifts u ψ →
          ∃ (i : c.torus.toGrp ⟶ H) (hi : IsMaximalTorus i),
            CommGroupScheme.groupHom c.embedding ≫ i = c.inclusionH ∧
            let b := choiceWithTorus b₀ i hi
            let incl := maximalInclusion F H b
            let p := latticeProjection F K H data.reductiveH b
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
                    ∀ (ε : ℂ) (f : Y → ℂ),
                      RealizesGroupPrime M y C incl (lifts b) hr r (pullParameter p u) j g h E θ
                        c.image (displacedPin A c.image c.sT⁻¹ pin γG) ε f ↔
                        f = fun w => if C.rightHom w = γH then coverPrime C ψ F₀ ε w γG else 0

end Langlands.Endoscopy.Cover
