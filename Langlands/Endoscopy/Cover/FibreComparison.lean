import Langlands.Endoscopy.Cover.ChoicePinning
import Langlands.Endoscopy.Cover.RootFactor
import Langlands.Endoscopy.TransferFactor.InvariantUniqueness

/-! # Prime comparison on the fibre of an aligned admissible embedding -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.TransferFactor Langlands.GroupTheory
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

universe u

/-- Apply toral character comparison to a root extension or an isomorphic model.
`η₃` is the ordinary character of the third factor and `ν` the auxiliary twist. -/
def PrimeFibreLaw {S V : Type u} [Group S] [Group V]
    (E : GroupExtension (rootsOfUnity 2 ℂ) V S) (t : S) (P : V → ℂ)
    (θ : V →* ℂˣ) (η₃ : S →* ℂˣ) (Δ : ℂ) : Prop :=
  let sign := (rootsOfUnity 2 ℂ).subtype
  ∀ {A B Z Y : Type u} [Group A] [Group B] [Group Z] [Group Y]
    (R : GroupExtension (rootsOfUnity 2 ℂ) A S) (e : A ≃* V)
    (C : GroupExtension (rootsOfUnity 2 ℂ) B S) (X : GroupExtension Z Y S)
    (I : Pullback R.rightHom C.rightHom →* ℂˣ) (ν : Y →* ℂˣ) (lam : Z →* ℂˣ)
    (μ₁ : Pullback C.rightHom X.rightHom →* ℂˣ),
    (∀ z, e (R.inl z) = E.inl z) → (∀ r, E.rightHom (e r) = R.rightHom r) →
    IsToralComparison R C X sign lam I (θ.comp e.toMonoidHom) ((η₃.comp X.rightHom) * ν) μ₁ →
    let dx := primeOnTorus R C (P ∘ e) I 1
    IsComparingCharacter C X sign lam μ₁ ∧ IsPrimeOnTorus R C (P ∘ e) I sign 1 ∧
    (∀ z, ν (X.inl z) = (lam z)⁻¹) ∧
    (∀ y, X.rightHom y = t → ∀ z,
      Δ * (ν (X.inl z * y) : ℂ) = (((lam z)⁻¹ : ℂˣ) : ℂ) * (Δ * (ν y : ℂ))) ∧
    ∀ p : Pullback C.rightHom X.rightHom, X.rightHom p.val.2 = t →
      Δ * (ν p.val.2 : ℂ) = dx p.val.1 * (μ₁ p : ℂ)

/-- At an admissible isomorphism mapping the torus point to the actual element,
the stable conjugacy term is trivial and the third cocycle supplies the ordinary
character in the prime comparison. -/
def FibreComparisonStatement : Prop :=
  TorusDualityStatement.{u} → DeltaIIIOneValueEqStatement.{u} →
  TransferFactor.Weil.ChoiceCentralizerLeTorusStatement.{u} →
  ChoicePinningStatement.{u} →
  ComparisonRootsStatement.{u} → DifferenceCoverStatement.{u} → VerticalCharacterStatement.{u,u} →
  RootPinningStatement.{u} → ConjugatingIsoMaximalTorusStatement.{u} →
  TransferFactor.Weil.DeltaIADataChangeStatement.{u} →
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [IsSepClosure F K]
    (W : Type u) [Group W] [TopologicalSpace W] (L : TwistedMatrixLGroup W)
    (aL : W → ComplexGL L.n) (D D' : EndoscopicDatum L aL) (q : W →* (K ≃ₐ[F] K))
    (G H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (a₀ : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a₀.cover.X.hom]
    [LocallyOfFiniteType a₀.cover.X.hom] (d : GaloisPinningData F K a₀.cover)
    (dG : GaloisPinningData F K G) (dH : GaloisPinningData F K H)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
    (pair : TorusPairingFamily F K W) (art : Subgroup W → W → Kˣ)
    (jH : PinnedDualTorus dH →* ComplexGL L.n) (s₀ sH : W → ComplexGL L.n),
    IsInverseDatum D D' →
    TransferFactor.Weil.IsQuasiSplitTransferData D' q a₀ d dG dH ℓ pair art jH s₀ sH →
    ∀ (γH : affinePoints H (CommAlgCat.of F F)) (γG : affinePoints G (CommAlgCat.of F F))
      (c : QuasiSplitChoice F K L G H),
      IsStronglyRegularPoint F K γG →
      IsQuasiSplitChoice D' q a₀ d dG dH ℓ pair art jH s₀ sH γH γG c →
      IsIso c.embedding →
      affinePointsTarget c.torus.toGrp c.inclusion (CommAlgCat.of F F) c.image = γG →
      let ρ := characterLattice.galoisRepresentation F K c.torus
      let τ := cocharacterLattice.galoisRepresentation F K c.torus
      let S := rootFinset K c.inclusion \ rootFinsetFrom K c.inclusion c.inclusionH c.embedding
      let A := choiceWithTorus a₀ c.inclusion c.isMaximal
      (∀ α ∈ S, rootValue (pointValues F K c.torus c.image) α ≠ 1) →
      c.dualTorus c.sT = D.s⁻¹ ∧ choiceDeltaIIIOne a₀ γG c = 1 ∧
      ∃ a, IsDeltaIIITwoCocycle D' c.rootDatum c.base c.rootDatumH c.baseH ρ τ q
        c.weilChi c.dualTorus c.rootHom c.rootHomH s₀ sH a ∧
        let η₃ := (pair c.torus a).comp Abelianization.of
        choiceDeltaIIITwo D' q pair s₀ sH c = (η₃ c.image : ℂ) ∧
        ∃ (hT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus).toGrp)
          (hS : IsGaloisRootSet ρ S),
          let B := CoverDatum.ofRootSet hT hS
          ∃ E : GroupExtension (rootsOfUnity 2 ℂ) B.DoubleCover (Lie.AffinePoints c.torus.toGrp F),
            E.inl = B.inl ∧ E.rightHom = B.projection ∧
            ∃ θ P, B.HasAlgebraicChiCharacter (c.chi ∘ Subtype.val) θ ∧
              B.HasRootPinning c.image c.aData (deltaI F K A d c.aData c.sT) P ∧
              PrimeFibreLaw E c.image P θ η₃ (pinnedWithoutIV D' q a₀ d pair s₀ sH γG c)

end Langlands.Endoscopy.Cover
