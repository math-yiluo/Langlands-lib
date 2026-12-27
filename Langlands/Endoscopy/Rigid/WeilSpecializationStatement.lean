import Langlands.Endoscopy.Rigid.IntrinsicIndependenceStatement
import Langlands.Endoscopy.TransferFactor.InnerForm
import Langlands.Endoscopy.TransferFactor.Whittaker
import Langlands.Endoscopy.TransferFactor.ChoiceExistenceStatement

/-! # Rigid factors and the prescribed-choice comparison -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy StableOrbit ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Generic Langlands.Endoscopy.Data
open Langlands.Endoscopy.TransferFactor
open scoped _root_.CategoryTheory.MonObj

universe u

/-- The stable-conjugacy law of (5.1) for an LS factor normalized at a strongly regular
pair, assuming existence of LS choices on prescribed admissible embeddings. -/
def RigidFactorWeilTrivialStatement : Prop :=
  Weil.QuasiSplitChoiceExistsStatement.{u} →
  ∀ (F K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K] [IsSepClosure F K] [IsGalois F K]
    (inv : cohomology (unitsModule F K) 2 → RationalModIntegers),
    (∀ y, inv y = Langlands.GaloisCohomology.Local.invariant F K y) →
    ∀ (W : UExtension F K), W.IsCanonical inv →
    ∀ iotaT : TorusFamily W, IsKalethaTorusFamily inv W iotaT →
    ∀ (hsurj : ∀ i : Level F K, Function.Surjective (levelProj (F := F) (K := K) i))
      (WF : Type u) [Group WF] [TopologicalSpace WF] (L : MatrixLGroup WF)
      (D : StandardEndoscopicDatum L) (q : WF →* (K ≃ₐ[F] K))
      (XG : ReductiveObject F) [IsAffineHom XG.G.X.hom] [LocallyOfFiniteType XG.G.X.hom]
      (hXG : XG.IsValid K) (dG : GaloisPinningData F K XG.G)
      (jG : PinnedDualTorus dG →* ComplexGL L.n)
      (xG : dG.rootIndex → Multiplicative ℂ →* ComplexGL L.n)
      (XH : ReductiveObject F) [IsAffineHom XH.G.X.hom] [LocallyOfFiniteType XH.G.X.hom]
      [IsAffineHom XH.Gbar.X.hom] (hXH : XH.IsValid K) (dH : GaloisPinningData F K XH.G)
      (jH : PinnedDualTorus dH →* ComplexGL L.n)
      (xH : dH.rootIndex → Multiplicative ℂ →* ComplexGL L.n)
      (ℓ : cocharacterLattice dH.toSplitPinning.torus →+
        cocharacterLattice dG.toSplitPinning.torus)
      (ζ : XG.Z ≅ XH.Z) (s : ReductiveDualPlus hXH)
      (a₀ : AlgebraicFundamentalGroup.Choice F XG.G) [IsAffineHom a₀.cover.X.hom]
      [LocallyOfFiniteType a₀.cover.X.hom] (dsc : GaloisPinningData F K a₀.cover)
      (pair : TorusPairingFamily F K WF) (art : Subgroup WF → WF → Kˣ)
      (s₀ sH : WF → ComplexGL L.n) (v : AbsoluteValue F ℝ),
      IsPinnedRigidDatum D q XG dG jG xG XH hXH dH jH xH ℓ ζ s s₀ sH →
      Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
      (∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (iT : T.toGrp ⟶ XG.G),
        IsMaximalTorus iT → Weil.IsRootArtinFamily q art iT) →
        ∀ (Δ : affinePoints XH.G (CommAlgCat.of F F) → affinePoints XG.G (CommAlgCat.of F F) → ℂ)
          (γH : affinePoints XH.G (CommAlgCat.of F F)) (γG : affinePoints XG.G (CommAlgCat.of F F)),
          IsStrongRigidMatch dG dH ℓ (MulEquiv.refl _) γH γG →
          Δ γH γG ≠ 0 →
          (∃ c, IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c) →
          IsTransferFactorAt D q a₀ dsc dG dH ℓ pair art jH s₀ sH v Δ γH γG →
          IsRigidStableFactor iotaT hsurj XG hXG dG XH hXH dH ℓ s Δ

/-- Every value of (5.10) for the trivial rigid inner twist returns the prime
Whittaker factor, assuming existence of prescribed choices. -/
def RigidWhittakerWeilTrivialStatement : Prop :=
  Weil.QuasiSplitChoiceExistsStatement.{u} →
  ∀ (F K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K] [IsSepClosure F K] [IsGalois F K]
    (inv : cohomology (unitsModule F K) 2 → RationalModIntegers),
    (∀ y, inv y = Langlands.GaloisCohomology.Local.invariant F K y) →
    ∀ (W : UExtension F K), W.IsCanonical inv →
    ∀ iotaT : TorusFamily W, IsKalethaTorusFamily inv W iotaT →
    ∀ (hsurj : ∀ i : Level F K, Function.Surjective (levelProj (F := F) (K := K) i))
      (WF : Type u) [Group WF] [TopologicalSpace WF] (L : MatrixLGroup WF)
      (D : StandardEndoscopicDatum L) (q : WF →* (K ≃ₐ[F] K))
      (XG : ReductiveObject F) [IsAffineHom XG.G.X.hom] [LocallyOfFiniteType XG.G.X.hom]
      (hXG : XG.IsValid K) (dG : GaloisPinningData F K XG.G)
      (jG : PinnedDualTorus dG →* ComplexGL L.n)
      (xG : dG.rootIndex → Multiplicative ℂ →* ComplexGL L.n)
      (XH : ReductiveObject F) [IsAffineHom XH.G.X.hom] [LocallyOfFiniteType XH.G.X.hom]
      [IsAffineHom XH.Gbar.X.hom] (hXH : XH.IsValid K) (dH : GaloisPinningData F K XH.G)
      (jH : PinnedDualTorus dH →* ComplexGL L.n)
      (xH : dH.rootIndex → Multiplicative ℂ →* ComplexGL L.n)
      (ℓ : cocharacterLattice dH.toSplitPinning.torus →+
        cocharacterLattice dG.toSplitPinning.torus)
      (ζ : XG.Z ≅ XH.Z) (s : ReductiveDualPlus hXH)
      (a₀ : AlgebraicFundamentalGroup.Choice F XG.G) [IsAffineHom a₀.cover.X.hom]
      [LocallyOfFiniteType a₀.cover.X.hom] (dsc : GaloisPinningData F K a₀.cover)
      (pair : TorusPairingFamily F K WF) (art : Subgroup WF → WF → Kˣ)
      (s₀ sH : WF → ComplexGL L.n) (v : AbsoluteValue F ℝ),
      IsPinnedRigidDatum D q XG dG jG xG XH hXH dH jH xH ℓ ζ s s₀ sH →
      Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
      (∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (iT : T.toGrp ⟶ XG.G),
        IsMaximalTorus iT → Weil.IsRootArtinFamily q art iT) →
        ∀ (D' : StandardEndoscopicDatum L) (ε : ℂ)
          (Δ : affinePoints XH.G (CommAlgCat.of F F) → affinePoints XG.G (CommAlgCat.of F F) → ℂ),
          ε ≠ 0 →
          IsWhittakerNormalizedPrime D q a₀ dsc dG dH ℓ pair art jH s₀ sH v D' ε Δ →
          ∀ (gH : affinePoints XH.G (CommAlgCat.of F F))
            (δ₀ : affinePoints XG.G (CommAlgCat.of F F)) (w : ℂ),
            IsRigidFactorValue' iotaT hsurj XG hXG dG XH hXH dH ℓ s
              (RigidInnerTwist.trivial W XG.G XG.z) Δ gH δ₀ w → w = Δ gH δ₀

/-- Independence of (5.10) on strongly regular matching pairs, assuming existence
of prescribed choices for the quasi-split comparison. -/
def RigidWhittakerWeilIndependenceStatement : Prop :=
  Weil.QuasiSplitChoiceExistsStatement.{u} →
  ∀ (F K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K] [IsSepClosure F K] [IsGalois F K]
    (inv : cohomology (unitsModule F K) 2 → RationalModIntegers),
    (∀ y, inv y = Langlands.GaloisCohomology.Local.invariant F K y) →
    ∀ (W : UExtension F K), W.IsCanonical inv →
    ∀ iotaT : TorusFamily W, IsKalethaTorusFamily inv W iotaT →
    ∀ (hsurj : ∀ i : Level F K, Function.Surjective (levelProj (F := F) (K := K) i))
      (WF : Type u) [Group WF] [TopologicalSpace WF] (L : MatrixLGroup WF)
      (D : StandardEndoscopicDatum L) (q : WF →* (K ≃ₐ[F] K))
      (XG : ReductiveObject F) [IsAffineHom XG.G.X.hom] [LocallyOfFiniteType XG.G.X.hom]
      (hXG : XG.IsValid K) (dG : GaloisPinningData F K XG.G)
      (jG : PinnedDualTorus dG →* ComplexGL L.n)
      (xG : dG.rootIndex → Multiplicative ℂ →* ComplexGL L.n)
      (XH : ReductiveObject F) [IsAffineHom XH.G.X.hom] [LocallyOfFiniteType XH.G.X.hom]
      [IsAffineHom XH.Gbar.X.hom] (hXH : XH.IsValid K) (dH : GaloisPinningData F K XH.G)
      (jH : PinnedDualTorus dH →* ComplexGL L.n)
      (xH : dH.rootIndex → Multiplicative ℂ →* ComplexGL L.n)
      (ℓ : cocharacterLattice dH.toSplitPinning.torus →+
        cocharacterLattice dG.toSplitPinning.torus)
      (ζ : XG.Z ≅ XH.Z) (s : ReductiveDualPlus hXH)
      (a₀ : AlgebraicFundamentalGroup.Choice F XG.G) [IsAffineHom a₀.cover.X.hom]
      [LocallyOfFiniteType a₀.cover.X.hom] (dsc : GaloisPinningData F K a₀.cover)
      (pair : TorusPairingFamily F K WF) (art : Subgroup WF → WF → Kˣ)
      (s₀ sH : WF → ComplexGL L.n) (v : AbsoluteValue F ℝ),
      IsPinnedRigidDatum D q XG dG jG xG XH hXH dH jH xH ℓ ζ s s₀ sH →
      Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
      (∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (iT : T.toGrp ⟶ XG.G),
        IsMaximalTorus iT → Weil.IsRootArtinFamily q art iT) →
        ∀ (D' : StandardEndoscopicDatum L) (ε : ℂ)
          (Δ : affinePoints XH.G (CommAlgCat.of F F) → affinePoints XG.G (CommAlgCat.of F F) → ℂ),
          ε ≠ 0 →
          IsWhittakerNormalizedPrime D q a₀ dsc dG dH ℓ pair art jH s₀ sH v D' ε Δ →
          ∀ (t : RigidInnerTwist W XG.G XG.z) (gH : affinePoints XH.G (CommAlgCat.of F F))
            (δ' : t.target.affinePoints (CommAlgCat.of F F)) (w w' : ℂ),
            IsStrongRigidMatch dG dH ℓ (isoPoints t.iso).symm gH δ' →
            IsRigidFactorValue' iotaT hsurj XG hXG dG XH hXH dH ℓ s t Δ gH δ' w →
            IsRigidFactorValue' iotaT hsurj XG hXG dG XH hXH dH ℓ s t Δ gH δ' w' → w = w'

end Langlands.Endoscopy.Rigid
