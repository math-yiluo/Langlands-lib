import Langlands.LocalFactor.ArchimedeanScaling
import Langlands.Endoscopy.TransferFactor.ArchFactors
import Langlands.Endoscopy.TransferFactor.WhittakerArtin
import Langlands.Endoscopy.TransferFactor.NormalizationStatements

/-! # Whittaker normalization at infinite places -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Arch

universe u

namespace Whittaker

open LocalFactor.Archimedean

/-- Archimedean coordinates and additive scale. In the real case include the
nonidentity element of the Galois group, the image of `-1` by reciprocity. -/
inductive AdditiveData (F K : Type u) [Field F] [Field K] [Algebra F K] where
  | real (e : F ≃+* ℝ) (a : ℝˣ) (σ : K ≃ₐ[F] K) (hne : σ ≠ 1) (hsq : σ ^ 2 = 1)
  | complex (e : F ≃+* ℂ) (a : ℂˣ)

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

/-- Pull the scaled real or complex trace character back to `F`. -/
def AdditiveData.character (ψ : AdditiveData F K) (x : F) : ℂ :=
  match ψ with
  | .real e a _ _ _ => realScaledCharacter a (e x)
  | .complex e a => complexScaledCharacter a (e x)

/-- Galois image of `-1` under local reciprocity. -/
def AdditiveData.conjugation (ψ : AdditiveData F K) : K ≃ₐ[F] K :=
  match ψ with
  | .real _ _ σ _ _ => σ
  | .complex _ _ => 1

/-- The action on the complexified character lattice of the splitting torus. -/
abbrev action (d : GaloisPinningData F K G) :=
  TransferFactor.Whittaker.complexAction (characterLattice.galoisRepresentation F K d.torus)

/-- Multiplicity of the sign character in the real case. -/
def signMultiplicity (d : GaloisPinningData F K G) (σ : K ≃ₐ[F] K) : ℕ :=
  Module.finrank ℂ (Module.End.eigenspace (action d σ) (-1))

/-- The Langlands constant for the virtual representation `V_G - V_H`. -/
def epsilon (ψ : AdditiveData F K) (dG : GaloisPinningData F K G)
    (dH : GaloisPinningData F K H) : ℂ :=
  match ψ with
  | .real _ a σ _ _ =>
    (Complex.I * (realSign a : ℂ)) ^ signMultiplicity dG σ /
    (Complex.I * (realSign a : ℂ)) ^ signMultiplicity dH σ
  | .complex _ _ => 1

/-- Determinant of `V_G - V_H` at the image of `-1`. -/
def determinant (ψ : AdditiveData F K) (dG : GaloisPinningData F K G)
    (dH : GaloisPinningData F K H) : ℂ :=
  LinearMap.det (action dG ψ.conjugation) / LinearMap.det (action dH ψ.conjugation)

end Whittaker

section Terms

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {aL : W → ComplexGL L.n}
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]

def choiceDeltaI (a₀ : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a₀.cover.X.hom]
    [LocallyOfFiniteType a₀.cover.X.hom] (dsc : GaloisPinningData F K a₀.cover)
    (c : QuasiSplitChoice F K L G H) : ℂ :=
  (deltaI F K (choiceWithTorus a₀ c.inclusion c.isMaximal) dsc c.aData c.sT : ℂ)

def choiceDeltaIIIOne (a₀ : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a₀.cover.X.hom]
    [LocallyOfFiniteType a₀.cover.X.hom] (γG : affinePoints G (CommAlgCat.of F F))
    (c : QuasiSplitChoice F K L G H) : ℂ :=
  (deltaIIIOne F K (choiceWithTorus a₀ c.inclusion c.isMaximal) γG c.image c.sT : ℂ)

def choiceDeltaIV (v : AbsoluteValue F ℝ) (c : QuasiSplitChoice F K L G H) : ℂ :=
  ((deltaIVOf K v c.inclusion c.inclusionH c.embedding c.point ^ placePower F : ℝ) : ℂ)

end Terms

section Factor

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {aL : W → ComplexGL L.n} (D : EndoscopicDatum L aL) (q : W →* (K ≃ₐ[F] K))
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  (a₀ : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a₀.cover.X.hom]
  [LocallyOfFiniteType a₀.cover.X.hom] (dsc : GaloisPinningData F K a₀.cover)
  (dG : GaloisPinningData F K G) (dH : GaloisPinningData F K H)
  (ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
  (pair : TorusPairingFamily F K W) (art : Subgroup W → W → Kˣ)
  (jH : PinnedDualTorus dH →* ComplexGL L.n) (s₀ sH : W → ComplexGL L.n)
  (v : AbsoluteValue F ℝ)

def deltaZeroD (γG : affinePoints G (CommAlgCat.of F F)) (c : QuasiSplitChoice F K L G H) : ℂ :=
  (deltaI F K (choiceWithTorus a₀ c.inclusion c.isMaximal) dsc c.aData c.sT : ℂ) *
    deltaIIOf K c.inclusion c.inclusionH c.embedding c.aData c.chi c.point *
    (deltaIIIOne F K (choiceWithTorus a₀ c.inclusion c.isMaximal) γG c.image c.sT : ℂ) *
    (deltaIIITwoD D q pair s₀ sH c : ℂ) *
    ((deltaIVOf K v c.inclusion c.inclusionH c.embedding c.point ^ placePower F : ℝ) : ℂ)

def IsWhittakerNormalized (ψ : Whittaker.AdditiveData F K)
    (Δ : affinePoints H (CommAlgCat.of F F) → affinePoints G (CommAlgCat.of F F) → ℂ) : Prop :=
  ∀ (γH : affinePoints H (CommAlgCat.of F F)) (γG : affinePoints G (CommAlgCat.of F F))
    (c : QuasiSplitChoice F K L G H),
    IsStronglyRegularPoint F K γG →
    IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c →
    Δ γH γG = Whittaker.epsilon ψ dG dH * deltaZero D q a₀ dsc pair s₀ sH v γG c

def IsWhittakerNormalizedD (ψ : Whittaker.AdditiveData F K)
    (Δ : affinePoints H (CommAlgCat.of F F) → affinePoints G (CommAlgCat.of F F) → ℂ) : Prop :=
  ∀ (γH : affinePoints H (CommAlgCat.of F F)) (γG : affinePoints G (CommAlgCat.of F F))
    (c : QuasiSplitChoice F K L G H),
    IsStronglyRegularPoint F K γG →
    IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c →
    IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c.invChi →
    Δ γH γG = Whittaker.epsilon ψ dG dH * deltaZeroD D q a₀ dsc pair s₀ sH v γG c

def IsWhittakerNormalizedPrime (D' : EndoscopicDatum L aL) (ψ : Whittaker.AdditiveData F K)
    (Δ : affinePoints H (CommAlgCat.of F F) → affinePoints G (CommAlgCat.of F F) → ℂ) : Prop :=
  IsInverseDatum D D' ∧ IsWhittakerNormalized D' q a₀ dsc dG dH ℓ pair art jH s₀ sH v ψ Δ

end Factor

end Langlands.Endoscopy.TransferFactor.Arch
