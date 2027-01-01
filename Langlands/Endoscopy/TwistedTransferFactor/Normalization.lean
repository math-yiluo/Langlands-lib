import Langlands.Endoscopy.TwistedTransferFactor.Fourth
import Langlands.Endoscopy.TwistedTransferFactor.Raw

/-! # Absolute scalars for the two corrected products -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor
open Langlands.GroupScheme SimultaneousTransfer
universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} (N : NormData α θ) (E : Auxiliary θ φ)

/-- The positive square root of the absolute torus determinant as a complex unit. -/
def twistUnit : ℂˣ := Units.mk0 N.twistRoot (Complex.ofReal_ne_zero.mpr
  (Real.sqrt_pos.mpr ((LocalField.residueNormalizedAbsoluteValue F).pos N.nonzero)).ne')

/-- Coefficient with the KS fourth factor, extended by zero outside matches. -/
def ksCoefficient (b : N.Pairs E → ℂˣ) (e : ℂˣ) (δ : Regular φ) (p : Regular α) : ℂ :=
  (e : ℂ) * N.extend E b δ p.val * ksFourth N E δ p

/-- Corrected Whittaker formula with the three evaluated terms and the
Langlands epsilon factor supplied. Both conventions use the same epsilon factor. -/
def whittakerProduct (B : Transfer.FactorTerms (N.Pairs E)) (ε : ℂˣ) (n : Convention) :
    Regular φ → Regular α → ℂ := ksCoefficient N E (n.product B) ε

/-- Absolute normalization, the two Whittaker products on matches, and the
comparison of full factors for different choices of terms and scalar. -/
def NormalizationStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G H J : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} (N : NormData α θ) (E : Auxiliary θ φ)
    (hG : IsConnectedReductive G) (hα : FiniteGeometricOuterOrder α),
    (∀ b e, ksCoefficient N E b e = Transfer.coefficient N E b (e / twistUnit N)) ∧
    (∀ (R : RelativeTerms F (N.Pairs E)) n b e,
      IsRaw N E hG hα R n (ksCoefficient N E b e) ↔ IsAbsolute R n b) ∧
    (∀ b e b' e', ksCoefficient N E b e = ksCoefficient N E b' e' ↔
      ∀ x, e * b x = e' * b' x) ∧
    ∀ (B : Transfer.FactorTerms (N.Pairs E)) (ε : ℂˣ) (x : N.Pairs E),
      let Δ (n : Convention) := whittakerProduct N E B ε n x.val.1 (sourcePoint N E x)
      let iv := ksFourth N E x.val.1 (sourcePoint N E x)
      Δ .prime = ((ε * ((B.newI x * B.III x)⁻¹ * B.II x) : ℂˣ) : ℂ) * iv ∧
      Δ .renormalized = ((ε * (B.newI x * (B.II x)⁻¹ * B.III x) : ℂˣ) : ℂ) * iv ∧
      Δ .prime * Δ .renormalized = ((ε : ℂ) * iv) ^ 2

end Langlands.Endoscopy.TwistedTransferFactor
