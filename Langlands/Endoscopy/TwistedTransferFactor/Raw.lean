import Langlands.Endoscopy.TwistedTransferFactor.Absolute
import Langlands.Endoscopy.SimultaneousTransfer.AdjointPower

/-! # Twisted absolute factors on regular pairs, with the discriminant and zero extension -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme SimultaneousTransfer

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} (N : NormData α θ) (E : Auxiliary θ φ)
  (hG : IsConnectedReductive G) (hα : FiniteGeometricOuterOrder α)

/-- The regular source point of a match. -/
def sourcePoint (x : N.Pairs E) : Regular α := ⟨x.val.2, x.property.2.1⟩

/-- The full moving quotient of square roots as a nonzero complex number. -/
def discriminant (x : N.Pairs E) : ℂˣ :=
  Units.mk0 (Transfer.deltaIV α E x.val.1 (sourcePoint N E x)) (by
    exact div_ne_zero (x.property.2.1.some.semisimple.sqrtDiscriminant_ne_zero hG hα)
      (E.discriminant_ne_zero x.val.1))

/-- The support and ratio conditions on a full raw factor, including rows with no match. -/
def IsRaw (R : RelativeTerms F (N.Pairs E)) (n : Convention) (Δ : Regular φ → Regular α → ℂ) :
    Prop :=
  (∀ δ p, Δ δ p ≠ 0 ↔ p.val ∈ N.locus E δ) ∧
    ∀ x y : N.Pairs E,
      Δ x.val.1 (sourcePoint N E x) / Δ y.val.1 (sourcePoint N E y) =
        (R.rawRelative n (discriminant N E hG hα) x y : ℂ)

/-- Bijection between non-discriminant solutions on matches and the full KS factors.
The scalar in `Transfer.coefficient` is free and the actual discriminant is nonzero. -/
def RawStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G H J : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} (N : NormData α θ) (E : Auxiliary θ φ)
    (hG : IsConnectedReductive G) (hα : FiniteGeometricOuterOrder α)
    (R : RelativeTerms F (N.Pairs E)) (n : Convention),
    (∀ δ p, Transfer.deltaIV α E δ p ≠ 0) ∧
    (∀ b e, IsRaw N E hG hα R n (Transfer.coefficient N E b e) ↔ IsAbsolute R n b) ∧
    (∀ Δ, IsRaw N E hG hα R n Δ ↔
      ∃! b, IsAbsolute R n b ∧ Δ = Transfer.coefficient N E b 1) ∧
    (R.data.Transitive ↔ ∃ Δ, IsRaw N E hG hα R n Δ) ∧
    (R.data.Transitive → ∀ o : N.Pairs E,
      (∀ c : ℂˣ, ∃! Δ, IsRaw N E hG hα R n Δ ∧ Δ o.val.1 (sourcePoint N E o) = c.val) ∧
      ∀ Δ, IsRaw N E hG hα R n Δ ↔
        ∃! e, Δ = Transfer.coefficient N E (n.product (R.atReference o)) e) ∧
    (IsEmpty (N.Pairs E) → ∀ Δ, IsRaw N E hG hα R n Δ ↔ Δ = 0)

end Langlands.Endoscopy.TwistedTransferFactor
