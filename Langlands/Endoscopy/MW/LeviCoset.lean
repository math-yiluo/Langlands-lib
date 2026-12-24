import Langlands.Endoscopy.MW.Parabolic
import Langlands.GroupScheme.GaloisPointRational

/-! # Rational representatives of geometric Levi cosets -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Endoscopy.MW
open GaloisPointComparison

namespace ParabolicPair
variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  (A : ParabolicPair G)

/-- Geometric points of the given Levi inside the ambient group. -/
abbrev geometricLevi : Subgroup (rationalPoints (baseChanged F (AlgebraicClosure F) G)) :=
  (rationalPoints.map ((GroupScheme.baseChange (toAlgebraicClosure F)).map A.m)).range

end ParabolicPair

/-- A geometric coset `xM` is Galois-fixed precisely when it contains a
rational point, and the rational representatives form one coset of `M(F)`. -/
def LeviCosetStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (A : ParabolicPair G),
    let Ω := AlgebraicClosure F
    let ext := rationalExtend F Ω G
    (∀ x : rationalPoints (baseChanged F Ω G),
      (∀ σ, x⁻¹ * rationalConjugate F Ω G σ x ∈ A.geometricLevi) ↔
        ∃ g : rationalPoints G, (ext g)⁻¹ * x ∈ A.geometricLevi) ∧
    (∀ g h : rationalPoints G,
      (ext g)⁻¹ * ext h ∈ A.geometricLevi ↔ g⁻¹ * h ∈ (rationalPoints.map A.m).range)

end Langlands.Endoscopy.MW
