import Langlands.Endoscopy.Weighted.ToralDeterminant
import Langlands.Endoscopy.Weighted.TameGrading
import Langlands.Endoscopy.Weighted.TameCentralizers

/-! # The discriminant multiplier in localization at the first toral depth -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Langlands.Ngo Nonstandard
open scoped CategoryTheory.MonObj GroupScheme.Lie.FieldLie

universe i x y u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 9000

/-- A lift of the common leading vector and a regular perturbation in its centralizer.
`R` is the set of roots of the group at this step. -/
structure LeadingPair {D : BasedDatum} {K k : Type*} [Field K] [Field k]
    (P : GradedField K k) (R : Set D.I) (Z₀ X₀ : ToralPoint D K) (r : ℚ)
    (Z : ToralPoint D k) : Prop where
  leading : ToralLeading P Z₀ r Z
  central : ∀ i ∈ R, Z₀ (D.datum.root i) = 0 ↔ i ∈ remainingRoots R Z
  deeper : ∀ χ, (r : WithTop ℚ) < P.val (X₀ χ)
  regular : ∀ i ∈ remainingRoots R Z, X₀ (D.datum.root i) ≠ 0

/-- Toral coordinates of a rational Lie element for a split pinning
of the scalar extension, allowing geometric conjugation. -/
def InToralCoordinates {F K : Type u} [Field F] [Field K] [Algebra F K]
    {D : BasedDatum} (R : Set D.I) (X : ToralPoint D K)
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (a : Additive (lieKernel G F)) : Prop :=
  let G' := (GroupScheme.baseChange (algebraBaseMap F K)).obj G
  letI : IsAffineHom G'.X.hom :=
    inferInstanceAs (IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap F K)))
  ∃ (p : SplitPinning G') (J : LeviCoordinates p D R) (g : Lie.AffinePoints G K)
      (ξ : lieKernel p.torus.toGrp K),
    IsToralTangent ξ (J.coordinates X) ∧
    lieKernelMapLinear G (Algebra.ofId F K) a =
      adjoint G K g (Lie.kernelBaseChangeLinearEquiv F K G K (toralVector p ξ))

/-- Contribution from the roots lost at depth `r` to the square root of
the normalized absolute Lie discriminant. -/
def leadingMultiplier {D : BasedDatum} {k : Type*} [Field k] (q : ℕ)
    (R : Set D.I) (r : ℚ) (Z : ToralPoint D k) : ℝ :=
  (q : ℝ) ^ (-(r : ℝ) * (R \ remainingRoots R Z).ncard / 2)

/-- The sum is regular and each lost root contributes valuation `r`.
The discriminants are computed on the actual Lie algebras over the ground field. -/
def LeadingDiscriminantStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {k : Type v} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} (P : TameGrading B) {R : Set D.I}
    {Z₀ X₀ : ToralPoint D B.tameField} {r : ℚ} {Z : ToralPoint D (AlgebraicClosure k)},
    LeadingPair P.graded R Z₀ X₀ r Z →
    (∀ i ∈ R, (Z₀ + X₀) (D.datum.root i) ≠ 0) ∧
    (∀ i ∈ R \ remainingRoots R Z, P.graded.val ((Z₀ + X₀) (D.datum.root i)) = r) ∧
    ∀ {G H : GroupScheme (Spec (CommRingCat.of F))}
      [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
      [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
      (a : Additive (lieKernel G F)) (b : Additive (lieKernel H F)),
      InToralCoordinates R (B.geometricPoint (Z₀ + X₀)) G a →
      InToralCoordinates (remainingRoots R Z) (B.geometricPoint X₀) H b →
      lieDiscriminantFactor F a = leadingMultiplier (Nat.card k) R r Z * lieDiscriminantFactor F b

end Langlands.Endoscopy.Weighted
