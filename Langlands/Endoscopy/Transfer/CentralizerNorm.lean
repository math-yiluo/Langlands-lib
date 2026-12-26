import Langlands.Endoscopy.Transfer.CentralNorm
import Langlands.Endoscopy.SimultaneousTransfer.LeviFibers

/-! # The geometric norm on the stabilizer of a matching pair -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Transfer.CentralizerNorm
open Langlands.GroupScheme SimultaneousTransfer GeometricTransfer
universe u

section
variable {K : Type u} [Field K] {G H : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G} {θ : H ≅ H}
  (C : NormChart α θ) (δ : rationalPoints H) (p : rationalPoints G)

/-- The conjugators that realize the pair also identify the two stabilizer
points via the quotient of pinned tori. -/
def Graph (a : rationalPoints G) (b : rationalPoints H) : Prop :=
  ∃ t x y, (rationalTwist α).conj x (C.sourceT t * C.e) = p ∧
    (rationalTwist θ).conj y (C.targetT (C.ξPoints t) * C.e') = δ ∧
    ∃ s, x * a * x⁻¹ = C.sourceT s ∧ y * b * y⁻¹ = C.targetT (C.ξPoints s)

/-- On the full source stabilizer this relation defines a unique homomorphism,
with values in the neutral part of the specified target stabilizer. -/
def Canonical {Z : GroupScheme (Spec (CommRingCat.of K))} [Smooth Z.X.hom]
    [IsAffineHom Z.X.hom] (i : Z ⟶ H) : Prop :=
  ∃! n : (rationalTwist α).centralizer p →* rationalPoints H,
    (∀ a, n a ∈ neutralPoints i) ∧
    ∀ a b, Graph C δ p a.val b ↔ n a = b
end

/-- The stabilizer norm is canonical for a regular source and toral neutral
target. This applies after auxiliary projection, and linked central translations
leave the geometric relation between stabilizer points unchanged. -/
def CentralizerNormStatement : Prop :=
  (∀ {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    {G H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    {α : G ≅ G} {θ : H ≅ H} (C : NormChart α θ), C.WeylCompatibility →
    ∀ (δ : rationalPoints H) (p : Regular α) (m : SemisimpleModel θ δ),
      IsTorus (identityComponent m.Z) → C.Related δ p.val → Canonical C δ p.val m.i) ∧
  ∀ {F : Type u} [Field F] [CharZero F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J}
    (N : NormData α θ) (E : Auxiliary θ φ) (δ : Regular φ) (p : Regular α),
    let k := toAlgebraicClosure F
    let u := baseChangeBasePoint k H (E.project δ.val)
    let v := baseChangeBasePoint k G p.val
    (∀ Q : E.Projection δ, N.Related (E.project δ.val) p.val →
      Canonical N.chart u v ((GroupScheme.baseChange k).map Q.i)) ∧
    ∀ (z : centralPoints G) (w : centralPoints J), CentralNorm.Linked N E z w →
      ∀ a b, Graph N.chart (baseChangeBasePoint k H (E.project (w.val * δ.val)))
        (baseChangeBasePoint k G (z.val * p.val)) a b ↔ Graph N.chart u v a b

end Langlands.Endoscopy.Transfer.CentralizerNorm
