import Langlands.Endoscopy.GeometricTransfer.CentralCompatibility
import Langlands.Endoscopy.GeometricTransfer.ArchCentralMatching

/-! # Translation on the centre in a geometric norm chart -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Transfer.CentralNorm
open Langlands.GroupScheme SimultaneousTransfer GeometricTransfer
open CentralTranslation (regular)
open scoped SimultaneousTransfer.PointInstances

universe u v

section
variable {F : Type u} [Field F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J}
  (N : NormData α θ) (E : Auxiliary θ φ)

/-- The geometric norm of a central point, computed before choosing a rational lift. -/
def Image (z : centralPoints G)
    (q : rationalPoints ((GroupScheme.baseChange (toAlgebraicClosure F)).obj H)) : Prop :=
  ∃ t, N.chart.sourceT t = baseChangeBasePoint (toAlgebraicClosure F) G z.val ∧
    N.chart.targetT (N.chart.ξPoints t) = q

/-- The auxiliary translation projects to the norm of the source translation. -/
def Linked (z : centralPoints G) (w : centralPoints J) : Prop :=
  Image N z (baseChangeBasePoint (toAlgebraicClosure F) H (E.project w.val))

end

/-- Compute the norm on central points, identify the translated matching
loci, and deduce the local compatibility conditions from relative factors.
For a monoid of translations at an archimedean place the multipliers may
be taken multiplicative, including when no rational pair exists. -/
def CentralNormStatement : Prop :=
  (∀ {F : Type u} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    {α : G ≅ G} {θ : H ≅ H} (N : NormData α θ),
    ∃! n : centralPoints G →* rationalPoints ((GroupScheme.baseChange (toAlgebraicClosure F)).obj H),
      ∀ z q, Image N z q ↔ n z = q) ∧
  (∀ {F : Type u} [Field F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} (N : NormData α θ) (E : Auxiliary θ φ)
    (z : centralPoints G) (w : centralPoints J), Linked N E z w →
    (∀ δ p, N.Related (E.project w.val * δ) (z.val * p) ↔ N.Related δ p) ∧
    (∀ δ, N.Strong (E.project w.val * δ) ↔ N.Strong δ) ∧
    (∀ δ, regular φ w δ ∈ N.rows E ↔ δ ∈ N.rows E) ∧
    ∀ δ p, z.val * p ∈ N.locus E (regular φ w δ) ↔ p ∈ N.locus E δ) ∧
  (∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {X : SourceSpace F} {Y : StableSpace F}
    (A : LocalMatching X Y) (z : centralPoints X.G) (w : centralPoints Y.J),
    Linked A.N Y.E z w →
    ((∀ x y r s : A.N.Pairs Y.E,
      y.val = (regular Y.φ w x.val.1, z.val * x.val.2) →
      s.val = (regular Y.φ w r.val.1, z.val * r.val.2) →
      A.A.relative.relative y s = A.A.relative.relative x r) ↔
      CentralTranslation.Compatible A z w)) ∧
  ∀ {F : Type u} [RCLike F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} (N : NormData α θ) (E : Auxiliary θ φ)
    (b : N.Pairs E → ℂˣ) {I : Type v} [Monoid I]
    (z : I →* centralPoints G) (w : I →* centralPoints J),
    (∀ i, Linked N E (z i) (w i)) →
    (∀ i, ∀ x y r s : N.Pairs E,
      y.val = (regular φ (w i) x.val.1, (z i).val * x.val.2) →
      s.val = (regular φ (w i) r.val.1, (z i).val * r.val.2) →
      b y * (b s)⁻¹ = b x * (b r)⁻¹) →
    ∃ a : I →* ℂˣ, (∀ i, ArchIntegrals.Central.Compatible N b (z i) (w i) (a i)) ∧
      (IsEmpty (N.Pairs E) → a = 1) ∧
      (Nonempty (N.Pairs E) → ∀ a' : I →* ℂˣ,
        (∀ i, ArchIntegrals.Central.Compatible N b (z i) (w i) (a' i)) → a' = a)

end Langlands.Endoscopy.Transfer.CentralNorm
