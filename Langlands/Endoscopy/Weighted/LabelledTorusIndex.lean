import Langlands.Endoscopy.Weighted.LabelLatticeAction

/-! # The full compact torus volume in residue coordinates -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ENNReal
open Langlands.GroupScheme Langlands.Endoscopy.Nonstandard Langlands.Ngo.Nonstandard
open Langlands.Henniart.Laumon

namespace Langlands.Endoscopy.Weighted

/-- Residue unit characters equivariant for every tame operator and every
Levi Weyl correction fixing the label. Their values have a common order bound
prime to the residue characteristic. -/
def labelResidueCharacters {D : BasedDatum} (S : Set D.I)
    {Γ : Type*} [Group Γ] (ρ : Γ →* D.datum.Aut)
    {k : Type*} [Field k] [Finite k] (π₀ : Gal(AlgebraicClosure k/k) →* Γ)
    (l : ToralLabel D (AlgebraicClosure k)) : Set (D.X → (AlgebraicClosure k)ˣ) :=
  {f | (∀ x y, f (x + y) = f x * f y) ∧
    (∀ (τ : TameOperator k) (w : leviWeyl D S),
      let a := w.val * (ρ (π₀ τ.gamma)).weightEquiv
      changeLabel a τ.onGrade l = l →
        ∀ x, (f (a x) : AlgebraicClosure k) = τ.gamma (f x : AlgebraicClosure k)) ∧
    ∃ n : TameIndex (ringChar k), ∀ x, (f x : AlgebraicClosure k) ^ n.val = 1}

/-- The number of residue characters attached to a toral label. -/
def labelIndex {D : BasedDatum} (S : Set D.I)
    {Γ : Type*} [Group Γ] (ρ : Γ →* D.datum.Aut)
    {k : Type*} [Field k] [Finite k] (π₀ : Gal(AlgebraicClosure k/k) →* Γ)
    (l : ToralLabel D (AlgebraicClosure k)) : ℕ :=
  Nat.card (labelResidueCharacters S ρ π₀ l)

/-- Compute the compact index on a chosen representative of the label orbit. -/
def labelOrbitIndex {D : BasedDatum} {S : Set D.I}
    {Γ : Type*} [Group Γ] (ρ : Γ →* D.datum.Aut)
    {k : Type*} [Field k] [Finite k] (π₀ : Gal(AlgebraicClosure k/k) →* Γ)
    (z : LabelOrbit D S (AlgebraicClosure k)) : ℕ :=
  labelIndex S ρ π₀ (labelOrbit_surjective S z).choose

/-- A chart with this label recovers the full compact index and the volume
for reduction Haar measure. For an invariant Levi the index depends only
on the label orbit. -/
def LabelledTorusIndexStatement {D : BasedDatum} (S : Set D.I)
    {Γ : Type*} [Group Γ] (ρ : Γ →* D.datum.Aut)
    {k : Type*} [Field k] [Finite k] {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} (P : TameGrading B)
    (π : Gal(SeparableClosure F/F) →* Γ) (π₀ : Gal(AlgebraicClosure k/k) →* Γ)
    (X : ToralPoint D B.tameField) (l : ToralLabel D (AlgebraicClosure k))
    {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine T.X.left]
    (e : D.X ≃ₗ[ℤ] geometricCharacters T) (hT : IsTorus T.toGrp) : Prop :=
  IsUnit (Nat.card D.datum.weylGroup : AlgebraicClosure k) →
  B.MatchesQuotient π π₀ → HasToralLabel P.graded X l →
  ToralChart S ρ π (B.geometricPoint X) e →
    let K := Plancherel.rationalCommonNormKernel T.toGrp
    (torusPositive T hT).relIndex K = labelIndex S ρ π₀ l ∧
    0 < labelIndex S ρ π₀ l ∧
    (∀ mu : pointMeasure T, ReductionHaar e hT mu →
      mu (K : Set (rationalPoints T.toGrp)) =
        (labelIndex S ρ π₀ l : ℝ≥0∞) * ↑(labelMass S l)) ∧
    (IsLevi D ρ S → (torusPositive T hT).relIndex K = labelOrbitIndex ρ π₀ (labelOrbit S l))

end Langlands.Endoscopy.Weighted
