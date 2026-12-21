import Langlands.Endoscopy.Nonstandard.TripleClasses

/-! # Standard Levi subgroups and nonstandard Lie correspondence -/

noncomputable section
namespace Langlands.Endoscopy.Nonstandard

open Weighted GroupScheme LocalDuality

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {A B M N : DiagramPinned F K}

/-- A rational dominant cocharacter, including zero. -/
def DominantFixed (A : DiagramPinned F K) (ν : A.datum.Y) : Prop :=
  (∀ i ∈ A.datum.simple, 0 ≤ A.datum.datum.root' i ν) ∧
  (∀ σ : K ≃ₐ[F] K, (pinningStar A.pin σ).val.coweightEquiv ν = ν)

/-- Index a rational standard Levi by its full absolute root subset. -/
def StandardRoots (A : DiagramPinned F K) (S : Set A.datum.I) : Prop :=
  ∃ ν, DominantFixed A ν ∧ S = {i | A.datum.datum.root' i ν = 0}

/-- Restriction to both Levi subgroups keeps the full torus map and the
signed matching on their roots. -/
def LeviTriple.Restricts (T : LeviTriple A B) {μ : A.datum.Y} {ν : B.datum.Y}
    (m : DiagramStandardFace A M μ) (n : DiagramStandardFace B N ν)
    (L : LeviTriple M N) : Prop :=
  (∀ y, n.push.baseChange ℤ ℚ _ _ (L.j.push y) = T.j.push (m.push.baseChange ℤ ℚ _ _ y)) ∧
  (∀ i, m.index (L.τ i) = T.τ (n.index i) ∧ L.b i = T.b (n.index i))

/-- The standard Levi bijection, realization by inclusions over the base field,
and commutation on stable classes regular in the ambient group. -/
def TripleLeviStatement : Prop :=
  ∀ {F K : Type} [Field F] [CharZero F] [Field K] [CharZero K] [Algebra F K] [IsAlgClosure F K]
    {A B : DiagramPinned F K} (T : LeviTriple A B),
    (∀ S, StandardRoots A S ↔ StandardRoots B (T.τ ⁻¹' S)) ∧
    (∀ S, StandardRoots A S → ∃ (μ : A.datum.Y) (ν : B.datum.Y)
      (M N : DiagramPinned F K) (m : DiagramStandardFace A M μ) (n : DiagramStandardFace B N ν),
      DominantFixed A μ ∧ DominantFixed B ν ∧ Set.range m.index = S ∧
        Set.range n.index = T.τ ⁻¹' S) ∧
    ∀ {μ : A.datum.Y} {ν : B.datum.Y} {M N : DiagramPinned F K}
      (m : DiagramStandardFace A M μ) (n : DiagramStandardFace B N ν),
      DominantFixed A μ → DominantFixed B ν → Set.range n.index = T.τ ⁻¹' Set.range m.index →
      (∃ L, T.Restricts m n L) ∧ ∀ L, T.Restricts m n L →
        (∀ X, (L.lieMap X).comp n.pull.toLinearMap = T.lieMap (X.comp m.pull.toLinearMap)) ∧
        ∀ X : ToralPoint M.datum K, ToralRegular (D := A.datum) (X.comp m.pull.toLinearMap : ToralPoint A.datum K) →
        ∀ Y ∈ stableToralClass M.pin X, ∀ Z, L.Corresponds Y Z →
          T.Corresponds (Lie.targetMapLinear m.incl F Y) (Lie.targetMapLinear n.incl F Z)

end Langlands.Endoscopy.Nonstandard
