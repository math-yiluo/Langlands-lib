import Langlands.Endoscopy.Weighted.DiagramStandardLevi
import Langlands.Endoscopy.Weighted.DiagramCartanProof
import Langlands.Ngo.Nonstandard.WeylComparisonProof

/-! # Nonstandard endoscopic triples in compatible rational chambers -/

noncomputable section
namespace Langlands.Endoscopy.Nonstandard

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted LocalDuality
open Langlands.Ngo.Nonstandard
open scoped _root_.CategoryTheory.MonObj

variable {F K : Type} [Field F] [Field K] [Algebra F K]

/-- The two signed root correspondences on the full torus. This form also
applies to the standard Levi subgroups, which may have a central torus. -/
structure LeviTriple (A B : DiagramPinned F K) where
  first : IsQuasiSplit A.group
  second : IsQuasiSplit B.group
  chamber₁ : A.RationalChamber
  chamber₂ : B.RationalChamber
  j : Isogeny A.datum B.datum
  galois : ∀ σ : K ≃ₐ[F] K, j.ActsTogether (A.pin.galoisAction σ) (B.pin.galoisAction σ)
  τ : B.datum.I ≃ A.datum.I
  b : B.datum.I → ℚ
  positive : ∀ i, B.datum.base.IsPos i ↔ A.datum.base.IsPos (τ i)
  simple : ∀ i, i ∈ B.datum.simple ↔ τ i ∈ A.datum.simple
  roots : ∀ i, ScalesRoot j (τ i) i (b i)
  coroots : ∀ i, j.push (ratMap A.datum.Y (A.datum.datum.coroot (τ i))) =
    b i • ratMap B.datum.Y (B.datum.datum.coroot i)

/-- Waldspurger §1.7, with the compatible Borel pairs of the lemma there. -/
structure Triple (A B : DiagramPinned F K) extends LeviTriple A B where
  sc₁ : IsSimplyConnected A.group
  sc₂ : IsSimplyConnected B.group

variable {A B A' B' : DiagramPinned F K}

/-- The induced isomorphism on geometric torus Lie algebras in character coordinates. -/
def LeviTriple.lieMap [CharZero K] (T : LeviTriple A B) :
    ToralPoint A.datum K ≃ₗ[K] ToralPoint B.datum K :=
  toralTransport T.j K (DiagramCartanProof.toralUnits T.j K)

/-- The unique correspondence intertwining the rational character actions. -/
def LeviTriple.weyl (T : LeviTriple A B) : A.datum.datum.weylGroup ≃* B.datum.datum.weylGroup :=
  (weylComparison T.j).exists.choose

/-- An isomorphism over the base field with the induced map on cocharacters
of the distinguished tori. It need not preserve the Borel. -/
structure TorusPairIso (A A' : DiagramPinned F K) where
  groupIso : A.group ≅ A'.group
  push : A.datum.Y ≃ₗ[ℤ] A'.datum.Y
  torus : IsLeviTorusMap (p := A) (n := A') groupIso.hom push.toLinearMap

/-- The square of §1.7 (4), with scalar on the lower horizontal arrow. -/
def Triple.ScaleSquare (T : Triple A B) (U : Triple A' B') (c : ℚ) : Prop :=
  ∃ (a : TorusPairIso A A') (b : TorusPairIso B B'), ∀ y,
    b.push.baseChange ℤ ℚ _ _ (T.j.push y) = c • U.j.push (a.push.baseChange ℤ ℚ _ _ y)

/-- Waldspurger's F-equivalence. -/
def Triple.Equivalent (T : Triple A B) (U : Triple A' B') : Prop :=
  ∃ c : ℚ, c ≠ 0 ∧ T.ScaleSquare U c

/-- The positive rescaling convention in Mœglin–Waldspurger III.6.1. -/
def Triple.MWEquivalent (T : Triple A B) (U : Triple A' B') : Prop :=
  ∃ c : ℚ, 0 < c ∧ T.ScaleSquare U c

/-- The Weyl map on reflections and cocharacters, and the precise split of
nonzero rescalings according to the sign of the comparison square. -/
def TripleComparisonStatement : Prop :=
  ∀ {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K],
    (∀ {A B : DiagramPinned F K} (T : LeviTriple A B),
      (∀ i, T.weyl (RootPairing.weylGroup.ofIdx A.datum.datum (T.τ i)) =
      RootPairing.weylGroup.ofIdx B.datum.datum i) ∧
      (∀ w y, T.j.push (w.val.coweightEquiv.symm.baseChange ℤ ℚ _ _ y) =
      (T.weyl w).val.coweightEquiv.symm.baseChange ℤ ℚ _ _ (T.j.push y)) ∧
      (∀ (c : ℚ) i, c • T.j.push.symm (ratMap B.datum.Y (B.datum.datum.coroot i)) =
        (c / T.b i) • ratMap A.datum.Y (A.datum.datum.coroot (T.τ i)))) ∧
    ∀ {A B A' B' : DiagramPinned F K} (S : Triple A B) (U : Triple A' B'),
      S.Equivalent U ↔ S.MWEquivalent U ∨ ∃ c : ℚ, 0 < c ∧ S.ScaleSquare U (-c)

end Langlands.Endoscopy.Nonstandard
