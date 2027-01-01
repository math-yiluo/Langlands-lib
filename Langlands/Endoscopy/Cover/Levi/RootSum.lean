import Langlands.Endoscopy.Cover.Levi.RootPartition
import Langlands.Endoscopy.Cover.Levi.Unramified
import Langlands.GroupTheory.ExtensionPullback

/-! # The Baer sum on actual roots and the internal unramified section -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover
open TransferFactor GroupTheory

universe u

set_option maxHeartbeats 800000 in
/-- The quotient in Remark 6.4.6 on a maximal torus of a twisted Levi.
The last clause uses only unramifiedness on the internal symmetric roots. -/
def LeviRootSumStatement : Prop :=
  ∀ (F K : Type u) [NontriviallyNormedField F] [LocallyCompactSpace F]
    [NormedField K] [NormedAlgebra F K] [FiniteDimensional F K] [IsGalois F K]
    (M G : GroupScheme (Spec (CommRingCat.of F))) (i : M ⟶ G) (hi : IsTwistedLevi i)
    (S : CommGroupScheme (Spec (CommRingCat.of F))) (j : S.toGrp ⟶ M) (hj : IsMaximalTorus j)
    (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj S).toGrp),
    letI := hi.levi.isAffineHom
    letI := hi.ambient.isAffineHom
    ∃ hji : IsMaximalTorus (j ≫ i),
    ∃ hC : IsGaloisRootSet (characterLattice.galoisRepresentation F K S) (leviComplement K i j),
    let A := CoverDatum.ofRoots hi.levi hj hs
    let B := CoverDatum.ofRootSet hs hC
    let D := CoverDatum.ofRoots hi.ambient hji hs
    let X := Pullback A.projection B.projection
    A.IsDoubleCover ∧ B.IsDoubleCover ∧ D.IsDoubleCover ∧
    (∃! e : (↥(rootFinset K j) ⊕ ↥(leviComplement K i j)) ≃ ↥(rootFinset K (j ≫ i)),
      A.IsPartition B D e) ∧
    (∃ α, A.IsChi α ∧ A.IsContinuous α) ∧ (∃ β, B.IsChi β ∧ B.IsContinuous β) ∧
    ∃! m : X →ₜ* D.DoubleCover,
      IsOpenQuotientMap m ∧
      (∀ x, D.projection (m x) = A.projection x.val.1) ∧
      (∀ x z w, x.val = (A.inl z, B.inl w) → m x = D.inl (z * w)) ∧
      (∀ x, m x = 1 ↔ ∃ z, x.val = (A.inl z, B.inl z)) ∧
      (∀ (a : GenuineCharacter A.inl) (b : GenuineCharacter B.inl),
        ∃! d : GenuineCharacter D.inl, ∀ x, d.val (m x) = a.val x.val.1 * b.val x.val.2) ∧
      (∀ α β, A.IsChi α → A.IsContinuous α → B.IsChi β → B.IsContinuous β →
        ∃! χ : splitCharacters F K S → Kˣ → ℂˣ,
          χ ∘ A.label = α ∧ χ ∘ B.label = β ∧ (∀ r, r ∉ rootFinset K (j ≫ i) → χ r = 1) ∧
          D.IsChi (χ ∘ D.label) ∧ D.IsContinuous (χ ∘ D.label) ∧
          ∃ (a : GenuineCharacter A.inl) (b : GenuineCharacter B.inl) (d : GenuineCharacter D.inl),
            A.HasChiCharacter α a ∧ B.HasChiCharacter β b ∧ D.HasChiCharacter (χ ∘ D.label) d ∧
            ∀ x, d.val (m x) = a.val x.val.1 * b.val x.val.2) ∧
      (IsUltrametricDist F → (∀ r, A.Symmetric r → ∃ π, A.SharedUniformizer r π) →
        (∃ α, A.IsUnramifiedChi α) ∧
        ∃! a : GenuineCharacter A.inl,
          (∀ α, A.IsUnramifiedChi α → A.HasChiCharacter α a) ∧
          ∃! s : Lie.AffinePoints S.toGrp F →ₜ* A.DoubleCover,
            (∀ t, A.projection (s t) = t ∧ a.val (s t) = 1) ∧
            ∃! E : B.DoubleCover ≃ₜ* D.DoubleCover,
              (∀ x : X, x.val.1 = s (B.projection x.val.2) → E x.val.2 = m x) ∧
              (∀ y, D.projection (E y) = B.projection y) ∧
              (∀ z, E (B.inl z) = D.inl z) ∧
              ∀ (b : GenuineCharacter B.inl) (d : GenuineCharacter D.inl),
                (∀ y, d.val (E y) = b.val y) ↔
                ∀ x, d.val (m x) = a.val x.val.1 * b.val x.val.2)

end Langlands.Endoscopy.Cover
