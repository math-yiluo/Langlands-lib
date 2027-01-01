import Langlands.Endoscopy.Cover.Levi.WeightReduction
import Langlands.Endoscopy.Cover.Levi.ReductionLift
import Langlands.Endoscopy.Cover.Levi.Points

/-! # The same Levi cover from Weyl orbits and central weights -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover
open TransferFactor

universe u

set_option maxHeartbeats 1200000 in
/-- Fact 6.1.7 on the two presentations of the abelianized cover and the
resulting comparison on Levi points, including both relative lifts. -/
def LeviWeightCoversStatement : Prop :=
  ∀ (F K : Type u) [NontriviallyNormedField F] [LocallyCompactSpace F]
    [NormedField K] [NormedAlgebra F K] [FiniteDimensional F K] [IsGalois F K]
    (M G : GroupScheme (Spec (CommRingCat.of F))) (i : M ⟶ G) (hi : IsTwistedLevi i)
    (Z : CommGroupScheme (Spec (CommRingCat.of F))) (z : Z.toGrp ⟶ M),
    IsLargestCentralSubtorus z →
    ∀ (A : CommGroupScheme (Spec (CommRingCat.of F))) (q : M ⟶ A.toGrp),
    IsLeviAbelianization q →
    ∀ (S : CommGroupScheme (Spec (CommRingCat.of F))) (j : S.toGrp ⟶ M) (hj : IsMaximalTorus j)
      (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj S).toGrp),
    letI := hi.levi.isAffineHom
    letI := hi.ambient.isAffineHom
    ∀ hC : IsGaloisRootSet (characterLattice.galoisRepresentation F K S) (leviComplement K i j),
    let C := CoverDatum.ofRootSet hs hC
    (∃ D : CoverDatum F K A ↥(leviOrbitSet K i hj), ∃ π, IsLeviOrbitReduction i hj q C D π) ∧
    (∃ E : CoverDatum F K A ↥(rootFinset K (z ≫ i)), IsLeviWeightDatum i z q E) ∧
    ∀ (t : Z ⟶ S), CommGroupScheme.groupHom t ≫ j = z →
    ∀ (D : CoverDatum F K A ↥(leviOrbitSet K i hj)) (π : AdmissibleSet.Reduction
      C.toAdmissibleSet D.toAdmissibleSet), IsLeviOrbitReduction i hj q C D π →
    ∀ E : CoverDatum F K A ↥(rootFinset K (z ≫ i)), IsLeviWeightDatum i z q E →
    D.IsDoubleCover ∧ E.IsDoubleCover ∧ D.CharacterFormulas ∧ E.CharacterFormulas ∧
    (∃ χ, E.IsChi χ ∧ E.IsContinuous χ) ∧
    ∃! r : AdmissibleSet.Reduction D.toAdmissibleSet E.toAdmissibleSet,
      (∀ α, (r (π α)).val = characterLattice.baseChangePullback F K t α.val) ∧
      D.IsReduction E (𝟙 A) r ∧ C.IsReduction E (leviTorusMap j q) (r.comp π) ∧
      let compares := fun g : D.DoubleCover ≃ₜ* E.DoubleCover =>
        D.IsReductionLift E (𝟙 A) r (ContinuousMonoidHom.toContinuousMonoidHom g)
      (∃! g, compares g) ∧
      (∃! f, C.IsReductionLift D (leviTorusMap j q) π f) ∧
      (∃! h, C.IsReductionLift E (leviTorusMap j q) (r.comp π) h) ∧
      ∀ g, compares g →
        (∀ χ, E.IsChi χ → E.IsContinuous χ →
          D.IsChi (r.inflate χ) ∧ D.IsContinuous (r.inflate χ) ∧
          ∀ a b, E.HasChiCharacter χ a → D.HasChiCharacter (r.inflate χ) b →
            ∀ x, a.val (g x) = b.val x) ∧
        ∃! e : D.LeviCover q ≃ₜ* E.LeviCover q,
          (∀ x, (e x).val = (g (D.leviToTorus q x), D.leviProjection q x)) ∧
          (∀ ε, e (D.leviInl q ε) = E.leviInl q ε) ∧
          (∀ k, e (D.leviKerLift q k) = E.leviKerLift q k) ∧
          ∀ f h, C.IsReductionLift D (leviTorusMap j q) π f →
            C.IsReductionLift E (leviTorusMap j q) (r.comp π) h →
            ∃ hf hh, ∀ x, g (f x) = h x ∧
              e (D.leviLift q C j f.toMonoidHom hf x) = E.leviLift q C j h.toMonoidHom hh x

end Langlands.Endoscopy.Cover

