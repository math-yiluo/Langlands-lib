import Langlands.Endoscopy.Cover.Levi.RootPartition
import Langlands.Endoscopy.Cover.Levi.InvariantCharacters
import Langlands.Endoscopy.Cover.Levi.PointLaws
import Langlands.Endoscopy.Cover.Levi.ReductionNorms
import Langlands.Endoscopy.Cover.AdmissibleCharacter

/-! # The complementary-root cover over a maximal torus of a twisted Levi -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover
open TransferFactor GroupTheory

universe u

set_option maxHeartbeats 1000000 in
/-- Definition 6.4.1(1) and Lemma 6.4.2 in orbit coordinates. The pullback of
χ-characters specifies the map to the torus cover uniquely. -/
def LeviRelativeLiftStatement : Prop :=
  ∀ (F K : Type u) [NontriviallyNormedField F] [LocallyCompactSpace F]
    [NormedField K] [NormedAlgebra F K] [FiniteDimensional F K] [IsGalois F K]
    (M G : GroupScheme (Spec (CommRingCat.of F))) (i : M ⟶ G) (hi : IsTwistedLevi i)
    (S : CommGroupScheme (Spec (CommRingCat.of F))) (j : S.toGrp ⟶ M) (hj : IsMaximalTorus j)
    (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj S).toGrp),
    letI := hi.levi.isAffineHom
    letI := hi.ambient.isAffineHom
    ∃ hC : IsGaloisRootSet (characterLattice.galoisRepresentation F K S) (leviComplement K i j),
    let B := CoverDatum.ofRootSet hs hC
    B.IsDoubleCover ∧ B.CharacterFormulas ∧
    (∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (q : M ⟶ T.toGrp),
      IsLeviAbelianization q) ∧
    ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (q : M ⟶ T.toGrp),
      IsLeviAbelianization q →
      let presents := fun {R : Type u} [Finite R] (D : CoverDatum F K T R)
          (π : AdmissibleSet.Reduction B.toAdmissibleSet D.toAdmissibleSet) =>
        B.IsReduction D (leviTorusMap j q) π ∧
        ∀ a b, π a = π b ↔ ∃ w ∈ leviWeylGroup K hj, w a.val = b.val
      IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp ∧
      (∃ (R : Type u) (_ : Finite R) (D : CoverDatum F K T R), ∃ π, presents D π) ∧
      ∀ {R : Type u} [Finite R] (D : CoverDatum F K T R), ∀ π, presents D π →
        D.IsDoubleCover ∧ D.CharacterFormulas ∧ (∃ χ, D.IsChi χ ∧ D.IsContinuous χ) ∧
        (∀ χ, D.IsChi χ → D.IsContinuous χ →
          B.IsChi (π.inflate χ) ∧ B.IsContinuous (π.inflate χ)) ∧
        IsTopologicalGroup (D.LeviCover q) ∧ T2Space (D.LeviCover q) ∧
        LocallyCompactSpace (D.LeviCover q) ∧
        TopologicalGroup.IsSES (D.leviInl q) (D.leviProjection q) ∧
        IsCoveringMap (D.leviProjection q) ∧
        (D.leviInl q).range ≤ Subgroup.center (D.LeviCover q) ∧
        Continuous (D.leviToTorus q) ∧ Continuous (D.leviKerLift q) ∧
        (∀ m, (D.leviKerLift q m).val = (1, m.val)) ∧
        let pulls := fun (g : B.DoubleCover →ₜ* D.DoubleCover) =>
          g.toMonoidHom.comp B.inl = D.inl ∧
          D.projection.comp g.toMonoidHom =
            (leviQuotient q).comp ((leviInclusion j).comp B.projection) ∧
          ∀ χ, D.IsChi χ → D.IsContinuous χ → ∀ a b,
            D.HasChiCharacter χ a → B.HasChiCharacter (π.inflate χ) b →
              ∀ x, a.val (g x) = b.val x
        (∃! g, pulls g) ∧
        ∀ g (hg : pulls g),
          let l := D.leviLift q B j g.toMonoidHom hg.2.1
          Continuous l ∧ Topology.IsClosedEmbedding l ∧ l.comp B.inl = D.leviInl q ∧
          (D.leviToTorus q).comp l = g.toMonoidHom ∧
          (D.leviProjection q).comp l = (leviInclusion j).comp B.projection ∧
          ∃! e : B.DoubleCover ≃ₜ* Pullback (D.leviProjection q) (leviInclusion j),
            ∀ x, (e x).val = (l x, B.projection x)

end Langlands.Endoscopy.Cover
