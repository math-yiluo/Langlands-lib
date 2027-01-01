import Langlands.Endoscopy.Cover.FiniteDescent
import Langlands.Endoscopy.Cover.Levi.WeightReduction

/-! # Finite Galois models of the two twisted Levi reductions -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover
open TransferFactor

universe u v w

/-- A comparison of signed indices over a tower, using restriction on automorphisms
and extension of scalars on the characters of the common torus. -/
def CoverDatum.IsScalarExtension {F E K : Type u} [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra F K] [Algebra E K] [IsScalarTower F E K] [Normal F E]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {X : Type v} {Y : Type w}
    [Finite X] [Finite Y] (D : CoverDatum F E T X) (H : CoverDatum F K T Y) (e : X ≃ Y) : Prop :=
  (∀ (σ : K ≃ₐ[F] K) x, e (D.act (σ.restrictNormal E) x) = H.act σ (e x)) ∧
  (∀ x, e (D.neg x) = H.neg (e x)) ∧
  ∀ x, H.label (e x) = characterExtension F E K T (D.label x)

section
variable {F : Type u} [Field F] {M G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom M.X.hom] [IsAffineHom G.X.hom]
  {S Z A : CommGroupScheme (Spec (CommRingCat.of F))} {i : M ⟶ G} {j : S.toGrp ⟶ M}

/-- The signed partition and both reductions at one maximal torus. -/
structure LeviCoverDiagram (K : Type u) [Field K] [Algebra F K] (hi : IsTwistedLevi i)
    (hj : IsMaximalTorus j) (z : Z.toGrp ⟶ M) (q : M ⟶ A.toGrp) (t : Z ⟶ S) where
  split : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj S).toGrp
  maximal : IsMaximalTorus (j ≫ i)
  stable : IsGaloisRootSet (characterLattice.galoisRepresentation F K S) (leviComplement K i j)
  union : (↥(rootFinset K j) ⊕ ↥(leviComplement K i j)) ≃ ↥(rootFinset K (j ≫ i))
  partition : (CoverDatum.ofRoots hi.levi hj split).IsPartition (CoverDatum.ofRootSet split stable)
    (CoverDatum.ofRoots hi.ambient maximal split) union
  orbits : CoverDatum F K A ↥(leviOrbitSet K i hj)
  weights : CoverDatum F K A ↥(rootFinset K (z ≫ i))
  weight_labels : IsLeviWeightDatum i z q weights
  π : AdmissibleSet.Reduction (CoverDatum.ofRootSet split stable).toAdmissibleSet
    orbits.toAdmissibleSet
  r : AdmissibleSet.Reduction orbits.toAdmissibleSet weights.toAdmissibleSet
  first : IsLeviOrbitReduction i hj q (CoverDatum.ofRootSet split stable) orbits π
  restrict : ∀ α, (r (π α)).val = characterLattice.baseChangePullback F K t α.val
  second : orbits.IsReduction weights (𝟙 A) r
  composite : (CoverDatum.ofRootSet split stable).IsReduction weights (leviTorusMap j q) (r.comp π)

/-- Extension of all five labelled sets with both reduction squares and the
partition square commuting. The actual central weights extend as well. -/
def LeviCoverDiagram.IsScalarExtension {E K : Type u} [Field E] [Field K] [Algebra F E]
    [Algebra F K] [Algebra E K] [IsScalarTower F E K] [Normal F E]
    {hi : IsTwistedLevi i} {hj : IsMaximalTorus j} {z : Z.toGrp ⟶ M} {q : M ⟶ A.toGrp}
    {t : Z ⟶ S} (D : LeviCoverDiagram E hi hj z q t) (H : LeviCoverDiagram K hi hj z q t) : Prop :=
  ∃ (m : ↥(rootFinset E j) ≃ ↥(rootFinset K j))
    (c : ↥(leviComplement E i j) ≃ ↥(leviComplement K i j))
    (g : ↥(rootFinset E (j ≫ i)) ≃ ↥(rootFinset K (j ≫ i)))
    (o : ↥(leviOrbitSet E i hj) ≃ ↥(leviOrbitSet K i hj))
    (b : ↥(rootFinset E (z ≫ i)) ≃ ↥(rootFinset K (z ≫ i))),
    (CoverDatum.ofRoots hi.levi hj D.split).IsScalarExtension
      (CoverDatum.ofRoots hi.levi hj H.split) m ∧
    (CoverDatum.ofRootSet D.split D.stable).IsScalarExtension
      (CoverDatum.ofRootSet H.split H.stable) c ∧
    (CoverDatum.ofRoots hi.ambient D.maximal D.split).IsScalarExtension
      (CoverDatum.ofRoots hi.ambient H.maximal H.split) g ∧
    D.orbits.IsScalarExtension H.orbits o ∧ D.weights.IsScalarExtension H.weights b ∧
    (∀ x, g (D.union x) = H.union (Equiv.sumCongr m c x)) ∧
    (∀ α, o (D.π α) = H.π (c α)) ∧ (∀ O, b (D.r O) = H.r (o O)) ∧
    ∀ β, (b β).val = characterExtension F E K Z β.val ∧
      leviWeightMultiplicity K (z ≫ i) (b β).val = leviWeightMultiplicity E (z ≫ i) β.val

end

/-- One finite Galois splitting field suffices for the whole diagram. Every
finite Galois subextension splitting the maximal torus gives the same geometric data. -/
def LeviSplittingComparisonStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    (M G : GroupScheme (Spec (CommRingCat.of F))) (i : M ⟶ G) (hi : IsTwistedLevi i)
    (S : CommGroupScheme (Spec (CommRingCat.of F))) (j : S.toGrp ⟶ M) (hj : IsMaximalTorus j)
    (Z : CommGroupScheme (Spec (CommRingCat.of F))) (z : Z.toGrp ⟶ M),
    IsLargestCentralSubtorus z →
    ∀ (A : CommGroupScheme (Spec (CommRingCat.of F))) (q : M ⟶ A.toGrp),
    IsLeviAbelianization q → ∀ t : Z ⟶ S, CommGroupScheme.groupHom t ≫ j = z →
    letI := hi.levi.isAffineHom
    letI := hi.ambient.isAffineHom
    Nonempty (LeviCoverDiagram K hi hj z q t) ∧
    (∃ E : IntermediateField F K, FiniteDimensional F E ∧ IsGalois F E ∧
      IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj S).toGrp) ∧
    ∀ (E : IntermediateField F K) [FiniteDimensional F E] [IsGalois F E],
      let C := CommGroupScheme.baseChange (algebraBaseMap F E)
      IsSplitTorus (C.obj S).toGrp → IsSplitTorus (C.obj Z).toGrp ∧ IsSplitTorus (C.obj A).toGrp ∧
      Nonempty (LeviCoverDiagram E hi hj z q t) ∧
      ∀ (D : LeviCoverDiagram E hi hj z q t) (H : LeviCoverDiagram K hi hj z q t),
        D.IsScalarExtension H

end Langlands.Endoscopy.Cover
