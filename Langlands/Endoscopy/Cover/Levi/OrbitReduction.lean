import Langlands.Endoscopy.Cover.Levi.CompatibleBase
import Langlands.Endoscopy.Cover.Levi.Reduction

/-! # The projection to complementary Weyl orbits -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover
open TransferFactor

universe u v w

section
variable {F : Type u} [Field F] (K : Type u) [Field K] [Algebra F K]
  {M G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom] [IsAffineHom G.X.hom]
  {S A : CommGroupScheme (Spec (CommRingCat.of F))}
  (i : M ⟶ G) {j : S.toGrp ⟶ M} (hj : IsMaximalTorus j)

/-- The part of the Weyl orbit of a complementary root lying in the complement. -/
def leviOrbit (α : ↥(leviComplement K i j)) : Finset ↥(leviComplement K i j) :=
  (Set.toFinite {β : ↥(leviComplement K i j) | ∃ w ∈ leviWeylGroup K hj, w α.val = β.val}).toFinset

/-- The quotient set indexed by the actual orbits, retaining coincident sums. -/
def leviOrbitSet : Finset (Finset ↥(leviComplement K i j)) :=
  (Set.range (leviOrbit K i hj)).toFinite.toFinset

variable {K}

/-- The two requirements on the first map in Fact 6.1.7. -/
def IsLeviOrbitReduction (q : M ⟶ A.toGrp)
    (C : CoverDatum F K S ↥(leviComplement K i j))
    (D : CoverDatum F K A ↥(leviOrbitSet K i hj))
    (π : AdmissibleSet.Reduction C.toAdmissibleSet D.toAdmissibleSet) : Prop :=
  (∀ α, (π α).val = leviOrbit K i hj α) ∧ C.IsReduction D (leviTorusMap j q) π

end

/-- Lemma 6.1.1(1), (2), (4) and the first signed surjection of Fact 6.1.7. -/
def LeviOrbitReductionStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K]
    (M G : GroupScheme (Spec (CommRingCat.of F))) (i : M ⟶ G) (hi : IsTwistedLevi i)
    (A : CommGroupScheme (Spec (CommRingCat.of F))) (q : M ⟶ A.toGrp),
    IsLeviAbelianization q →
    ∀ (S : CommGroupScheme (Spec (CommRingCat.of F))) (j : S.toGrp ⟶ M) (hj : IsMaximalTorus j)
      (hS : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj S).toGrp),
    letI := hi.levi.isAffineHom
    letI := hi.ambient.isAffineHom
    ∀ hC : IsGaloisRootSet (characterLattice.galoisRepresentation F K S) (leviComplement K i j),
    let C := CoverDatum.ofRootSet hS hC
    (∀ α ∈ leviComplement K i j, ∀ w ∈ leviWeylGroup K hj, w α ∈ leviComplement K i j) ∧
    ∃ D : CoverDatum F K A ↥(leviOrbitSet K i hj),
    ∃ π : AdmissibleSet.Reduction C.toAdmissibleSet D.toAdmissibleSet,
      IsLeviOrbitReduction i hj q C D π ∧
      ∀ (I : Type v) (J : Type w) [Fintype I] [Fintype J]
        (P : SplitPairing F K S I) (R : SplitPairing F K S J) [P.IsReduced] [R.IsReduced]
        (a : P.Base) (b : R.Base), IsSplitPairingOf j P → IsSplitPairingOf (j ≫ i) R →
        IsLeviCompatibleBase P R a b →
        ∃ p : D.Gauge, (∀ α, α ∈ (π.pullGauge p).pos ↔ basePositive R b α.val) ∧
          ∀ hji : IsMaximalTorus (j ≫ i),
          let L := CoverDatum.ofRoots hi.levi hj hS
          let H := CoverDatum.ofRoots hi.ambient hji hS
          ∀ (e : (↥(rootFinset K j) ⊕ ↥(leviComplement K i j)) ≃ ↥(rootFinset K (j ≫ i)))
            (l : L.Gauge) (d : H.Gauge), L.IsPartition C H e →
            IsBaseGauge L P a l → IsBaseGauge H R b d → L.IsGaugePartition C H e l (π.pullGauge p) d

end Langlands.Endoscopy.Cover
