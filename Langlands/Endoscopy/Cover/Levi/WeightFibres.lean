import Langlands.Endoscopy.Cover.Levi.InvariantCharacters
import Langlands.Endoscopy.Cover.Levi.RootPartition

/-! # Central weights as fibres of restriction of complementary roots -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover
open TransferFactor

universe u

section
variable {F : Type u} [Field F] (K : Type u) [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Z : CommGroupScheme (Spec (CommRingCat.of F))}

local instance weightBaseChangeAffine :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

/-- The actual weight space in the Lie algebra of the ambient group over `K`. -/
abbrev leviWeightSpace (r : Z.toGrp ⟶ G) (β : splitCharacters F K Z) :=
  weightSpace (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj Z)
    ((GroupScheme.baseChange (algebraBaseMap F K)).map r) β

/-- The intrinsic multiplicity, before choosing a maximal torus. -/
def leviWeightMultiplicity (r : Z.toGrp ⟶ G) (β : splitCharacters F K Z) : ℕ :=
  Module.finrank K (leviWeightSpace K r β)

end

/-- The signed set of nonzero central weights and the common cardinalities
in Lemma 6.1.6(1), with restriction constant on Weyl orbits. -/
def LeviWeightFibresStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K]
    (M G : GroupScheme (Spec (CommRingCat.of F))) (i : M ⟶ G) (hi : IsTwistedLevi i)
    (Z : CommGroupScheme (Spec (CommRingCat.of F))) (z : Z.toGrp ⟶ M),
    IsLargestCentralSubtorus z →
    IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj Z).toGrp →
    letI := hi.levi.isAffineHom
    letI := hi.ambient.isAffineHom
    let W := rootFinset K (z ≫ i)
    let n := leviWeightMultiplicity K (z ≫ i)
    let ρ := characterLattice.galoisRepresentation F K Z
    IsGaloisRootSet ρ W ∧
    (∀ β, β ∈ W ↔ β ≠ 0 ∧ leviWeightSpace K (z ≫ i) β ≠ ⊥) ∧
    (∀ β ∈ W, 0 < n β ∧ n (-β) = n β ∧ ∀ σ, n (ρ σ β) = n β) ∧
    ∀ (S : CommGroupScheme (Spec (CommRingCat.of F))) (j : S.toGrp ⟶ M) (hj : IsMaximalTorus j),
      IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj S).toGrp →
      ∀ (t : Z ⟶ S), CommGroupScheme.groupHom t ≫ j = z →
      let res := characterLattice.baseChangePullback F K t
      (∀ α ∈ rootFinset K (j ≫ i), res α = 0 ↔ α ∈ rootFinset K j) ∧
      (∀ α ∈ leviComplement K i j, ∀ w ∈ leviWeylGroup K hj, res (w α) = res α) ∧
      (leviComplement K i j).image res = W ∧
      ∀ β ∈ W, ((leviComplement K i j).filter fun α => res α = β).card = n β

end Langlands.Endoscopy.Cover
