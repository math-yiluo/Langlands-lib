import Langlands.Endoscopy.TransferFactor.MaximalTorus
import Langlands.GroupScheme.Rational.LeviCocenterRootModelStatement
import Langlands.GroupScheme.SubgroupBaseChange

/-! # Characters of the abelian quotient and Weyl invariants -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover
open TransferFactor

universe u

section
variable {F : Type u} [Field F] {M : GroupScheme (Spec (CommRingCat.of F))}
  {S A : CommGroupScheme (Spec (CommRingCat.of F))}

/-- A torus presented as the fppf quotient by the scheme-theoretic derived group. -/
def IsLeviAbelianization (q : M ⟶ A.toGrp) : Prop :=
  IsTorus A.toGrp ∧ RelativeRoot.IsFppfQuotient (derivedSubgroup M) q

/-- The actual homomorphism from a commutative subgroup to the abelian quotient. -/
abbrev leviTorusMap (j : S.toGrp ⟶ M) (q : M ⟶ A.toGrp) : S ⟶ A :=
  Additive.ofMul (j ≫ q)

/-- Image of the normalizer of the given torus in the automorphisms of its
character lattice over `K`. For a split maximal torus this is the full Weyl group. -/
abbrev leviWeylGroup (K : Type u) [Field K] [Algebra F K]
    {j : S.toGrp ⟶ M} (hj : IsMaximalTorus j) :
    Subgroup (splitCharacters F K S ≃ₗ[ℤ] splitCharacters F K S) :=
  @weylImage _ ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj S) _
    ((GroupScheme.baseChange (algebraBaseMap F K)).map j)
    (hj.2.1.baseChange (algebraBaseMap F K)).mono

end

/-- The abelian quotient exists, splits with each maximal torus, and receives
all cocharacters. Its characters pull back onto the integral Weyl invariants. -/
def LeviInvariantCharactersStatement : Prop :=
  ∀ (F : Type u) [Field F] (M : GroupScheme (Spec (CommRingCat.of F))),
    IsConnectedReductive M →
    (∃ (A : CommGroupScheme (Spec (CommRingCat.of F))) (q : M ⟶ A.toGrp),
      IsLeviAbelianization q) ∧
    ∀ (A : CommGroupScheme (Spec (CommRingCat.of F))) (q : M ⟶ A.toGrp),
      IsLeviAbelianization q →
      ∀ (S : CommGroupScheme (Spec (CommRingCat.of F))) (j : S.toGrp ⟶ M)
        (hj : IsMaximalTorus j) (K : Type u) [Field K] [Algebra F K],
        let B := CommGroupScheme.baseChange (algebraBaseMap F K)
        IsSplitTorus (B.obj S).toGrp →
        let f := leviTorusMap j q
        let pull := characterLattice.baseChangePullback F K f
        IsSplitTorus (B.obj A).toGrp ∧
        Function.Surjective (fun ν : cocharacterLattice (B.obj S) => ν ≫ B.map f) ∧
        Function.Injective pull ∧
        ∀ χ : splitCharacters F K S, χ ∈ pull.range ↔ ∀ w ∈ leviWeylGroup K hj, w χ = χ

end Langlands.Endoscopy.Cover
