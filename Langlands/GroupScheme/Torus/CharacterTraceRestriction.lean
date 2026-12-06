import Langlands.GroupScheme.Torus.GaloisInvariantLatticesProof
import Langlands.GroupScheme.Torus.SplitPartCharacterTrace
import Langlands.GroupScheme.Torus.SplitLatticeBaseChange
import Langlands.GroupScheme.Rational.CharacterBaseChange
import Langlands.GroupScheme.Torus.GaloisCharacterFunctor

/-! # Restriction of a descended character orbit sum -/

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.GroupScheme.characterLattice

variable {k E : Type u} [Field k] [Field E] [Algebra k E] [IsGalois k E]
  [Fintype (E ≃ₐ[k] E)]
  {S T : CommGroupScheme (Spec (CommRingCat.of k))} [IsAffineHom T.X.hom]

local notation "b" => algebraBaseMap k E
local notation "BC" => CommGroupScheme.baseChange b

/-- The orbit sum of a character whose restriction is defined over the ground field descends.
Its descended restriction is the original restriction multiplied by the number of automorphisms. -/
theorem exists_orbitSum_restrict (s : S ⟶ T) (hS : IsSplitTorus S.toGrp)
    (χ : characterLattice ((BC).obj T)) (a : characterLattice S)
    (hχ : (BC).map s ≫ χ = baseChange b S a) :
    ∃ c : characterLattice T, baseChange b T c = CharacterAveraging.galoisOrbitSum k E T χ ∧
      s ≫ c = Fintype.card (E ≃ₐ[k] E) • a := by
  obtain ⟨c, hc⟩ := (galoisInvariantLattices k E T).1.2
    ⟨CharacterAveraging.galoisOrbitSum k E T χ, CharacterAveraging.galoisOrbitSum_fixed k E T χ⟩
  have hc' : baseChange b T c = CharacterAveraging.galoisOrbitSum k E T χ :=
    congrArg Subtype.val hc
  refine ⟨c, hc', (hS.characterLattice_baseChange_bijective b S).injective ?_⟩
  rw [baseChange_precomp, hc']
  have hσ (σ : E ≃ₐ[k] E) :
      (BC).map s ≫ galoisRepresentation k E T σ χ = baseChange b S a := by
    rw [← galoisRepresentation_naturality, hχ, galoisRepresentation_baseChange]
  simp only [CharacterAveraging.galoisOrbitSum, CocharacterAveraging.orbitSum,
    Preadditive.comp_sum, hσ, Finset.sum_const, Finset.card_univ, map_nsmul]

end Langlands.GroupScheme.characterLattice
