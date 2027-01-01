import Langlands.Endoscopy.Cover.Levi.RootPartition
import Langlands.Endoscopy.EllipticSL2.SchemeProof
import Langlands.GroupScheme.Torus.WeilRestrictionNormOneCharacters
import Langlands.GroupScheme.Torus.ConnectedReductive
import Langlands.GroupScheme.Reductive.SpecialLinear

/-! # The signed roots for the elliptic torus of SL₂ -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover.QuadraticLevi
open EllipticSL2 TransferFactor

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] [CharZero F] (d : F) [Fact (¬ IsSquare d)]

/-- The character given by the identity embedding on the Weil restriction,
restricted to the norm-one subgroup. -/
def primitive : splitCharacters F (Extension d) (schemeTorus d) :=
  WeilGm.normOneEmbeddingCharacterRestriction F (Extension d) (Extension d)
    (Normal.splits inferInstance) (Pi.single (AlgHom.id F (Extension d)) 1)

local instance slAffine (k : Type u) [Field k] :
    IsAffineHom (SpecialLinear.groupScheme (Fin 2) (CommRingCat.of k)).X.hom :=
  (SpecialLinear.isConnectedReductive k (Fin 2) 0).isAffineHom

local instance torusAffine : IsAffineHom (schemeTorus d).toGrp.X.hom :=
  (scheme F d).2.2.1.1.isConnectedReductive_of_fieldSplitting.isAffineHom

/-- The actual root indices for the elliptic inclusion of the norm-one torus. -/
abbrev Root := ↥(rootFinset (T := schemeTorus d) (Extension d) (schemeEmbed d))

/-- The signed datum on the elliptic torus obtained from the absolute roots of SL₂. -/
def datum : CoverDatum F (Extension d) (schemeTorus d) (Root d) :=
  CoverDatum.ofRoots (SpecialLinear.isConnectedReductive F (Fin 2) 0)
    (scheme F d).2.2.1 (by
      let τ := AlgHom.id F (Extension d)
      exact ⟨{σ : Extension d →ₐ[F] Extension d // σ ≠ τ}, inferInstance,
        ⟨WeilGm.normOneSeparableEmbeddingIso F (Extension d) (Extension d)
          (Normal.splits inferInstance) τ⟩⟩)

/-- With the identity embedding as primitive character, the complementary roots
are a single symmetric pair. Every orbit under the Weyl group of the Levi is a
singleton, so its label is already the sum over that orbit. -/
def SignedRootsStatement : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (a : k) [Fact (¬ IsSquare a)],
    let E := Extension a
    let S := schemeTorus a
    let U := (CommGroupScheme.baseChange (algebraBaseMap k E)).obj S
    let R := rootFinset (T := S) E (schemeEmbed a)
    let D := datum a
    leviComplement (S := S) E (schemeEmbed a) (𝟙 S.toGrp) = R ∧
      (∀ χ ∈ R, Set.range (fun w : weylImage (T := U) (𝟙 U.toGrp) => w.val χ) = {χ}) ∧
      (∃ c : splitCharacters k E S ≃+ ℤ, c (primitive a) = 1 ∧
        ∀ χ, χ ∈ R ↔ c χ = 2 ∨ c χ = -2) ∧
      (∃ σ : E ≃ₐ[k] E, σ ≠ 1) ∧
      (∀ σ : E ≃ₐ[k] E, σ ≠ 1 →
        (∀ χ, characterLattice.galoisRepresentation k E S σ χ = -χ) ∧
        ∀ r, D.act σ r = D.neg r) ∧
      (∀ r : Root a, D.label r = r.val ∧ D.Symmetric r) ∧
      ∃ r : Root a, ∀ s : Root a, s = r ∨ s = D.neg r

end Langlands.Endoscopy.Cover.QuadraticLevi
