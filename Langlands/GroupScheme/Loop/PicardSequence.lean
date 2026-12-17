import Langlands.GroupScheme.Loop.ModelDimension

/-! # Exactness and dimension for a map between integral models -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop

open FppfTorsor

variable {K : Type u} [Field K]
  {J H N : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))}
  [IsCommMonObj J.X] [IsCommMonObj H.X] [IsCommMonObj N.X]
  [IsAffineHom J.X.hom] [IsAffineHom H.X.hom] [IsAffineHom N.X.hom]
  [Smooth J.X.hom] [Smooth H.X.hom] [Smooth N.X.hom]
  (f : J ⟶ H)

local notation "κ" => CommRingCat.of K
local notation "η" => Spec.algebraMap (PowerSeries K) (LaurentSeries K)
local notation "P" => Picard.functorOfTwists (k := κ) twistedTorsorStatement

/-- An affine kernel of dimension `r`, exactness on affine tests with
faithfully flat local lifts, and the integral quotient on geometric points. -/
def HasPicardSequence (r : ℕ) : Prop :=
  ∃ (hf : IsIso ((baseChange η).map f)) (D : PicardKernelModel f),
    topologicalKrullDim D.group.X.left = (↑(↑r : ℕ∞) : WithBot ℕ∞) ∧
    (∀ A : CommAlgCat.{u} K, Function.Injective (D.incl A) ∧
      (D.incl A).range = (picardMap f A).ker ∧
      (∀ x : (P H).obj A, ∃ (B : CommAlgCat.{u} K) (i : A ⟶ B),
        i.hom.toRingHom.FaithfullyFlat ∧ (P H).map i x ∈ Set.range (picardMap f B)) ∧
      ∀ x ∈ (picardMap f A).ker, ∃ (B : CommAlgCat.{u} K) (i : A ⟶ B),
        i.hom.toRingHom.FaithfullyFlat ∧ (P J).map i x ∈ (picardBoundary f hf B).range) ∧
    ∀ (L : Type u) [Field L] [Algebra K L] [IsAlgClosed L],
      let A := CommAlgCat.of K L
      Function.Surjective (picardMap f A) ∧
      ∀ y : (positive (k := κ) H).obj A,
        D.incl A (D.geometricEquiv hf L (QuotientGroup.mk y)) = picardBoundary f hf A y

/-- Deduce the exact sequence and kernel dimension by comparing both
Picard groups with a common zero-dimensional target. -/
theorem hasPicardSequence_of_dim [IsAlgClosed K]
    (hl : LocalRepresentativeStatement.{u}) (hk : PicardKernelStatement.{u})
    (g : H ⟶ N) (hf : IsIso ((baseChange η).map f)) (hg : IsIso ((baseChange η).map g))
    (V : IndSchemePresentation (k := κ) (grassmannian J))
    (Q : IndSchemePresentation (k := κ) (grassmannian H))
    (U : IndSchemePresentation (k := κ) (grassmannian N)) (ht : U.FiniteType) (hd : U.dim ≤ 0)
    (n r : ℕ) (hV : V.dim = (↑(↑(n + r) : ℕ∞) : WithBot ℕ∞))
    (hQ : Q.dim = (↑(↑n : ℕ∞) : WithBot ℕ∞)) : HasPicardSequence f r := by
  obtain ⟨D, hD⟩ := PicardKernelModel.exists_of_kernel hf hk
  rw [lieColength_of_dim hk f g hf hg V Q U ht hd n r hV hQ] at hD
  exact ⟨hf, D, hD, fun A => ⟨D.incl_injective A, D.exact A,
    picardMap_locally_surjective f hf A hl, picardBoundary_locally_exact f hf A hl⟩,
    fun L _ _ _ => ⟨picardMap_surjective f hf L, D.geometricEquiv_mk hf L⟩⟩

end Langlands.GroupScheme.Loop
