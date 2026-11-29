import Langlands.GroupScheme.Rational.TorusAnisotropicKernel
import Langlands.GroupScheme.Torus.GaloisInvariantLatticesProof
import Langlands.GroupScheme.Torus.CharacterIsomorphism
import Langlands.GroupScheme.Absolute.CocharacterAveraging
import Langlands.GroupScheme.Absolute.RegularPerturbation
import Langlands.GroupScheme.Descent.ClosedSubgroups

/-! # Galois action on the lattices of an anisotropic quadratic torus

The quadratic involution negates characters and cocharacters. Their composites are
therefore invariant and descend to endomorphisms of the torus over the ground field.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme.QuadraticAnisotropicToralKernel

set_option backward.isDefEq.respectTransparency false

/-! ### The Galois group of a quadratic extension -/

section Quadratic

variable {F L : Type u} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]

/-- In a Galois extension of degree `2` two automorphisms different from the identity are
equal. -/
theorem galois_eq_of_ne_one (hL : Module.finrank F L = 2) {σ τ : L ≃ₐ[F] L} (hσ : σ ≠ 1)
    (hτ : τ ≠ 1) : σ = τ := by
  classical
  by_contra hστ
  have hcard : Fintype.card (L ≃ₐ[F] L) = 2 :=
    Nat.card_eq_fintype_card.symm.trans ((IsGalois.card_aut_eq_finrank F L).trans hL)
  have h3 : ({1, σ, τ} : Finset (L ≃ₐ[F] L)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hστ]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hσ h.symm, fun h => hτ h.symm⟩
  have hle := Finset.card_le_univ ({1, σ, τ} : Finset (L ≃ₐ[F] L))
  omega

/-- In a Galois extension of degree `2` every automorphism is an involution. -/
theorem galois_mul_self (hL : Module.finrank F L = 2) (σ : L ≃ₐ[F] L) : σ * σ = 1 := by
  by_cases hσ : σ = 1
  · rw [hσ, one_mul]
  · by_contra h
    have h' := galois_eq_of_ne_one hL h hσ
    exact hσ (mul_left_cancel (a := σ) (h'.trans (mul_one σ).symm))

end Quadratic

/-! ### The nontrivial automorphism acts as `-1` on the lattices -/

section Lattices

variable {F L : Type u} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
  (T : CommGroupScheme (Spec (CommRingCat.of F)))

/-- For an anisotropic torus split by a quadratic Galois extension, the nontrivial automorphism
acts on characters as `-1`: `χ + σ(χ)` is invariant, hence comes from a character over `F`,
which vanishes by anisotropy. -/
theorem character_galois_eq_neg (hL : Module.finrank F L = 2) (hT : IsTorus T.toGrp)
    (hTa : IsAnisotropic T.toGrp) {σ : L ≃ₐ[F] L} (hσ : σ ≠ 1)
    (χ : characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T)) :
    characterLattice.galoisRepresentation F L T σ χ = -χ := by
  have : IsAffine T.X.left := SplittingAssembly.isAffine_of_isTorus T.toGrp hT
  have : IsAffineHom T.X.hom := inferInstance
  let ρ := characterLattice.galoisRepresentation F L T
  have hinv : χ + ρ σ χ ∈ ρ.invariants := by
    intro τ
    by_cases hτ : τ = 1
    · rw [hτ, map_one]
      rfl
    · rw [← galois_eq_of_ne_one hL hσ hτ, map_add]
      change ρ σ χ + (ρ σ * ρ σ) χ = χ + ρ σ χ
      rw [← map_mul, galois_mul_self hL, map_one]
      exact add_comm _ _
  obtain ⟨ψ, hψ⟩ := (galoisInvariantLattices F L T).1.2 ⟨χ + ρ σ χ, hinv⟩
  have hψ0 : ψ = 0 := TorusAnisotropicPart.hom_eq_zero_of_isAnisotropic F hT hTa isSplitTorus_gm ψ
  have hsum : χ + ρ σ χ = 0 := by
    have h := congrArg Subtype.val hψ
    rw [characterLattice.coe_baseChangeToInvariants, hψ0, map_zero] at h
    exact h.symm
  exact eq_neg_of_add_eq_zero_right hsum

/-- The nontrivial automorphism acts on cocharacters as `-1`, by the perfect pairing. -/
theorem cocharacter_galois_eq_neg (hL : Module.finrank F L = 2) (hT : IsTorus T.toGrp)
    (hTa : IsAnisotropic T.toGrp)
    (hTL : IsSplitTorus ((GroupScheme.baseChange (algebraBaseMap F L)).obj T.toGrp))
    {σ : L ≃ₐ[F] L} (hσ : σ ≠ 1)
    (ν : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T)) :
    cocharacterLattice.galoisRepresentation F L T σ ν = -ν := by
  have hTL' : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T).toGrp := hTL
  apply hTL'.isPerfPair_latticePairing.bijective_right.injective
  ext χ
  change latticePairing _ χ (cocharacterLattice.galoisRepresentation F L T σ ν) =
    latticePairing _ χ (-ν)
  have hσ' : σ⁻¹ ≠ 1 := inv_ne_one.mpr hσ
  rw [latticePairing_galoisRepresentation_right, character_galois_eq_neg T hL hT hTa hσ',
    map_neg, map_neg, LinearMap.neg_apply]

omit [FiniteDimensional F L] [IsGalois F L] in
/-- The Galois action on characters, written with the canonical descent isomorphism. -/
theorem groupHom_galois_character (σ : L ≃ₐ[F] L)
    (χ : characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T)) :
    CommGroupScheme.groupHom (characterLattice.galoisRepresentation F L T σ χ) =
      (descentBaseChangeIso (algebraBaseMap F L) (galoisBaseMap F L σ)
          (galoisBaseMap_over F L σ) T.toGrp).inv ≫
        (GroupScheme.baseChange (galoisBaseMap F L σ)).map (CommGroupScheme.groupHom χ) ≫
          (Gm.baseChangeIso (galoisBaseMap F L σ)).hom :=
  rfl

omit [FiniteDimensional F L] [IsGalois F L] in
/-- The Galois action on cocharacters, written with the canonical descent isomorphism. -/
theorem groupHom_galois_cocharacter (σ : L ≃ₐ[F] L)
    (ν : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T)) :
    CommGroupScheme.groupHom (cocharacterLattice.galoisRepresentation F L T σ ν) =
      (Gm.baseChangeIso (galoisBaseMap F L σ)).inv ≫
        (GroupScheme.baseChange (galoisBaseMap F L σ)).map (CommGroupScheme.groupHom ν) ≫
          (descentBaseChangeIso (algebraBaseMap F L) (galoisBaseMap F L σ)
            (galoisBaseMap_over F L σ) T.toGrp).hom :=
  rfl

/-- For an anisotropic torus split by a quadratic Galois extension, every composite `χ ≫ ν` of a
character and a cocharacter of `T_L` is the base change of an endomorphism of `T`: both factors
change sign under the nontrivial automorphism, so the composite is Galois compatible and descends
by `Descent.GaloisHom.exists_hom`. -/
theorem exists_descent_character_comp_cocharacter (hL : Module.finrank F L = 2)
    (hT : IsTorus T.toGrp) (hTa : IsAnisotropic T.toGrp)
    (hTL : IsSplitTorus ((GroupScheme.baseChange (algebraBaseMap F L)).obj T.toGrp))
    (χ : characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T))
    (ν : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T)) :
    ∃ π : T ⟶ T, (CommGroupScheme.baseChange (algebraBaseMap F L)).map π = χ ≫ ν := by
  have : IsAffine T.X.left := SplittingAssembly.isAffine_of_isTorus T.toGrp hT
  have : IsAffineHom T.X.hom := inferInstance
  have : IsAffineHom T.toGrp.X.hom := inferInstance
  have hfix : ∀ σ : L ≃ₐ[F] L,
      characterLattice.galoisRepresentation F L T σ χ ≫
          cocharacterLattice.galoisRepresentation F L T σ ν = χ ≫ ν := by
    intro σ
    by_cases hσ : σ = 1
    · subst hσ
      rw [map_one, map_one]
      rfl
    · rw [character_galois_eq_neg T hL hT hTa hσ, cocharacter_galois_eq_neg T hL hT hTa hTL hσ,
        Preadditive.neg_comp_neg]
  have hcompat : ∀ σ : L ≃ₐ[F] L,
      (GroupScheme.baseChange (galoisBaseMap F L σ)).map
          (CommGroupScheme.groupHom χ ≫ CommGroupScheme.groupHom ν) ≫
        (descentBaseChangeIso (algebraBaseMap F L) (galoisBaseMap F L σ)
          (galoisBaseMap_over F L σ) T.toGrp).hom =
      (descentBaseChangeIso (algebraBaseMap F L) (galoisBaseMap F L σ)
          (galoisBaseMap_over F L σ) T.toGrp).hom ≫
        (CommGroupScheme.groupHom χ ≫ CommGroupScheme.groupHom ν) := by
    intro σ
    have h := congrArg CommGroupScheme.groupHom (hfix σ)
    change CommGroupScheme.groupHom (characterLattice.galoisRepresentation F L T σ χ) ≫
        CommGroupScheme.groupHom (cocharacterLattice.galoisRepresentation F L T σ ν) =
      CommGroupScheme.groupHom χ ≫ CommGroupScheme.groupHom ν at h
    rw [Functor.map_comp]
    conv_rhs => rw [← h, groupHom_galois_character, groupHom_galois_cocharacter]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  obtain ⟨f₀, hf₀⟩ := Descent.GaloisHom.exists_hom (k := F) (L := L)
    (CommGroupScheme.groupHom χ ≫ CommGroupScheme.groupHom ν) hcompat
  exact ⟨Additive.ofMul f₀, congrArg Additive.ofMul hf₀⟩

end Lattices

end Langlands.GroupScheme.QuadraticAnisotropicToralKernel
