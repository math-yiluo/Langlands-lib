import Langlands.GroupScheme.Dynamic.LeviAdjointDeterminantReciprocityReduction
import Langlands.GroupScheme.Lie.WeightFibreCharacter
import Langlands.GroupScheme.Rational.CrossTorusLieTransport
import Langlands.GroupScheme.Rational.WallCharacterSum
import Langlands.GroupScheme.Reductive.DominantMultipleCoefficients
import Langlands.Geometry.Building.RootDatumValuation
import Langlands.BruhatTits.Cartan.RelativeWeylChamber

/-! # Invariance and strict sign of the wall character -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic.WallDeterminant
open GroupScheme GroupScheme.RealTorusSpace

universe u

variable {F : Type u} [Field F] {H M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom H.X.hom] {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {s : S.toGrp ⟶ H} {t : S.toGrp ⟶ M} {ξ : cocharacterLattice S}

/-- Pullback preserves the positive weight sum if the automorphism
preserves the cocharacter and transports the torus action. -/
theorem positiveWeight_fixed (σ : S ≅ S) (eH : H ≅ H)
    (hs : s ≫ eH.hom = CommGroupScheme.groupHom σ.hom ≫ s)
    (hξ : cocharacterLattice.congr σ ξ = ξ) :
    characterRestrict (CommGroupScheme.groupHom σ.hom) (positiveWeightCharacter s ξ) =
      positiveWeightCharacter s ξ := by
  let E := rationalCharacters.equivCharacterLattice S
  have hc (α : characterLattice S) :
      characterRestrict (CommGroupScheme.groupHom σ.hom)
        (E.symm (characterLattice.congr σ α)) = E.symm α := by
    change E.symm (σ.hom ≫ σ.inv ≫ α) = _
    rw [Iso.hom_inv_id_assoc]
  have hi : Function.Injective (characterRestrict (CommGroupScheme.groupHom σ.hom)) := by
    apply Function.LeftInverse.injective
      (g := characterRestrict (CommGroupScheme.groupHom σ.inv))
    intro χ
    change E.symm (σ.inv ≫ σ.hom ≫ E χ) = χ
    rw [Iso.inv_hom_id_assoc, E.symm_apply_apply]
  unfold positiveWeightCharacter
  rw [AddMonoidHom.map_finsum_of_injective _ hi,
    ← finsum_comp_equiv (characterLattice.congr σ).toEquiv]
  apply finsum_congr
  intro α
  have hp := latticePairing_congr σ α ξ
  rw [hξ] at hp
  have hd : Module.finrank F (weightSpace s α) =
      Module.finrank F (weightSpace s (characterLattice.congr σ α)) :=
    (weightSpaceTransportEquiv σ eH hs α).finrank_eq
  have he : (characterLattice.congr σ).toEquiv α = characterLattice.congr σ α := rfl
  rw [he, hp, ← hd, map_nsmul, hc α]

/-- An inner correction may be used to stabilize the torus without changing
the fixedness criterion on rational characters of the smaller Levi. -/
theorem fixed (hM : IsConnectedReductive M) (ht : IsMaximalSplitTorus t)
    (θ : M ≅ M) (n : rationalPoints M) (σ : S ≅ S) (eH : H ≅ H)
    (hs : s ≫ eH.hom = CommGroupScheme.groupHom σ.hom ≫ s)
    (ht' : t ≫ θ.hom ≫ (M.innerIso n).hom = CommGroupScheme.groupHom σ.hom ≫ t)
    (hξ : cocharacterLattice.congr σ ξ = ξ)
    {χ : rationalCharacters M} (hχ : characterRestrict t χ = positiveWeightCharacter s (-ξ)) :
    characterRestrict θ.hom χ = χ := by
  have hi : characterRestrict (M.innerIso n).hom χ = χ := by
    apply Additive.toMul.injective
    exact DominantMultiple.innerIso_hom_comp_character n χ
  apply WallCharacterSum.characterRestrict_injective hM ht
  calc
    characterRestrict t (characterRestrict θ.hom χ) =
        characterRestrict (t ≫ θ.hom ≫ (M.innerIso n).hom) χ := by
      rw [characterRestrict_comp, characterRestrict_comp, AddMonoidHom.comp_apply,
        AddMonoidHom.comp_apply, hi]
    _ = characterRestrict t χ := by
      rw [ht', characterRestrict_comp, AddMonoidHom.comp_apply, hχ]
      exact positiveWeight_fixed σ eH hs (by rw [map_neg, hξ])

/-- Evaluation at an apartment vector as an additive map in the character. -/
def evalHom (v : V S) : characterLattice S →+ ℝ :=
  BruhatTits.Cartan.evalAt S v

variable [LocallyOfFiniteType H.X.hom]

/-- The determinant has strictly negative evaluation on a direction where all
its contributing roots are nonpositive and at least one is negative. -/
theorem eval_neg (hS : IsSplitTorus S.toGrp) (v : V S)
    (hle : ∀ α ∈ relativeRoots s, latticePairing S α ξ < 0 → eval S α v ≤ 0)
    (hlt : ∃ α ∈ relativeRoots s, latticePairing S α ξ < 0 ∧ eval S α v < 0) :
    eval S (rationalCharacters.equivCharacterLattice S (positiveWeightCharacter s (-ξ))) v < 0 := by
  classical
  let A := (finite_weightSpace_ne_bot hS s).toFinset
  let d := fun α : characterLattice S =>
    if 0 < latticePairing S α (-ξ) then Module.finrank F (weightSpace s α) else 0
  have hsum : rationalCharacters.equivCharacterLattice S (positiveWeightCharacter s (-ξ)) =
      ∑ α ∈ A, d α • α := by
    rw [positiveWeightCharacter, AddEquiv.map_finsum]
    simp only [map_nsmul, AddEquiv.apply_symm_apply]
    apply finsum_eq_sum_of_support_subset
    intro α h
    by_contra hn
    have he : weightSpace s α = ⊥ := by simpa [A] using hn
    have hd : Module.finrank F (weightSpace s α) = 0 := by rw [he]; simp
    exact h (by simp [hd])
  rw [hsum]
  change evalHom v _ < 0
  rw [map_sum]
  apply Finset.sum_neg'
  · intro α hα
    rw [map_nsmul, nsmul_eq_mul]
    by_cases h : 0 < latticePairing S α (-ξ)
    · have hr : α ∈ relativeRoots s := by
        refine ⟨?_, by simpa [A] using hα⟩
        rintro rfl
        simp at h
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hle α hr (by simpa using h))
    · simp only [d, ite_eq_right h, Nat.cast_zero, zero_mul, le_refl]
  · obtain ⟨α, hα, hneg, he⟩ := hlt
    have hn := (mem_relativeRoots.mp hα).2
    refine ⟨α, (finite_weightSpace_ne_bot hS s).mem_toFinset.mpr hn, ?_⟩
    rw [map_nsmul, nsmul_eq_mul]
    apply mul_neg_of_pos_of_neg _ he
    have hp : 0 < latticePairing S α (-ξ) := by simpa using hneg
    unfold d
    rw [ite_eq_left hp, Nat.cast_pos]
    exact Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hn)

end Langlands.Stabilization.Local.WeightedPadic.WallDeterminant
