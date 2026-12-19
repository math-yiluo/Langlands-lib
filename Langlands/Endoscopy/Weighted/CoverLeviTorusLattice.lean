import Langlands.GroupScheme.Torus.CharacterMapHom
import Langlands.GroupScheme.Rational.StandardCocharacterFiniteness
import Langlands.GroupScheme.Reductive.RankOneRootReducednessAssembly
import Langlands.GroupScheme.Rational.NormalizerParabolicPoints

/-!
# Inverting a homomorphism of split tori up to a multiple
-/

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace Langlands.GroupScheme

variable {k : Type u} [Field k] {T T' : CommGroupScheme (Spec (CommRingCat.of k))}

/-- The character lattice of a split torus is torsion free. -/
theorem IsSplitTorus.eq_zero_of_nsmul_eq_zero (hT : IsSplitTorus T.toGrp)
    {n : ℕ} (hn : 0 < n) {ψ : characterLattice T} (h : n • ψ = 0) : ψ = 0 := by
  by_contra hψ
  obtain ⟨ν, hν⟩ := hT.exists_latticePairing_pos hψ
  have h0 : latticePairing T (n • ψ) ν = 0 := by rw [h, map_zero, LinearMap.zero_apply]
  rw [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul] at h0
  have : (0 : ℤ) < (n : ℤ) * latticePairing T ψ ν := mul_pos (by exact_mod_cast hn) hν
  omega

/-- The cocharacter lattice of a split torus is torsion free. -/
theorem IsSplitTorus.cocharacter_eq_zero_of_nsmul_eq_zero (hT : IsSplitTorus T.toGrp)
    {n : ℕ} (hn : 0 < n) {ν : cocharacterLattice T} (h : n • ν = 0) : ν = 0 := by
  refine hT.cocharacter_eq_zero fun α => ?_
  have h0 : latticePairing T α (n • ν) = 0 := by rw [h, map_zero]
  rw [map_nsmul, nsmul_eq_mul] at h0
  exact (mul_eq_zero.1 h0).resolve_left (by exact_mod_cast hn.ne')

/-- A homomorphism `g : T ⟶ T'` of split tori such that restriction of characters along `g` is
injective, and every character of `T` has a positive multiple restricted from `T'`, has an
inverse up to a positive multiple: `g' ≫ g = e • 𝟙`. -/
theorem IsSplitTorus.exists_comp_eq_nsmul_of_characters (hT : IsSplitTorus T.toGrp)
    (hT' : IsSplitTorus T'.toGrp) (g : T ⟶ T')
    (hinj : ∀ χ χ' : characterLattice T', g ≫ χ = g ≫ χ' → χ = χ')
    (hfin : ∀ ψ : characterLattice T, ∃ n : ℕ, 0 < n ∧
      ∃ χ : characterLattice T', g ≫ χ = n • ψ) :
    ∃ (e : ℕ) (g' : T' ⟶ T), 0 < e ∧ g' ≫ g = e • 𝟙 T' := by
  classical
  have := hT.finite_characterLattice
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule ℤ (characterLattice T)).FG)
  choose n hn χ hχ using hfin
  have he : 0 < ∏ ψ ∈ s, n ψ := Finset.prod_pos fun ψ _ => hn ψ
  have hmem : ∀ ψ : characterLattice T, ∃ χ' : characterLattice T',
      g ≫ χ' = (∏ ψ ∈ s, n ψ) • ψ := by
    intro ψ
    have hψ : ψ ∈ Submodule.span ℤ (s : Set (characterLattice T)) := by
      rw [hs]
      exact Submodule.mem_top
    induction hψ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem n hx
      refine ⟨m • χ x, ?_⟩
      rw [Preadditive.comp_nsmul, hχ, smul_smul, hm, mul_comm]
    | zero => exact ⟨0, by rw [Limits.comp_zero, smul_zero]⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [Preadditive.comp_add, ha, hb, smul_add]⟩
    | smul c x _ hx =>
      obtain ⟨a, ha⟩ := hx
      exact ⟨c • a, by rw [Preadditive.comp_zsmul, ha, smul_comm]⟩
  choose F hF using hmem
  let F' : characterLattice T →+ characterLattice T' :=
    { toFun := F
      map_zero' := hinj _ _ (by rw [hF, smul_zero, Limits.comp_zero])
      map_add' := fun x y => hinj _ _ (by rw [hF, Preadditive.comp_add, hF, hF, smul_add]) }
  refine ⟨∏ ψ ∈ s, n ψ, hT.homOfCharacterMap F', he,
    hT'.hom_ext_of_characters fun χ' => ?_⟩
  rw [Category.assoc, hT.homOfCharacterMap_comp]
  change F (g ≫ χ') = ((∏ ψ ∈ s, n ψ) • 𝟙 T') ≫ χ'
  apply hinj
  rw [hF, Preadditive.nsmul_comp, Category.id_comp, Preadditive.comp_nsmul]

/-- Every element of an additive subgroup of finite index has a positive multiple in it. -/
theorem exists_nsmul_mem_of_finiteIndex {M : Type*} [AddCommGroup M] (H : AddSubgroup M)
    [H.FiniteIndex] (x : M) : ∃ n : ℕ, 0 < n ∧ n • x ∈ H :=
  ⟨H.index, Nat.pos_of_ne_zero H.index_ne_zero_of_finite, H.nsmul_index_mem x⟩

end Langlands.GroupScheme
