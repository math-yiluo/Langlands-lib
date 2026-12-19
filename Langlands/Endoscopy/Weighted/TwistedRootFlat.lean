import Langlands.Endoscopy.Weighted.CentralizerArrangementInputs
import Langlands.GroupScheme.Rational.RootAnnihilatorCentralityProof
import Langlands.GroupScheme.Rational.CentralRootRestriction
import Langlands.GroupScheme.Rational.RootAnnihilatorRange
import Langlands.GroupScheme.Lie.Functoriality

/-!
# The real cocharacter space of a central torus of a Levi subgroup as a root flat
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GroupScheme.RealTorusSpace

universe u

/-- **A central torus of a Levi subgroup spans a root flat.** Let `a : A₀ → M` be a split torus
of a smooth connected subgroup `m : M → G` with finitely many relative roots in `G`, and
`f : A → A₀` a split torus central in `M` such that every cocharacter of `A₀` central in `M` has a
positive multiple coming from `A`. Then the real cocharacter space of `A` in that of `A₀` is the
common kernel of the relative roots of `a ≫ m` vanishing at a suitable point `h₀`. -/
theorem exists_rootFlat_eq_range {F : Type u} [Field F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
    [Smooth M.X.hom] [ConnectedSpace M.X.left]
    (m : M ⟶ G) [Mono m.hom.hom]
    {A₀ A : CommGroupScheme (Spec (CommRingCat.of F))}
    (hA₀ : IsSplitTorus A₀.toGrp) (hA : IsSplitTorus A.toGrp)
    (a : A₀.toGrp ⟶ M) (hfin : (relativeRoots (a ≫ m)).Finite) (f : A ⟶ A₀)
    (hc : IsCentral (CommGroupScheme.groupHom f ≫ a))
    (hcent : ∀ ν : cocharacterLattice A₀, IsCentral (CommGroupScheme.groupHom ν ≫ a) →
      ∃ n : ℕ, 0 < n ∧ ∃ w : cocharacterLattice A, w ≫ f = n • ν) :
    ∃ h₀ : V A₀, LinearMap.range (cocharacterMapReal f) = rootFlat (a ≫ m) h₀ := by
  classical
  set p := LinearMap.range (cocharacterMapReal f) with hp
  let Idx := {α : relativeRoots (a ≫ m) // ∃ x ∈ p, eval A₀ α.1 x ≠ 0}
  have : Finite (relativeRoots (a ≫ m)) := hfin.to_subtype
  have : Finite Idx := Subtype.finite
  obtain ⟨h₀, hh₀p, hh₀⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists p
    (fun α : Idx => eval A₀ α.1.1) (fun α => α.2)
  have hvan : ∀ α ∈ relativeRoots (a ≫ m), eval A₀ α h₀ = 0 →
      ∀ x ∈ p, eval A₀ α x = 0 := by
    intro α hα h0 x hx
    by_contra hne
    exact hh₀ ⟨⟨α, hα⟩, x, hx, hne⟩ h0
  refine ⟨h₀, le_antisymm ?_ ?_⟩
  · intro x hx
    rw [rootFlat, mem_rootAnnihilator]
    rintro α ⟨hα, h0⟩
    exact hvan α hα h0 x hx
  · let J : Set (characterLattice A₀) :=
      {χ | χ ∈ relativeRoots (a ≫ m) ∧ eval A₀ χ h₀ = 0}
    have : Finite J := (hfin.subset fun _ h => h.1).to_subtype
    change rootAnnihilator A₀ J ≤ p
    rw [rootAnnihilator_le_iff_integral]
    intro ν hν
    have hroots : ∀ β ∈ relativeRoots a, latticePairing A₀ β ν = 0 := by
      intro β hβ
      apply hν
      refine ⟨roots_subset_comp m a hβ, ?_⟩
      have hfβ : f ≫ β = 0 := root_restrict_eq_zero_of_isCentral a f hA hc hβ
      have hβp : ∀ x ∈ p, eval A₀ β x = 0 := by
        rintro _ ⟨y, rfl⟩
        induction y using TensorProduct.inductionOn with
        | tmul r w =>
          rw [cocharacterMapReal_tmul, eval_tmul]
          have : latticePairing A₀ β (w ≫ f) = 0 := by
            rw [latticePairing_apply, Category.assoc, hfβ, Limits.comp_zero, map_zero]
          rw [this, Int.cast_zero, mul_zero]
        | add y z hy hz => rw [map_add, map_add, hy, hz, add_zero]
      exact hβp h₀ hh₀p
    have hcν := rootAnnihilatorCentrality F M A₀ hA₀ a ν hroots
    obtain ⟨n, hn, w, hw⟩ := hcent ν hcν
    have hmem : n • ((1 : ℝ) ⊗ₜ[ℤ] ν) ∈ p := by
      refine ⟨(1 : ℝ) ⊗ₜ[ℤ] w, ?_⟩
      rw [cocharacterMapReal_tmul, hw]
      exact map_nsmul (TensorProduct.mk ℤ ℝ (cocharacterLattice A₀) 1) n ν
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have := p.smul_mem (n : ℝ)⁻¹ hmem
    rwa [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn', one_smul] at this

end Langlands.Endoscopy.Weighted
