import Langlands.Representation.Archimedean.IndexTwoSignRestrictionStatement
import Langlands.Representation.Archimedean.UnitaryIndexTwoSplitting
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! # Irreducible restriction to the kernel of a sign character -/

open scoped InnerProductSpace

namespace Langlands.Archimedean

universe u v

/-- An irreducible unitary action restricts irreducibly to the index-two kernel
exactly when it is inequivalent to its twist by the character. -/
theorem indexTwoSignRestriction : IndexTwoSignRestrictionStatement.{u, v} := by
  intro D _ V _ _ _ χ hχ R hR hunit
  constructor
  · rintro hirr ⟨e, he⟩
    have hcomm (g : χ.ker) : Commute e.toContinuousLinearMap (R g) := by
      apply ContinuousLinearMap.ext
      intro x
      change e (R g x) = R g (e x)
      rw [he, MonoidHom.mem_ker.mp g.property, Units.val_one, one_smul]
    obtain ⟨c, hc⟩ := exists_eq_scalar_of_unitary_commute (R.comp χ.ker.subtype)
      (fun g => hunit g) hirr e.toContinuousLinearMap hcomm
    have hscalar (x : V) : e x = c • x := congrArg (fun T : V →L[ℂ] V => T x) hc
    obtain ⟨g, hg, _⟩ := χ.ker.index_eq_two_iff_exists_notMem_and.mp hχ
    let : Nontrivial V := hR.1
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    have hne : R g (e x) ≠ 0 := by
      intro hz
      have hex : e x = 0 := inner_self_eq_zero.mp (by rw [← hunit g, hz, inner_zero_left])
      exact hx (e.injective (hex.trans (map_zero e).symm))
    apply hg
    apply MonoidHom.mem_ker.mpr
    apply Units.ext
    apply smul_left_injective ℂ hne
    change (χ g : ℂ) • R g (e x) = (1 : ℂ) • R g (e x)
    rw [one_smul, ← he, hscalar, hscalar, map_smul]
  · intro htwist
    refine ⟨hR.1, fun W hW hstable => ?_⟩
    by_contra! hproper
    let : CompleteSpace W := hW.completeSpace_coe
    apply htwist
    refine ⟨W.reflection.toContinuousLinearEquiv, fun g x => ?_⟩
    change W.reflection (R g x) = (χ g : ℂ) • R g (W.reflection x)
    by_cases hg : g ∈ χ.ker
    · have hproj : W.starProjection (R g x) = R g (W.starProjection x) :=
        starProjection_commutes_of_invariant (R.comp χ.ker.subtype) W hW hstable
          (fun k => hunit k) ⟨g, hg⟩ x
      rw [MonoidHom.mem_ker.mp hg, Units.val_one, one_smul, Submodule.reflection_apply,
        Submodule.reflection_apply, hproj, map_sub, map_nsmul]
    · have hsq := χ.ker.sq_mem_of_index_two hχ g
      have hsign : (χ g : ℂ) = -1 := by
        have hpow : (χ g : ℂ) ^ 2 = 1 := by
          rw [← Units.val_pow_eq_pow_val, ← map_pow, MonoidHom.mem_ker.mp hsq, Units.val_one]
        exact (sq_eq_one_iff.mp hpow).resolve_left fun h =>
          hg (MonoidHom.mem_ker.mpr (Units.ext h))
      have hmap := map_eq_orthogonal_of_index_two R χ.ker hχ hunit hR W hW hstable
        hproper.1 hproper.2 g hg
      obtain ⟨y, hy, z, hz, rfl⟩ := W.exists_add_mem_mem_orthogonal x
      have hy' : R g y ∈ Wᗮ := hmap ▸ Submodule.mem_map_of_mem hy
      have hz' : R g z ∈ W := by
        rw [← hmap] at hz
        obtain ⟨w, hw, rfl⟩ := hz
        have hw' : R (g ^ 2) w ∈ W := hstable ⟨g ^ 2, hsq⟩ w hw
        rw [pow_two, map_mul, mul_apply_eq_comp] at hw'
        exact hw'
      rw [hsign, neg_one_smul, map_add, map_add, map_add,
        Submodule.reflection_mem_subspace_eq_self hy,
        Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg hz,
        Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg hy',
        Submodule.reflection_mem_subspace_eq_self hz', map_add, map_neg, neg_add, neg_neg]

end Langlands.Archimedean
