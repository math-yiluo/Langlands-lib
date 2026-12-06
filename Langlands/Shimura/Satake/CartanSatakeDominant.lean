import Langlands.Shimura.Satake.CartanSatake

/-! # The dominant coefficients of a Cartan Satake transform -/

noncomputable section

open scoped Classical

set_option autoImplicit false

namespace Langlands.Shimura.SatakeAlgebra.CartanDatum

open LevelHecke

variable {G Λ : Type*} [Group G] [AddCommGroup Λ] {K B : Subgroup G}
variable {ν : IwasawaValuation K B Λ} (C : CartanDatum ν)
variable (Ω : Type*) [Field Ω]

/-- The unnormalized Satake coefficients restricted to the dominant elements. -/
def dominantCoefficients : LevelHeckeAlgebra Ω K →ₗ[Ω] C.D →₀ Ω where
  toFun f := Finsupp.subtypeDomain (· ∈ C.D) (ν.satake Ω f).coeff
  map_add' f g := by rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.subtypeDomain_add]
  map_smul' z f := by
    rw [map_smul, AddMonoidAlgebra.coeff_smul]
    exact Finsupp.ext fun _ => rfl

theorem dominantCoefficients_apply (f : LevelHeckeAlgebra Ω K) (μ : C.D) :
    C.dominantCoefficients Ω f μ = (ν.satake Ω f).coeff μ := rfl

/-- Every finitely supported family of dominant coefficients is attained in characteristic
zero. The characteristic functions of Cartan double cosets have triangular coefficients
with nonzero diagonal. -/
theorem dominantCoefficients_surjective [CharZero Ω] :
    Function.Surjective (C.dominantCoefficients Ω) := by
  let T := C.dominantCoefficients Ω
  let lower (μ : Λ) := (C.finite_le μ).toFinset
  have mem_lower (a b : Λ) : a ∈ lower b ↔ a ∈ C.D ∧ C.le a b :=
    Set.Finite.mem_toFinset _
  have card_lower_lt {a b : C.D} (hle : C.le a b) (hne : a ≠ b) :
      (lower a).card < (lower b).card := by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro l hl
      obtain ⟨hlD, hla⟩ := (mem_lower l a).mp hl
      exact (mem_lower l b).mpr ⟨hlD, C.le_trans _ _ _ hla hle⟩
    · intro heq
      have hb := (mem_lower b b).mpr ⟨b.property, C.le_refl _⟩
      rw [← heq] at hb
      exact hne (Subtype.ext (C.le_antisymm _ _ hle ((mem_lower b a).mp hb).2))
  have mem_range_of_single (f : C.D →₀ Ω)
      (hf : ∀ a ∈ f.support, Finsupp.single a 1 ∈ T.range) : f ∈ T.range := by
    rw [← Finsupp.sum_single f, Finsupp.sum]
    apply Submodule.sum_mem
    intro a ha
    simpa only [Finsupp.smul_single, smul_eq_mul, mul_one] using
      T.range.smul_mem (f a) (hf a ha)
  have single_mem_range (μ : C.D) : Finsupp.single μ 1 ∈ T.range := by
    induction μ using (measure fun a : C.D => (lower a).card).wf.induction with
    | h μ ih =>
      let t := C.t μ
      have hfin := C.finite_cosets μ μ.property
      let P := T (doubleCosetElement Ω K t hfin)
      have hP : P ∈ T.range := ⟨_, rfl⟩
      have hdiag : P μ ≠ 0 := by
        change (ν.satake Ω (doubleCosetElement Ω K t hfin)).coeff μ ≠ 0
        rw [← C.val_t μ μ.property]
        exact ν.satake_doubleCosetElement_coeff_self_ne_zero Ω t hfin
      have herase : P.erase μ ∈ T.range := by
        apply mem_range_of_single
        intro a ha
        rw [Finsupp.support_erase, Finset.mem_erase, Finsupp.mem_support_iff] at ha
        obtain ⟨q, hq, hval⟩ := ν.exists_of_satake_doubleCosetElement_coeff_ne_zero Ω t hfin ha.2
        have hle : C.le a μ := hval ▸ C.le_of_mem μ μ.property q hq
        exact ih a (card_lower_lt hle ha.1)
      have hsub : P - P.erase μ = Finsupp.single μ (P μ) := by
        ext a
        by_cases ha : a = μ
        · subst a
          simp
        · simp [Finsupp.erase_ne ha, ha]
      have hs := T.range.sub_mem hP herase
      rw [hsub] at hs
      simpa only [Finsupp.smul_single, smul_eq_mul, inv_mul_cancel₀ hdiag] using
        T.range.smul_mem (P μ)⁻¹ hs
  exact fun f => mem_range_of_single f fun a _ => single_mem_range a

end Langlands.Shimura.SatakeAlgebra.CartanDatum
