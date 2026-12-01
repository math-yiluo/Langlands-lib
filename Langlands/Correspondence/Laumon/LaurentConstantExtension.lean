import Langlands.LocalFactor.Ramification.Herbrand.UnramifiedExtension
import Langlands.Correspondence.Laumon.SlopeInvariance
import Langlands.Correspondence.Laumon.CompletionSwanTransport
import Langlands.Correspondence.Laumon.EndFieldBaseChange

/-!
# Laurent series over a finite extension of the constants

For finite fields `k ⊆ k₁`, the field `k₁((t))` is a finite unramified extension of `k((t))`
through the coefficientwise map `laurentSeriesMap k k₁`.
-/

noncomputable section

universe u

open ValuativeRel

namespace Langlands.Henniart.Laumon

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

section Algebra

variable (k k₁ : Type u) [Field k] [Field k₁] [Algebra k k₁]

/-- `k₁((t))` as an algebra over `k((t))` through the coefficientwise map. -/
@[instance_reducible]
def laurentSeriesAlgebra : Algebra (LaurentSeries k) (LaurentSeries k₁) :=
  (laurentSeriesMap k k₁).toAlgebra

attribute [local instance] laurentSeriesAlgebra

theorem laurentSeriesAlgebra_algebraMap :
    algebraMap (LaurentSeries k) (LaurentSeries k₁) = laurentSeriesMap k k₁ := rfl

/-- The coefficientwise map preserves the `t`-adic valuation. -/
theorem valuation_laurentSeriesMap (x : LaurentSeries k) :
    Valued.v (laurentSeriesMap k k₁ x) = Valued.v x := by
  have key : ∀ D : WithZero (Multiplicative ℤ), D ≠ 0 →
      (Valued.v (laurentSeriesMap k k₁ x) ≤ D ↔ Valued.v x ≤ D) := by
    intro D hD
    rw [LaurentSeries.valuation_le_iff_coeff_lt_log_eq_zero (K := k₁) hD,
      LaurentSeries.valuation_le_iff_coeff_lt_log_eq_zero (K := k) hD]
    simp only [laurentSeriesMap_coeff, map_eq_zero_iff _ (algebraMap k k₁).injective]
  have hinj : Function.Injective (laurentSeriesMap k k₁) := (laurentSeriesMap k k₁).injective
  by_cases hx : x = 0
  · simp [hx]
  · have hx' : laurentSeriesMap k k₁ x ≠ 0 := (map_ne_zero_iff _ hinj).mpr hx
    apply le_antisymm
    · exact (key _ ((Valuation.ne_zero_iff _).mpr hx)).mpr le_rfl
    · exact (key _ ((Valuation.ne_zero_iff _).mpr hx')).mp le_rfl

theorem laurentSeries_valuativeExtension :
    ValuativeExtension (LaurentSeries k) (LaurentSeries k₁) where
  vle_iff_vle a b := by
    rw [Langlands.LocalField.Laurent.vle_iff, Langlands.LocalField.Laurent.vle_iff]
    change Valued.v (laurentSeriesMap k k₁ a) ≤ Valued.v (laurentSeriesMap k k₁ b) ↔ _
    rw [valuation_laurentSeriesMap, valuation_laurentSeriesMap]

/-- The constant Laurent series. -/
theorem coeff_C_mul_laurentSeriesMap (c : k₁) (y : LaurentSeries k) (n : ℤ) :
    (HahnSeries.C c * laurentSeriesMap k k₁ y).coeff n = c * algebraMap k k₁ (y.coeff n) := by
  rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, laurentSeriesMap_coeff, smul_eq_mul]

variable [FiniteDimensional k k₁]

/-- **Decomposition along a basis.** Every Laurent series over `k₁` is a combination, with
coefficients Laurent series over `k`, of the constants given by a basis of `k₁` over `k`. -/
theorem eq_sum_C_mul_laurentSeriesMap (y : LaurentSeries k₁) :
    let b := Module.finBasis k k₁
    y = ∑ i, HahnSeries.C (b i) * laurentSeriesMap k k₁ (y.map (b.coord i)) := by
  intro b
  ext n
  rw [HahnSeries.coeff_sum]
  simp only [coeff_C_mul_laurentSeriesMap, HahnSeries.map_coeff]
  conv_lhs => rw [← b.sum_repr (y.coeff n)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, mul_comm, Module.Basis.coord_apply]

theorem span_C_basis :
    Submodule.span (LaurentSeries k)
        (Set.range fun i => (HahnSeries.C (Module.finBasis k k₁ i) : LaurentSeries k₁)) = ⊤ := by
  refine eq_top_iff.mpr fun y _ => ?_
  rw [eq_sum_C_mul_laurentSeriesMap k k₁ y]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [mul_comm, ← laurentSeriesAlgebra_algebraMap, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem laurentSeries_finiteDimensional :
    FiniteDimensional (LaurentSeries k) (LaurentSeries k₁) := by
  classical
  exact ⟨⟨Finset.univ.image fun i => (HahnSeries.C (Module.finBasis k k₁ i) : LaurentSeries k₁), by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, span_C_basis]⟩⟩

end Algebra

section Unramified

variable (k k₁ : Type u) [Field k] [Fintype k] [Field k₁] [Fintype k₁] [Algebra k k₁]

attribute [local instance] laurentSeriesAlgebra

/-- The order `|k₁| - 1` of the multiplicative group of `k₁` is prime to the residue
characteristic of `k((t))`. -/
theorem natCast_card_sub_one_ne_zero :
    ((Fintype.card k₁ - 1 : ℕ) : 𝓀[LaurentSeries k]) ≠ 0 := by
  have hk : ((Fintype.card k₁ : ℕ) : k) = 0 :=
    (algebraMap k k₁).injective (by rw [map_natCast, map_zero, FiniteField.cast_card_eq_zero])
  have hK : ((Fintype.card k₁ : ℕ) : LaurentSeries k) = 0 := by
    rw [← map_natCast (HahnSeries.C (Γ := ℤ) (R := k)), hk, map_zero]
  have hO : ((Fintype.card k₁ - 1 : ℕ) : 𝒪[LaurentSeries k]) = -1 := by
    apply Subtype.ext
    rw [Nat.cast_pred Fintype.card_pos]
    push_cast
    rw [hK, zero_sub]
  rw [← map_natCast (IsLocalRing.residue 𝒪[LaurentSeries k]), hO, map_neg, map_one]
  exact neg_ne_zero.mpr one_ne_zero

/-- **`k₁((t))` is generated over `k((t))` by roots of unity of order prime to the residue
characteristic**: the constants `c ∈ k₁ˣ` satisfy `c ^ (|k₁| - 1) = 1`. -/
theorem laurentSeries_adjoin_rootsOfUnity :
    Algebra.adjoin (LaurentSeries k)
        {x : LaurentSeries k₁ | ∃ n : ℕ, (n : 𝓀[LaurentSeries k]) ≠ 0 ∧ x ^ n = 1} = ⊤ := by
  rw [eq_top_iff]
  intro y _
  have hy : y ∈ Submodule.span (LaurentSeries k)
      (Set.range fun i => (HahnSeries.C (Module.finBasis k k₁ i) : LaurentSeries k₁)) := by
    rw [span_C_basis]
    trivial
  refine Algebra.span_le_adjoin _ _ (Submodule.span_mono ?_ hy)
  rintro _ ⟨i, rfl⟩
  refine ⟨Fintype.card k₁ - 1, natCast_card_sub_one_ne_zero k k₁, ?_⟩
  rw [← map_pow, FiniteField.pow_card_sub_one_eq_one _ ((Module.finBasis k k₁).ne_zero i),
    map_one]

theorem laurentSeries_isSeparable :
    Algebra.IsSeparable (LaurentSeries k) (LaurentSeries k₁) := by
  rw [← separableClosure.eq_top_iff, eq_top_iff]
  intro y _
  have hy : y ∈ Algebra.adjoin (LaurentSeries k)
      {x : LaurentSeries k₁ | ∃ n : ℕ, (n : 𝓀[LaurentSeries k]) ≠ 0 ∧ x ^ n = 1} := by
    rw [laurentSeries_adjoin_rootsOfUnity]
    trivial
  refine Algebra.adjoin_le (S := (separableClosure (LaurentSeries k)
    (LaurentSeries k₁)).toSubalgebra) ?_ hy
  rintro x ⟨n, hn, hx⟩
  rw [SetLike.mem_coe, IntermediateField.mem_toSubalgebra, mem_separableClosure_iff]
  have hn' : (n : LaurentSeries k) ≠ 0 := by
    intro h
    apply hn
    have hO : (n : 𝒪[LaurentSeries k]) = 0 := Subtype.ext (by push_cast; exact h)
    rw [← map_natCast (IsLocalRing.residue 𝒪[LaurentSeries k]), hO, map_zero]
  have hsep : (Polynomial.X ^ n - Polynomial.C 1 : Polynomial (LaurentSeries k)).Separable :=
    Polynomial.separable_X_pow_sub_C 1 hn' one_ne_zero
  exact hsep.of_dvd (minpoly.dvd _ _ (by simp [hx]))

theorem isSepClosure_laurentSeries :
    IsSepClosure (LaurentSeries k) (SeparableClosure (LaurentSeries k₁)) :=
  haveI := laurentSeries_isSeparable k k₁
  ⟨inferInstance, Algebra.IsSeparable.trans (LaurentSeries k) (LaurentSeries k₁) _⟩

end Unramified

section Galois

variable (k k₁ : Type u) [Field k] [Fintype k] [Field k₁] [Fintype k₁] [Algebra k k₁]

attribute [local instance] laurentSeriesAlgebra

/-- A `k((t))`-isomorphism from the separable closure of `k((t))` onto that of `k₁((t))`, which
is also a separable closure of `k((t))`. -/
def laurentSepClosureEquiv :
    SeparableClosure (LaurentSeries k) ≃ₐ[LaurentSeries k]
      SeparableClosure (LaurentSeries k₁) :=
  haveI := isSepClosure_laurentSeries k k₁
  IsSepClosure.equiv _ _ _

theorem laurentSepClosureEquiv_algebraMap (x : LaurentSeries k) :
    laurentSepClosureEquiv k k₁
        (algebraMap (LaurentSeries k) (SeparableClosure (LaurentSeries k)) x) =
      algebraMap (LaurentSeries k₁) (SeparableClosure (LaurentSeries k₁))
        (laurentSeriesMap k k₁ x) := by
  rw [AlgEquiv.commutes, IsScalarTower.algebraMap_apply (LaurentSeries k) (LaurentSeries k₁)]
  rfl

/-- The Galois group of `k₁((t))` as a subgroup of that of `k((t))`: an automorphism over
`k₁((t))` is an automorphism over `k((t))`, transported along `laurentSepClosureEquiv`. -/
def laurentGaloisMap :
    (SeparableClosure (LaurentSeries k₁) ≃ₐ[LaurentSeries k₁]
        SeparableClosure (LaurentSeries k₁)) →*
      (SeparableClosure (LaurentSeries k) ≃ₐ[LaurentSeries k]
        SeparableClosure (LaurentSeries k)) :=
  (AlgEquiv.autCongr (laurentSepClosureEquiv k k₁).symm).toMonoidHom.comp
    (AlgEquiv.restrictScalarsHom (LaurentSeries k))

theorem laurentSepClosureEquiv_laurentGaloisMap
    (σ : SeparableClosure (LaurentSeries k₁) ≃ₐ[LaurentSeries k₁]
      SeparableClosure (LaurentSeries k₁))
    (x : SeparableClosure (LaurentSeries k)) :
    laurentSepClosureEquiv k k₁ (laurentGaloisMap k k₁ σ x) =
      σ (laurentSepClosureEquiv k k₁ x) := by
  simp [laurentGaloisMap]

end Galois

section Slopes

variable {R : Type*} [CommRing R] {G H : Type*} [Group G] [Group H] {V : Type*}
  [AddCommGroup V] [Module R V] (ρ : Representation R G V) (φ : H →* G) (S : Subgroup H)

private theorem fixedVectors_comp_subgroupMap :
    fixedVectors (ρ.comp φ) S = fixedVectors ρ (S.map φ) := by
  unfold fixedVectors
  have h : (ρ.comp φ).comp S.subtype = (ρ.comp (S.map φ).subtype).comp (φ.subgroupMap S) := rfl
  rw [h, invariants_comp_of_surjective _ (φ.subgroupMap_surjective S)]

private theorem coinvariantsKer_comp_subgroupMap :
    Representation.Coinvariants.ker ((ρ.comp φ).comp S.subtype) =
      Representation.Coinvariants.ker (ρ.comp (S.map φ).subtype) := by
  have h : (ρ.comp φ).comp S.subtype = (ρ.comp (S.map φ).subtype).comp (φ.subgroupMap S) := rfl
  rw [h, coinvariantsKer_comp_of_surjective _ (φ.subgroupMap_surjective S)]

open Langlands.Ramification.Local (localAbsoluteUpperRamificationGroup localWildInertia)

universe uK uΩ uK₁ uΩ₁ uV

variable {K : Type uK} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {Ω : Type uΩ} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  {K₁ : Type uK₁} [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁]
  [IsNonarchimedeanLocalField K₁] {Ω₁ : Type uΩ₁} [Field Ω₁] [Algebra K₁ Ω₁]
  [IsSepClosure K₁ Ω₁] {ℓ : ℕ} [Fact ℓ.Prime]

/-- **Slope summands under a map of Galois groups matching the ramification filtrations.** If
`φ : G_{K₁} → G_K` carries wild inertia, the groups `G_{K₁}^μ` and the right limits
`G_{K₁}^{μ+}` (`μ > 0`) onto the corresponding groups of `K`, then the slope summands of the
restriction along `φ` of a representation `A` of `G_K` are those of `A`. -/
theorem slopeSummand_restrict_of_map_eq (φ : (Ω₁ ≃ₐ[K₁] Ω₁) →* (Ω ≃ₐ[K] Ω))
    (hW : (localWildInertia K₁ Ω₁).map φ = localWildInertia K Ω)
    (hP : ∀ μ : ℝ, 0 < μ →
      (upperPlusRamificationGroup K₁ Ω₁ μ).map φ = upperPlusRamificationGroup K Ω μ)
    (hG : ∀ μ : ℝ, 0 < μ → (localAbsoluteUpperRamificationGroup K₁ Ω₁ μ).map φ =
      localAbsoluteUpperRamificationGroup K Ω μ)
    (A : FiniteRepresentation.{0, uΩ, uV} (PadicAlgCl ℓ) (Ω ≃ₐ[K] Ω)) (μ : ℝ) :
    slopeSummand (MonoidHom.id _) (A.restrict φ) μ = slopeSummand (MonoidHom.id _) A μ := by
  unfold slopeSummand
  simp only [Subgroup.comap_id]
  split_ifs with h0 hpos
  · rw [← hW]
    exact fixedVectors_comp_subgroupMap A.representation φ _
  · rw [← hP μ hpos, ← hG μ hpos]
    exact congrArg₂ (· ⊓ ·) (fixedVectors_comp_subgroupMap A.representation φ _)
      (coinvariantsKer_comp_subgroupMap A.representation φ _)
  · rfl

end Slopes

section LaurentSlopes

open Langlands.Ramification.Local

variable (k k₁ : Type u) [Field k] [Fintype k] [Field k₁] [Fintype k₁] [Algebra k k₁]

attribute [local instance] laurentSeriesAlgebra

universe uV

/-- **The slope summands at `t = 0` do not change under the extension of constants.** For a
representation `A` of `Gal(k((t))^sep/k((t)))`, the slope summands of its restriction along
`laurentGaloisMap k k₁` to `Gal(k₁((t))^sep/k₁((t)))` are those of `A`. -/
theorem slopeSummand_restrict_laurentGaloisMap {ℓ : ℕ} [Fact ℓ.Prime]
    (A : FiniteRepresentation.{0, u, uV} (PadicAlgCl ℓ)
      (SeparableClosure (LaurentSeries k) ≃ₐ[LaurentSeries k]
        SeparableClosure (LaurentSeries k)))
    (μ : ℝ) :
    slopeSummand (MonoidHom.id _) (A.restrict (laurentGaloisMap k k₁)) μ =
      slopeSummand (MonoidHom.id _) A μ := by
  have := isSepClosure_laurentSeries k k₁
  have := laurentSeries_valuativeExtension k k₁
  have := laurentSeries_finiteDimensional k k₁
  have hU := laurentSeries_adjoin_rootsOfUnity k k₁
  set e := laurentSepClosureEquiv k k₁
  let c := AlgEquiv.autCongr e.symm
  have hτ : ∀ x : LaurentSeries k,
      e.symm.toRingEquiv (algebraMap (LaurentSeries k) (SeparableClosure (LaurentSeries k₁)) x) =
        algebraMap (LaurentSeries k) (SeparableClosure (LaurentSeries k))
          (RingEquiv.refl (LaurentSeries k) x) :=
    fun x => e.symm.commutes x
  have hc : ∀ σ x, c σ (e.symm.toRingEquiv x) = e.symm.toRingEquiv (σ x) := by
    intro σ x
    simp [c]
  have hv : ∀ a b : LaurentSeries k,
      RingEquiv.refl (LaurentSeries k) a ≤ᵥ RingEquiv.refl (LaurentSeries k) b ↔ a ≤ᵥ b :=
    fun _ _ => Iff.rfl
  have hmap : ∀ S : Subgroup (SeparableClosure (LaurentSeries k₁) ≃ₐ[LaurentSeries k₁]
      SeparableClosure (LaurentSeries k₁)), S.map (laurentGaloisMap k k₁) =
      (S.map (AlgEquiv.restrictScalarsHom (LaurentSeries k))).map c.toMonoidHom :=
    fun S => (Subgroup.map_map _ _ _).symm
  apply slopeSummand_restrict_of_map_eq
  · rw [hmap, map_restrictScalarsHom_localWildInertia hU,
      map_localWildInertia_of_semilinear (RingEquiv.refl _) hv _ hτ c hc]
  · intro μ hμ
    have h1 : (upperPlusRamificationGroup (LaurentSeries k₁) (SeparableClosure (LaurentSeries k₁))
        μ).map (AlgEquiv.restrictScalarsHom (LaurentSeries k)) =
        upperPlusRamificationGroup (LaurentSeries k) (SeparableClosure (LaurentSeries k₁)) μ :=
      map_restrictScalarsHom_closure_iSup_localAbsoluteUpperRamificationGroup hU (μ < ·)
        fun v hv => by linarith
    rw [hmap, h1, map_upperPlusRamificationGroup_of_semilinear (RingEquiv.refl _) hv _ hτ c hc]
  · intro μ hμ
    rw [hmap, map_restrictScalarsHom_localAbsoluteUpperRamificationGroup hU (by linarith),
      map_localAbsoluteUpperRamificationGroup_of_semilinear (RingEquiv.refl _) hv _ hτ c hc]

end LaurentSlopes

end Langlands.Henniart.Laumon
