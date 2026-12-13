import Langlands.BaseChange.Unitary.SimilitudeNormComparison
import Langlands.Topology.ComplexCharacterExtension

/-! # Descent of invariant unramified characters on permutation lattices -/

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

open PrincipalSeries

/-- Integer coordinates on a torus modulo the compact level, closed under pullback
by the distinguished automorphism. -/
def HasCyclicValuations {A : Type*} [Group A] (σ : MulAut A) (K : Subgroup A) (I : Type*) : Prop :=
  ∃ v : A → I → ℤ, (∀ a b i, v (a * b) i = v a i + v b i) ∧
    (∀ a, a ∈ K ↔ ∀ i, v a i = 0) ∧ Function.Surjective v ∧
    ∀ i, ∃ j, ∀ a, v (σ a) i = v a j

namespace HasCyclicValuations

variable {A : Type*} [Group A] {σ : MulAut A} {K : Subgroup A} {I : Type*}

/-- The maximum of the partial sums transforms by subtracting the first term. -/
private theorem max_shift {d : ℕ} (hd : 0 < d) {f g : ℕ → ℤ} {c : ℤ}
    (he : f d = f 0) (hs : ∀ k, g k = f (k+1) - c) :
    let h := Finset.nonempty_range_iff.mpr hd.ne'
    (Finset.range d).sup' h g = (Finset.range d).sup' h f - c := by
  intro h
  apply le_antisymm
  · apply Finset.sup'_le
    intro k hk
    rw [hs]
    refine sub_le_sub ?_ le_rfl
    have hk' := Finset.mem_range.mp hk
    by_cases hkd : k+1 = d
    · rw [hkd, he]
      exact Finset.le_sup' f (Finset.mem_range.mpr hd)
    exact Finset.le_sup' f (Finset.mem_range.mpr (by omega))
  rw [sub_le_iff_le_add]
  apply Finset.sup'_le
  intro k hk
  have hle (j : ℕ) (hj : j < d) := Finset.le_sup' g (Finset.mem_range.mpr hj)
  cases k with
  | zero =>
    have ht := hle (d-1) (by omega)
    rw [hs, Nat.sub_add_cancel hd, he] at ht
    exact sub_le_iff_le_add.mp ht
  | succ k =>
    have ht := hle k (Nat.lt_of_succ_lt (Finset.mem_range.mp hk))
    rw [hs] at ht
    exact sub_le_iff_le_add.mp ht

/-- A norm in the level makes the element a coboundary modulo the level. -/
theorem exists_twisted_mem (h : HasCyclicValuations σ K I) {d : ℕ} (hd : 0 < d)
    {x : A} (hx : orderedNorm σ d x ∈ K) : ∃ y : A, y⁻¹ * x * σ y ∈ K := by
  obtain ⟨v, hmul, hk, hv, hσ⟩ := h
  have hone (i) := (hk 1).mp K.one_mem i
  have hinv (a : A) (i) : v a⁻¹ i = -v a i := by
    have he := hmul a⁻¹ a i
    rw [inv_mul_cancel, hone] at he
    omega
  let F (i : I) (k : ℕ) := v (orderedNorm σ k x) i
  have hne := Finset.nonempty_range_iff.mpr hd.ne'
  obtain ⟨y, hy⟩ := hv (fun i => (Finset.range d).sup' hne (F i))
  refine ⟨y, (hk _).mpr fun i => ?_⟩
  obtain ⟨j, hj⟩ := hσ i
  have he : F i d = F i 0 := ((hk _).mp hx i).trans (hone i).symm
  have hs (k : ℕ) : F j k = F i (k+1) - v x i := by
    unfold F
    rw [← hj, apply_orderedNorm, orderedNorm_succ, hmul, hmul, hmul, hinv]
    omega
  have hm := max_shift hd he hs
  rw [hmul, hmul, hj, hinv, hy]
  dsimp only at hm ⊢
  rw [hm]
  ring

end HasCyclicValuations

/-- Factor a character through any homomorphism to a commutative group whose kernel
it kills, extending the resulting character of the image. -/
theorem exists_complex_character_factor {A L : Type*} [Group A] [CommGroup L]
    (f : A →* L) (η : A →* ℂˣ) (h : f.ker ≤ η.ker) : ∃ χ : L →* ℂˣ, χ.comp f = η := by
  obtain ⟨g, hg⟩ := f.rangeRestrict_surjective.hasRightInverse
  have hk : f.rangeRestrict.ker ≤ η.ker := fun a ha => h (show f a = 1 from congrArg Subtype.val
    (show f.rangeRestrict a = 1 from ha))
  let ν := f.rangeRestrict.liftOfRightInverseAux g hg η hk
  obtain ⟨χ, hχ⟩ := Langlands.Topology.exists_complex_character_extension f.range.subtype
    Subtype.val_injective ν
  refine ⟨χ, MonoidHom.ext fun a => ?_⟩
  change (χ.comp f.range.subtype) (f.rangeRestrict a) = η a
  rw [hχ]
  exact f.rangeRestrict.liftOfRightInverseAux_comp_apply g hg η hk a

namespace PrincipalSeries.CyclicBorelAction.NormComparison

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {B : BorelData G} {B₀ : BorelData H} {σ : CyclicBorelAction B} (N : σ.NormComparison B₀)

/-- Invariant characters descend if the cyclic norm is computed on the torus up to
an inclusion preserving the two levels. -/
theorem exists_pullback_of_invariant (T₀ : TorusCoordinates B₀) {I : Type*}
    (hv : HasCyclicValuations σ.torusAutomorphism B.torusLevel.subgroup I)
    (hn : ∀ t, N.norm t ∈ B₀.torusLevel.subgroup →
      orderedNorm σ.torusAutomorphism σ.degree t ∈ B.torusLevel.subgroup)
    (η : B.UnramifiedCharacter) (hη : η.toMonoidHom.comp σ.torusAutomorphism.toMonoidHom =
      η.toMonoidHom) : ∃ χ, N.pullback χ = η := by
  have hker : (T₀.valuation.comp N.norm).ker ≤ η.toMonoidHom.ker := by
    intro t ht
    have hmem : N.norm t ∈ B₀.torusLevel.subgroup := by rw [← T₀.ker_valuation]; exact ht
    obtain ⟨y, hy⟩ := hv.exists_twisted_mem σ.degree_pos (hn t hmem)
    have he := MonoidHom.mem_ker.mp (η.trivial_on_level hy)
    have hσ : η.toMonoidHom (σ.torusAutomorphism y) = η.toMonoidHom y := DFunLike.congr_fun hη y
    rw [map_mul, map_mul, map_inv, hσ, mul_comm _ (η.toMonoidHom y), ← mul_assoc,
      mul_inv_cancel, one_mul] at he
    exact he
  obtain ⟨χ, hχ⟩ := exists_complex_character_factor _ _ hker
  have ht : B₀.torusLevel.subgroup ≤ (χ.comp T₀.valuation).ker := by
    intro t ht
    rw [← T₀.ker_valuation] at ht
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.mp ht, map_one]
  refine ⟨⟨χ.comp T₀.valuation, ht⟩, ?_⟩
  cases η
  unfold pullback
  congr 1

end PrincipalSeries.CyclicBorelAction.NormComparison

namespace UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (D : UnramifiedSimilitudeDatum F n)

/-- The descended norm contains the degree powers of all base torus elements. -/
theorem exists_torusNorm_eq_pow (t : D.base.T) : ∃ u, D.torusNorm u = t ^ D.degree := by
  refine ⟨⟨D.baseChange t.val, D.baseChange_mem_T t.property⟩, ?_⟩
  apply Subtype.ext
  apply D.baseChange_injective
  rw [D.baseChange_torusNorm, Subgroup.coe_pow, map_pow]
  change orderedNorm D.action D.degree (D.baseChange t.val) = _
  have he (k : ℕ) : (D.action ^ k) (D.baseChange t.val) = D.baseChange t.val := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', MulAut.mul_apply, ih, D.action_baseChange]
  induction D.degree with
  | zero => simp
  | succ k ih => rw [orderedNorm_succ, ih, he, pow_succ]

/-- Absolute values can be compared after pullback without choosing an extension. -/
theorem norm_character_eq_of_torusNorm (χ ψ : D.base.T →* ℂˣ)
    (h : ∀ u, ‖(χ (D.torusNorm u) : ℂ)‖ = ‖(ψ (D.torusNorm u) : ℂ)‖) (t : D.base.T) :
    ‖(χ t : ℂ)‖ = ‖(ψ t : ℂ)‖ := by
  obtain ⟨u, hu⟩ := D.exists_torusNorm_eq_pow t
  have he := h u
  rw [hu, map_pow, map_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
    norm_pow, norm_pow] at he
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) D.cyclic.pos.ne').mp he

/-- Reduce descent along the actual torus norm to the upper valuation coordinates. -/
theorem exists_pullback_of_cyclicValuations (T₀ : TorusCoordinates D.base.principalSeriesBorel)
    {I : Type*} (hv : HasCyclicValuations D.cyclicBorelAction.torusAutomorphism
      D.upper.principalSeriesBorel.torusLevel.subgroup I)
    (η : D.upper.principalSeriesBorel.UnramifiedCharacter)
    (hη : η.toMonoidHom.comp D.cyclicBorelAction.torusAutomorphism.toMonoidHom = η.toMonoidHom) :
    ∃ χ, D.normComparison.pullback χ = η := by
  refine D.normComparison.exists_pullback_of_invariant T₀ hv ?_ η hη
  intro t ht
  have he := (D.baseChange_mem_hyperspecial_iff (D.torusNorm t).val).mpr ht
  have he' : D.norm t.val ∈ D.upper.K.subgroup := (D.baseChange_torusNorm t) ▸ he
  change D.upper.T.subtype (orderedNorm D.cyclicBorelAction.torusAutomorphism D.degree (show D.upper.T from t)) ∈
    D.upper.K.subgroup
  rw [orderedNorm_hom D.upper.T.subtype D.cyclicBorelAction.torusAutomorphism D.action
    (fun _ => rfl)]
  exact he'

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary
