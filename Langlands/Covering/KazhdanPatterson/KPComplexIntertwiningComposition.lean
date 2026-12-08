import Langlands.Covering.KazhdanPatterson.KPComplexJacquetContinuationConstruction
import Langlands.Group.GL.PositiveIntertwiningSpherical

/-!
# Composition of the intertwining integrals of `GL_r(ℂ)` and the factor of the functional equation

For the intertwining integrals `kpComplexIntertwiningIntegral σ` of the module
`KPComplexJacquetFunctionalEquationStatement`:

* `I_1 f = f` (`kpComplexIntertwiningIntegral_one`);
* for a length-additive product `w₁ w₂`, `I_{w₁ w₂} f = I_{w₁} (I_{w₂} f)` wherever the integral of
  `w₁ w₂` converges absolutely (`kpComplexIntertwiningIntegral_mul`): the product map
  `(a₂, a₁) ↦ w₁ a₂ w₁⁻¹ a₁` preserves the coordinate measures
  (`Langlands.GeneralLinear.inversionProduct_measurePreserving`) and Fubini's theorem applies;
* `I_σ` commutes with right translations and, on its region of convergence, carries `U(r)`-finite
  functions of the principal series of `(k, s)` to `U(r)`-finite functions of the principal series
  of `(k ∘ σ⁻¹, s ∘ σ⁻¹)` (`kpComplexIntertwiningIntegral_mem_kFinite`);
* for a length-additive product, `s ∈ kpComplexIntertwiningRegion (w₁ w₂)` gives
  `s ∈ kpComplexIntertwiningRegion w₂` and `s ∘ w₂⁻¹ ∈ kpComplexIntertwiningRegion w₁`, and the
  factor is multiplicative: `c(w₁ w₂, k, s) = c(w₁, k ∘ w₂⁻¹, s ∘ w₂⁻¹) · c(w₂, k, s)`
  (`kpComplexJacquetFactor_mul`);
* the factor `kpComplexJacquetFactor σ k` is holomorphic on `kpComplexIntertwiningRegion σ`;
* every permutation other than `1` is `τ σ'` with `τ` a simple reflection and lengths adding
  (`exists_simpleReflection_mul`).
-/

noncomputable section

open MeasureTheory Filter Topology Set

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Archimedean
open Langlands.GeneralLinear (InversionRoot inversionCoordinates inversionCoordinates_symm_entry
  IsInversionRoot permutationInversionCount inversionProduct inversionProduct_val
  inversionProduct_measurePreserving)

variable {r : ℕ}

/-! ## The intertwining integral of `1` and of a product -/

theorem inversionCoordinates_one_symm (x : InversionRoot (1 : Equiv.Perm (Fin r)) → ℂ) :
    (((inversionCoordinates (F := ℂ) (1 : Equiv.Perm (Fin r))).symm x).val :
      Langlands.GeneralLinear r ℂ) = 1 := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [inversionCoordinates_symm_entry, Units.val_one, Matrix.one_apply]
  have h : ¬IsInversionRoot (1 : Equiv.Perm (Fin r)) (i, j) := by
    rintro ⟨h₁, h₂⟩
    simp only [inv_one, Equiv.Perm.coe_one, id_eq] at h₂
    exact lt_asymm h₁ h₂
  simp [h]

instance (r : ℕ) : IsEmpty (InversionRoot (1 : Equiv.Perm (Fin r))) :=
  ⟨fun p => by
    obtain ⟨h₁, h₂⟩ := p.2
    simp only [inv_one, Equiv.Perm.coe_one, id_eq] at h₂
    exact lt_asymm h₁ h₂⟩

/-- `I_1 f = f`. -/
theorem kpComplexIntertwiningIntegral_one (f : Langlands.GeneralLinear r ℂ → ℂ) :
    kpComplexIntertwiningIntegral (1 : Equiv.Perm (Fin r)) f = f := by
  funext g
  unfold kpComplexIntertwiningIntegral kpComplexCoordinateMeasure
  simp only [inversionCoordinates_one_symm, map_one, inv_one, one_mul, mul_one]
  rw [Measure.pi_of_empty, integral_const]
  simp

/-- **Composition.** For a length-additive product `w₁ w₂` and a continuous `f` whose integral
along `w₁ w₂` converges absolutely at `g`, `I_{w₁ w₂} f (g) = I_{w₁} (I_{w₂} f) (g)`. -/
theorem kpComplexIntertwiningIntegral_mul {w₁ w₂ : Equiv.Perm (Fin r)}
    (h : permutationInversionCount r (w₁ * w₂) =
      permutationInversionCount r w₁ + permutationInversionCount r w₂)
    {f : Langlands.GeneralLinear r ℂ → ℂ} (hfc : Continuous f) (g : Langlands.GeneralLinear r ℂ)
    (hint : Integrable (fun x => f ((GeneralLinear.permutation r ℂ (w₁ * w₂))⁻¹ *
        ((inversionCoordinates (F := ℂ) (w₁ * w₂)).symm x).val * g))
      (kpComplexCoordinateMeasure (InversionRoot (w₁ * w₂)))) :
    kpComplexIntertwiningIntegral (w₁ * w₂) f g =
      kpComplexIntertwiningIntegral w₁ (kpComplexIntertwiningIntegral w₂ f) g := by
  let μ : Measure ℂ := Langlands.LocalFactor.Archimedean.complexStandardMeasure.measure
  have hΦ := inversionProduct_measurePreserving (F := ℂ) h μ
  set Φ := fun X : (InversionRoot w₂ → ℂ) × (InversionRoot w₁ → ℂ) =>
    inversionCoordinates (w₁ * w₂) (inversionProduct h
      ((inversionCoordinates w₂).symm X.1) ((inversionCoordinates w₁).symm X.2)) with hΦdef
  let K := fun x : InversionRoot (w₁ * w₂) → ℂ =>
    f ((GeneralLinear.permutation r ℂ (w₁ * w₂))⁻¹ *
      ((inversionCoordinates (F := ℂ) (w₁ * w₂)).symm x).val * g)
  have hKc : Continuous K :=
    hfc.comp ((continuous_const.mul (continuous_subtype_val.comp
      (inversionCoordinates (F := ℂ) (w₁ * w₂)).symm.continuous)).mul continuous_const)
  have hKΦ : K ∘ Φ = fun X => f ((GeneralLinear.permutation r ℂ w₂)⁻¹ *
      ((inversionCoordinates (F := ℂ) w₂).symm X.1).val *
      ((GeneralLinear.permutation r ℂ w₁)⁻¹ * ((inversionCoordinates (F := ℂ) w₁).symm X.2).val *
        g)) := by
    funext X
    simp only [K, Φ, Function.comp_apply, Homeomorph.symm_apply_apply, inversionProduct_val,
      map_mul]
    congr 1
    group
  have hint' : Integrable (K ∘ Φ) ((Measure.pi fun _ : InversionRoot w₂ => μ).prod
      (Measure.pi fun _ : InversionRoot w₁ => μ)) :=
    (hΦ.integrable_comp hKc.aestronglyMeasurable).mpr hint
  unfold kpComplexIntertwiningIntegral kpComplexCoordinateMeasure
  calc ∫ x, K x ∂(Measure.pi fun _ => μ)
      = ∫ X, K (Φ X) ∂((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)) := by
        rw [← hΦ.map_eq]
        exact integral_map hΦ.measurable.aemeasurable hKc.aestronglyMeasurable
    _ = ∫ X, (K ∘ Φ) X ∂((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)) := rfl
    _ = _ := by
        rw [hKΦ] at hint' ⊢
        exact integral_prod_symm _ hint'

/-! ## Right translations, linearity and `U(r)`-finiteness -/

theorem kpComplexIntertwiningIntegral_rightTranslation (σ : Equiv.Perm (Fin r))
    (f : Langlands.GeneralLinear r ℂ → ℂ) (h g : Langlands.GeneralLinear r ℂ) :
    kpComplexIntertwiningIntegral σ
        (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear r ℂ) h f) g =
      kpComplexIntertwiningIntegral σ f (g * h) := by
  unfold kpComplexIntertwiningIntegral
  congr 1
  funext x
  change f (_ * h) = _
  simp only [mul_assoc]

theorem kpComplexIntertwiningIntegral_add (σ : Equiv.Perm (Fin r))
    {f f' : Langlands.GeneralLinear r ℂ → ℂ} {g : Langlands.GeneralLinear r ℂ}
    (hf : Integrable (fun x => f ((GeneralLinear.permutation r ℂ σ)⁻¹ *
        ((inversionCoordinates (F := ℂ) σ).symm x).val * g))
      (kpComplexCoordinateMeasure (InversionRoot σ)))
    (hf' : Integrable (fun x => f' ((GeneralLinear.permutation r ℂ σ)⁻¹ *
        ((inversionCoordinates (F := ℂ) σ).symm x).val * g))
      (kpComplexCoordinateMeasure (InversionRoot σ))) :
    kpComplexIntertwiningIntegral σ (f + f') g =
      kpComplexIntertwiningIntegral σ f g + kpComplexIntertwiningIntegral σ f' g := by
  unfold kpComplexIntertwiningIntegral
  rw [← integral_add hf hf']
  rfl

theorem kpComplexIntertwiningIntegral_smul (σ : Equiv.Perm (Fin r)) (c : ℂ)
    (f : Langlands.GeneralLinear r ℂ → ℂ) :
    kpComplexIntertwiningIntegral σ (c • f) = c • kpComplexIntertwiningIntegral σ f := by
  funext g
  unfold kpComplexIntertwiningIntegral
  rw [Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
  rfl

/-- On its region of convergence, `I_σ` carries `U(r)`-finite functions of the principal series of
`(k, s)` to `U(r)`-finite functions of the principal series of `(k ∘ σ⁻¹, s ∘ σ⁻¹)`. -/
theorem kpComplexIntertwiningIntegral_mem_kFinite (hA : KPComplexIntertwiningConvergenceStatement)
    {k : Fin r → ℤ} {σ : Equiv.Perm (Fin r)} {s : Fin r → ℂ}
    (hs : s ∈ kpComplexIntertwiningRegion σ) {f : Langlands.GeneralLinear r ℂ → ℂ}
    (hf : f ∈ kFiniteFunctions (principalSeries ℂ r (kpComplexCharacterFamily k s))
      (unitaryCompact ℂ r)) :
    kpComplexIntertwiningIntegral σ f ∈
      kFiniteFunctions (principalSeries ℂ r (kpComplexCharacterFamily (k ∘ σ.symm) (s ∘ σ.symm)))
        (unitaryCompact ℂ r) := by
  have hps := (Submodule.mem_inf.mp hf).1
  have hfin : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun κ : unitaryCompact ℂ r =>
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear r ℂ)
        (κ : Langlands.GeneralLinear r ℂ) f)) :=
    (mem_kFiniteVectors_iff _ _ _).mp (Submodule.mem_inf.mp hf).2
  set S := Submodule.span ℂ (Set.range fun κ : unitaryCompact ℂ r =>
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear r ℂ)
        (κ : Langlands.GeneralLinear r ℂ) f) with hSdef
  have hSP : S ≤ principalSeries ℂ r (kpComplexCharacterFamily k s) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨κ, rfl⟩
    exact rightTranslation_mem_principalSeries _ hps _
  let T : S →ₗ[ℂ] (Langlands.GeneralLinear r ℂ → ℂ) :=
    { toFun := fun x => kpComplexIntertwiningIntegral σ x
      map_add' := fun x y => funext fun g => by
        simp only [Submodule.coe_add, Pi.add_apply]
        exact kpComplexIntertwiningIntegral_add σ (((hA r k σ).1 s hs _ (hSP x.2)).1 g)
          (((hA r k σ).1 s hs _ (hSP y.2)).1 g)
      map_smul' := fun c x => by
        simp only [Submodule.coe_smul, RingHom.id_apply]
        exact kpComplexIntertwiningIntegral_smul σ c x }
  refine Submodule.mem_inf.mpr ⟨((hA r k σ).1 s hs f hps).2, ?_⟩
  rw [mem_kFiniteVectors_iff]
  have hle : Submodule.span ℂ (Set.range fun κ : unitaryCompact ℂ r =>
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear r ℂ) (κ : Langlands.GeneralLinear r ℂ)
        (kpComplexIntertwiningIntegral σ f)) ≤ LinearMap.range T := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨κ, rfl⟩
    refine ⟨⟨_, Submodule.subset_span ⟨κ, rfl⟩⟩, funext fun g => ?_⟩
    exact kpComplexIntertwiningIntegral_rightTranslation σ f _ g
  exact Submodule.finiteDimensional_of_le hle

/-! ## Regions and the factor for length-additive products -/

theorem permutationInversionCount_inv_mul {w₁ w₂ : Equiv.Perm (Fin r)}
    (h : permutationInversionCount r (w₁ * w₂) =
      permutationInversionCount r w₁ + permutationInversionCount r w₂) :
    permutationInversionCount r (w₂⁻¹ * w₁⁻¹) =
      permutationInversionCount r w₂⁻¹ + permutationInversionCount r w₁⁻¹ := by
  rw [← mul_inv_rev, Langlands.GeneralLinear.permutationInversionCount_inv,
    Langlands.GeneralLinear.permutationInversionCount_inv,
    Langlands.GeneralLinear.permutationInversionCount_inv, h, add_comm]

theorem isInversionRoot_inv_iff (σ : Equiv.Perm (Fin r)) (i j : Fin r) :
    IsInversionRoot σ⁻¹ (i, j) ↔ i < j ∧ σ j < σ i := by
  simp [IsInversionRoot]

theorem mem_kpComplexIntertwiningRegion_of_mul {w₁ w₂ : Equiv.Perm (Fin r)}
    (h : permutationInversionCount r (w₁ * w₂) =
      permutationInversionCount r w₁ + permutationInversionCount r w₂)
    {s : Fin r → ℂ} (hs : s ∈ kpComplexIntertwiningRegion (w₁ * w₂)) :
    s ∈ kpComplexIntertwiningRegion w₂ ∧ s ∘ w₂.symm ∈ kpComplexIntertwiningRegion w₁ := by
  have h' := permutationInversionCount_inv_mul h
  refine ⟨fun i j hij hw => ?_, fun a b hab hw => ?_⟩
  · have hr : IsInversionRoot (w₂⁻¹ * w₁⁻¹) (i, j) :=
      (Langlands.GeneralLinear.isInversionRoot_mul_iff h' i j).mpr
        (Or.inl ((isInversionRoot_inv_iff w₂ i j).mpr ⟨hij, hw⟩))
    rw [← mul_inv_rev, isInversionRoot_inv_iff] at hr
    exact hs i j hr.1 hr.2
  · have hlt : w₂⁻¹ a < w₂⁻¹ b :=
      Langlands.GeneralLinear.lt_of_isInversionRoot_of_add h'
        ((isInversionRoot_inv_iff w₁ a b).mpr ⟨hab, hw⟩)
    have := hs (w₂⁻¹ a) (w₂⁻¹ b) hlt (by
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      exact hw)
    simpa [Equiv.Perm.inv_def] using this

/-- The pairs `(i, j)` with `i < j` and `σ j < σ i`. -/
def kpComplexInversionPairs (σ : Equiv.Perm (Fin r)) : Finset (Fin r × Fin r) :=
  (Finset.univ : Finset (Fin r × Fin r)).filter (fun p => p.1 < p.2 ∧ σ p.2 < σ p.1)

/-- The factor of one root: `(-1)^a ε(a - b)⁻¹ L(a - b, z) / L(b - a, 1 - z)`. -/
def kpComplexJacquetRootFactor (a b : ℤ) (z : ℂ) : ℂ :=
  (-1 : ℂ) ^ a * (kpComplexEpsilonFactor (a - b))⁻¹ * kpComplexLFactor (a - b) z /
    kpComplexLFactor (b - a) (1 - z)

theorem kpComplexJacquetFactor_eq (σ : Equiv.Perm (Fin r)) (k : Fin r → ℤ) (s : Fin r → ℂ) :
    kpComplexJacquetFactor σ k s = ∏ p ∈ kpComplexInversionPairs σ,
      kpComplexJacquetRootFactor (k p.1) (k p.2) (s p.1 - s p.2) :=
  rfl

/-- **Multiplicativity of the factor** for a length-additive product. -/
theorem kpComplexJacquetFactor_mul {w₁ w₂ : Equiv.Perm (Fin r)}
    (h : permutationInversionCount r (w₁ * w₂) =
      permutationInversionCount r w₁ + permutationInversionCount r w₂)
    (k : Fin r → ℤ) (s : Fin r → ℂ) :
    kpComplexJacquetFactor (w₁ * w₂) k s =
      kpComplexJacquetFactor w₁ (k ∘ w₂.symm) (s ∘ w₂.symm) * kpComplexJacquetFactor w₂ k s := by
  classical
  have h' := permutationInversionCount_inv_mul h
  let e : Fin r × Fin r ↪ Fin r × Fin r :=
    ⟨fun p => (w₂.symm p.1, w₂.symm p.2), fun p q hpq => by
      simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at hpq
      exact Prod.ext hpq.1 hpq.2⟩
  have hset : kpComplexInversionPairs (w₁ * w₂) =
      (kpComplexInversionPairs w₁).map e ∪ kpComplexInversionPairs w₂ := by
    ext ⟨i, j⟩
    simp only [kpComplexInversionPairs, Finset.mem_union, Finset.mem_map, Finset.mem_filter,
      Finset.mem_univ, true_and]
    have hiff := Langlands.GeneralLinear.isInversionRoot_mul_iff h' i j
    rw [← mul_inv_rev, isInversionRoot_inv_iff, isInversionRoot_inv_iff, inv_inv,
      isInversionRoot_inv_iff] at hiff
    rw [hiff, or_comm]
    refine or_congr ⟨fun hp => ⟨(w₂ i, w₂ j), hp, by
      change (w₂.symm (w₂ i), w₂.symm (w₂ j)) = (i, j)
      simp⟩, ?_⟩ Iff.rfl
    rintro ⟨⟨a, b⟩, hab, he⟩
    simp only [e] at he
    obtain ⟨rfl, rfl⟩ := he
    simpa using hab
  have hdisj : Disjoint ((kpComplexInversionPairs w₁).map e) (kpComplexInversionPairs w₂) := by
    rw [Finset.disjoint_left]
    rintro ⟨i, j⟩ hm hm₂
    simp only [kpComplexInversionPairs, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
      true_and] at hm hm₂
    obtain ⟨⟨a, b⟩, hab, he⟩ := hm
    simp only [e] at he
    obtain ⟨rfl, rfl⟩ := he
    simp only [Equiv.apply_symm_apply] at hm₂
    exact lt_asymm hab.1 hm₂.2
  rw [kpComplexJacquetFactor_eq, hset, Finset.prod_union hdisj, Finset.prod_map,
    kpComplexJacquetFactor_eq, kpComplexJacquetFactor_eq]
  rfl

theorem differentiableAt_Gammaℂ {w : ℂ} (hw : 0 < w.re) :
    DifferentiableAt ℂ Complex.Gammaℂ w := by
  have hΓ : DifferentiableAt ℂ Complex.Gamma w := Complex.differentiableAt_Gamma w fun m hm => by
    have := congrArg Complex.re hm
    simp only [Complex.neg_re, Complex.natCast_re] at this
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hc : DifferentiableAt ℂ (fun w : ℂ => (2 * (Real.pi : ℂ)) ^ (-w)) w :=
    differentiableAt_id.neg.const_cpow (Or.inl (by
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      exact mul_ne_zero two_ne_zero this))
  have he : Complex.Gammaℂ = fun w => 2 * (2 * (Real.pi : ℂ)) ^ (-w) * Complex.Gamma w :=
    funext Complex.Gammaℂ_def
  rw [he]
  exact (hc.const_mul 2).mul hΓ

/-- The factor of one root is holomorphic on `Re z > 0`. -/
theorem differentiableAt_kpComplexJacquetRootFactor (a b : ℤ) {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (kpComplexJacquetRootFactor a b) z := by
  have hfun : kpComplexJacquetRootFactor a b = fun z =>
      ((-1 : ℂ) ^ a * (kpComplexEpsilonFactor (a - b))⁻¹ * (Real.pi : ℂ)) *
        Complex.Gammaℂ (z + ((a - b).natAbs : ℂ) / 2) *
        (((Real.pi : ℂ))⁻¹ * (Complex.Gammaℂ (1 - z + ((b - a).natAbs : ℂ) / 2))⁻¹) := by
    funext z
    simp only [kpComplexJacquetRootFactor, kpComplexLFactor, div_eq_mul_inv, mul_inv]
    ring
  have h₁ : DifferentiableAt ℂ (fun z : ℂ => Complex.Gammaℂ (z + ((a - b).natAbs : ℂ) / 2)) z := by
    refine (differentiableAt_Gammaℂ ?_).comp z (differentiableAt_id.add_const _)
    have : (0 : ℝ) ≤ ((a - b).natAbs : ℝ) := Nat.cast_nonneg _
    have hre : (z + ((a - b).natAbs : ℂ) / 2).re = z.re + ((a - b).natAbs : ℝ) / 2 := by
      simp [Complex.add_re]
    change 0 < (z + ((a - b).natAbs : ℂ) / 2).re
    rw [hre]
    positivity
  have h₂ : DifferentiableAt ℂ
      (fun z : ℂ => (Complex.Gammaℂ (1 - z + ((b - a).natAbs : ℂ) / 2))⁻¹) z :=
    Complex.differentiable_Gammaℂ_inv.comp
      (show Differentiable ℂ (fun z : ℂ => 1 - z + ((b - a).natAbs : ℂ) / 2) by fun_prop) z
  rw [hfun]
  exact (h₁.const_mul _).mul (h₂.const_mul _)

/-- The factor `kpComplexJacquetFactor σ k` is holomorphic on `kpComplexIntertwiningRegion σ`. -/
theorem differentiableOn_kpComplexJacquetFactor (σ : Equiv.Perm (Fin r)) (k : Fin r → ℤ) :
    DifferentiableOn ℂ (kpComplexJacquetFactor σ k) (kpComplexIntertwiningRegion σ) := by
  have he : kpComplexJacquetFactor σ k = fun s => ∏ p ∈ kpComplexInversionPairs σ,
      kpComplexJacquetRootFactor (k p.1) (k p.2) (s p.1 - s p.2) :=
    funext (kpComplexJacquetFactor_eq σ k)
  rw [he]
  intro s hs
  classical
  have hd : ∀ p ∈ kpComplexInversionPairs σ, DifferentiableAt ℂ
      (fun t : Fin r → ℂ => kpComplexJacquetRootFactor (k p.1) (k p.2) (t p.1 - t p.2)) s := by
    intro p hp
    simp only [kpComplexInversionPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact (differentiableAt_kpComplexJacquetRootFactor _ _ (hs p.1 p.2 hp.1 hp.2)).comp s
      (by fun_prop : DifferentiableAt ℂ (fun t : Fin r → ℂ => t p.1 - t p.2) s)
  exact (HasFDerivAt.finsetProd (u := kpComplexInversionPairs σ)
    (g := fun (p : Fin r × Fin r) (t : Fin r → ℂ) =>
      kpComplexJacquetRootFactor (k p.1) (k p.2) (t p.1 - t p.2))
    fun p hp => (hd p hp).hasFDerivAt).differentiableAt.differentiableWithinAt

/-! ## Simple reflections -/

/-- Every permutation other than `1` is `τ σ'` with `τ = (i i+1)`, `σ'` shorter and the lengths
adding. -/
theorem exists_simpleReflection_mul {σ : Equiv.Perm (Fin r)} (hσ : σ ≠ 1) :
    ∃ i j : Fin r, (j : ℕ) = i + 1 ∧ ∃ σ' : Equiv.Perm (Fin r), σ = Equiv.swap i j * σ' ∧
      permutationInversionCount r σ' < permutationInversionCount r σ ∧
      permutationInversionCount r (Equiv.swap i j * σ') =
        permutationInversionCount r (Equiv.swap i j) + permutationInversionCount r σ' := by
  have hσi : σ⁻¹ ≠ 1 := fun h => hσ (inv_eq_one.mp h)
  obtain ⟨i, j, hij, hdesc⟩ := Langlands.GeneralLinear.PositiveSpherical.exists_adjacent_descent hσi
  have hc := Langlands.GeneralLinear.permutationInversionCount_mul_simpleReflection hij.symm hdesc
  have h1 := Langlands.GeneralLinear.permutationInversionCount_simpleReflection (n := r) hij.symm
  unfold Langlands.GeneralLinear.simpleReflection at hc h1
  refine ⟨i, j, hij, Equiv.swap i j * σ, ?_, ?_, ?_⟩
  · rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
  · have : (Equiv.swap i j * σ)⁻¹ = σ⁻¹ * Equiv.swap i j := by
      rw [mul_inv_rev, Equiv.swap_inv]
    rw [← Langlands.GeneralLinear.permutationInversionCount_inv (Equiv.swap i j * σ), this,
      ← Langlands.GeneralLinear.permutationInversionCount_inv σ]
    omega
  · have : (Equiv.swap i j * σ)⁻¹ = σ⁻¹ * Equiv.swap i j := by
      rw [mul_inv_rev, Equiv.swap_inv]
    rw [← mul_assoc, Equiv.swap_mul_self, one_mul, h1,
      ← Langlands.GeneralLinear.permutationInversionCount_inv (Equiv.swap i j * σ), this,
      ← Langlands.GeneralLinear.permutationInversionCount_inv σ]
    omega

end Langlands.KazhdanPatterson
