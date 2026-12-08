import Langlands.Covering.KazhdanPatterson.KPComplexIntertwiningDomination
import Langlands.Group.GL.InversionUnipotentHaar
import Langlands.Analysis.SeveralComplex.ConvexIntegralDomain
import Langlands.Representation.Archimedean.PrincipalSeriesAdmissible

/-!
# Proposition I.6.1 of Kazhdan–Patterson over `ℂ`

Proof of `KPComplexIntertwiningConvergenceStatement`: on `kpComplexIntertwiningRegion σ` the
intertwining integral `kpComplexIntertwiningIntegral σ` converges absolutely on the principal series
of `(k, s)`, maps it to the principal series of `(k ∘ σ⁻¹, s ∘ σ⁻¹)`, and its values on a flat
family are holomorphic in `s`.

Absolute convergence and smoothness are in `KPComplexIntertwiningDomination`. The covariance under
the Borel subgroup is proved for a simple reflection by an explicit change of variables, and
extended to all permutations by induction on the length, using the factorisation
`I_{w₁ w₂} = I_{w₁} ∘ I_{w₂}` of a length-additive product. Holomorphy follows from the fact that
the value of a flat family at a fixed point is `A · exp(L(s))` for a linear form `L`, so that the
integral is holomorphic on the interior of its domain of absolute convergence
(`differentiableOn_integral_interior_of_convex_norm`). See the paired Markdown.
-/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped Manifold ContDiff Matrix.Norms.Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open Langlands.Archimedean
open Langlands.GeneralLinear (InversionRoot inversionCoordinates inversionCoordinates_symm_entry
  IsInversionRoot permutationInversionCount inversionProduct inversionProduct_val
  inversionProduct_measurePreserving simpleReflection upperUnipotent)
open Langlands.GeneralLinear.PositiveSpherical (transvectionUnit)
open Langlands.NormalizedIntertwining.Archimedean.PositiveIntertwining
  (inversionCoordinates_symm_simpleReflection transvectionUnit_mul_diagonalUnits
    permutation_inv_mul_diagonalUnits_mul abs_det_mulLeft)

/-! ## The identity and products of permutations -/

section Composition

variable {r : ℕ}

private theorem inversionCoordinates_one_symm_val
    (x : InversionRoot (1 : Equiv.Perm (Fin r)) → ℂ) :
    (((inversionCoordinates (F := ℂ) (1 : Equiv.Perm (Fin r))).symm x).val :
      Langlands.GeneralLinear r ℂ) = 1 := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [inversionCoordinates_symm_entry, Units.val_one, Matrix.one_apply]
  have h : ¬IsInversionRoot (1 : Equiv.Perm (Fin r)) (i, j) := by
    rintro ⟨h₁, h₂⟩
    simp only [inv_one, Equiv.Perm.coe_one, id_eq] at h₂
    exact lt_asymm h₁ h₂
  simp [h]

/-- `I_1 f = f`. -/
private theorem intertwiningIntegral_one (f : Langlands.GeneralLinear r ℂ → ℂ) :
    kpComplexIntertwiningIntegral (1 : Equiv.Perm (Fin r)) f = f := by
  have : IsEmpty (InversionRoot (1 : Equiv.Perm (Fin r))) :=
    ⟨fun p => by
      obtain ⟨h₁, h₂⟩ := p.2
      simp only [inv_one, Equiv.Perm.coe_one, id_eq] at h₂
      exact lt_asymm h₁ h₂⟩
  funext g
  unfold kpComplexIntertwiningIntegral kpComplexCoordinateMeasure
  simp only [inversionCoordinates_one_symm_val, map_one, inv_one, one_mul]
  rw [Measure.pi_of_empty, integral_const]
  simp

/-- For a length-additive product `w₁ w₂` and a continuous `f` whose integral along `w₁ w₂`
converges absolutely at `g`, `I_{w₁ w₂} f (g) = I_{w₁} (I_{w₂} f) (g)`: the product map of the
coordinates preserves the measures, and Fubini's theorem applies. -/
private theorem intertwiningIntegral_mul {w₁ w₂ : Equiv.Perm (Fin r)}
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

private theorem isInversionRoot_inv_iff' (σ : Equiv.Perm (Fin r)) (i j : Fin r) :
    IsInversionRoot σ⁻¹ (i, j) ↔ i < j ∧ σ j < σ i := by
  simp [IsInversionRoot]

/-- For a length-additive product `w₁ w₂`, a point of the region of `w₁ w₂` lies in the region
of `w₂`, and its permutation by `w₂` in the region of `w₁`. -/
private theorem mem_region_of_mul {w₁ w₂ : Equiv.Perm (Fin r)}
    (h : permutationInversionCount r (w₁ * w₂) =
      permutationInversionCount r w₁ + permutationInversionCount r w₂)
    {s : Fin r → ℂ} (hs : s ∈ kpComplexIntertwiningRegion (w₁ * w₂)) :
    s ∈ kpComplexIntertwiningRegion w₂ ∧ s ∘ w₂.symm ∈ kpComplexIntertwiningRegion w₁ := by
  have h' : permutationInversionCount r (w₂⁻¹ * w₁⁻¹) =
      permutationInversionCount r w₂⁻¹ + permutationInversionCount r w₁⁻¹ := by
    rw [← mul_inv_rev, Langlands.GeneralLinear.permutationInversionCount_inv,
      Langlands.GeneralLinear.permutationInversionCount_inv,
      Langlands.GeneralLinear.permutationInversionCount_inv, h, add_comm]
  refine ⟨fun i j hij hw => ?_, fun a b hab hw => ?_⟩
  · have hr : IsInversionRoot (w₂⁻¹ * w₁⁻¹) (i, j) :=
      (Langlands.GeneralLinear.isInversionRoot_mul_iff h' i j).mpr
        (Or.inl ((isInversionRoot_inv_iff' w₂ i j).mpr ⟨hij, hw⟩))
    rw [← mul_inv_rev, isInversionRoot_inv_iff'] at hr
    exact hs i j hr.1 hr.2
  · have hlt : w₂⁻¹ a < w₂⁻¹ b :=
      Langlands.GeneralLinear.lt_of_isInversionRoot_of_add h'
        ((isInversionRoot_inv_iff' w₁ a b).mpr ⟨hab, hw⟩)
    have := hs (w₂⁻¹ a) (w₂⁻¹ b) hlt (by
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      exact hw)
    simpa [Equiv.Perm.inv_def] using this

end Composition

/-! ## Simple reflections -/

section Simple

/-- `∫ φ(t + a c) dμ(c) = ‖a‖⁻² ∫ φ dμ` for an additive Haar measure `μ` on `ℂ`. -/
theorem integral_comp_add_mul_complex (μ : Measure ℂ) [μ.IsAddHaarMeasure] (φ : ℂ → ℂ) (t : ℂ)
    {a : ℂ} (ha : a ≠ 0) :
    ∫ c, φ (t + a * c) ∂μ = ((‖a‖ ^ 2)⁻¹ : ℝ) • ∫ c, φ c ∂μ := by
  have hdet : LinearMap.det (LinearMap.mulLeft ℝ a) ≠ 0 := by
    rw [← abs_ne_zero, abs_det_mulLeft]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr ha)
  let g : ℂ ≃ᵐ ℂ := (Homeomorph.mulLeft₀ a ha).toMeasurableEquiv
  have hmap : Measure.map g μ =
      ENNReal.ofReal |(LinearMap.det (LinearMap.mulLeft ℝ a))⁻¹| • μ :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar μ hdet
  calc ∫ c, φ (t + a * c) ∂μ = ∫ c, φ (t + c) ∂(Measure.map g μ) :=
        (integral_map_equiv g (fun c => φ (t + c))).symm
    _ = _ := by
        rw [hmap, integral_smul_measure, integral_add_left_eq_self, abs_inv, abs_det_mulLeft,
          Complex.finrank_real_complex, ENNReal.toReal_ofReal (by positivity)]

variable {m : ℕ} {j j' : Fin (m + 1)} (hj : j.val + 1 = j'.val)

include hj in
/-- For a simple reflection the intertwining integral is a single integral over `ℂ`. -/
theorem kpComplexIntertwiningIntegral_simpleReflection
    (f : Langlands.GeneralLinear (m + 1) ℂ → ℂ) (g : Langlands.GeneralLinear (m + 1) ℂ) :
    kpComplexIntertwiningIntegral (simpleReflection j j') f g =
      ∫ c, f ((GeneralLinear.permutation (m + 1) ℂ (simpleReflection j j'))⁻¹ *
        transvectionUnit j j' (Langlands.GeneralLinear.PositiveSpherical.ne_of_succ hj) c * g)
        ∂Langlands.LocalFactor.Archimedean.complexStandardMeasure.measure := by
  let μ : Measure ℂ := Langlands.LocalFactor.Archimedean.complexStandardMeasure.measure
  have hp : MeasurePreserving
      (@MeasurableEquiv.funUnique _ ℂ (Langlands.GeneralLinear.PositiveSpherical.simpleRootUnique hj) _)
      (Measure.pi fun _ : InversionRoot (simpleReflection j j') => μ) μ := by
    let _ := Langlands.GeneralLinear.PositiveSpherical.simpleRootUnique hj
    convert measurePreserving_funUnique μ (InversionRoot (simpleReflection j j'))
  unfold kpComplexIntertwiningIntegral kpComplexCoordinateMeasure
  rw [← hp.integral_comp']
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  simp only
  rw [inversionCoordinates_symm_simpleReflection hj]
  rfl

include hj in
/-- The covariance of the intertwining integral of a simple reflection under the Borel
subgroup: `I f (diag(a) u g) = χ(a ∘ s) ‖a_j⁻¹ a_{j'}‖⁻² I f g`. -/
theorem kpComplexIntertwiningIntegral_simpleReflection_iwasawa {χ : ℕ → ℂˣ → ℂ}
    {f : Langlands.GeneralLinear (m + 1) ℂ → ℂ} (hf : f ∈ principalSeries ℂ (m + 1) χ)
    (a : Fin (m + 1) → ℂˣ) (u : upperUnipotent (m + 1) ℂ) (g : Langlands.GeneralLinear (m + 1) ℂ) :
    kpComplexIntertwiningIntegral (simpleReflection j j') f
        ((Langlands.GeneralLinear.Iwasawa.diagonalUnits a : Langlands.GeneralLinear (m + 1) ℂ) * u.val * g) =
      principalSeriesCharacter ℂ (m + 1) χ (fun i => a (simpleReflection j j' i)) *
        ((((‖(a j : ℂ)⁻¹ * (a j' : ℂ)‖ ^ 2)⁻¹ : ℝ)) : ℂ) *
        kpComplexIntertwiningIntegral (simpleReflection j j') f g := by
  have hjj := Langlands.GeneralLinear.PositiveSpherical.ne_of_succ hj
  set P := GeneralLinear.permutation (m + 1) ℂ (simpleReflection j j') with hP
  have hlam : (a j : ℂ)⁻¹ * (a j' : ℂ) ≠ 0 :=
    mul_ne_zero (inv_ne_zero (a j).ne_zero) (a j').ne_zero
  have hpt : ∀ c : ℂ, f (P⁻¹ * transvectionUnit j j' hjj c *
      ((Langlands.GeneralLinear.Iwasawa.diagonalUnits a : Langlands.GeneralLinear (m + 1) ℂ) * u.val * g)) =
      principalSeriesCharacter ℂ (m + 1) χ (fun i => a (simpleReflection j j' i)) *
        f (P⁻¹ * transvectionUnit j j' hjj (u.val j j' + (a j : ℂ)⁻¹ * (a j' : ℂ) * c) * g) := by
    intro c
    set c' := (a j : ℂ)⁻¹ * (a j' : ℂ) * c with hc'
    set t := u.val j j' + c' with ht
    set v := transvectionUnit j j' hjj c' * u.val * (transvectionUnit j j' hjj t)⁻¹ with hv
    have hvu : v ∈ upperUnipotent (m + 1) ℂ :=
      mul_mem (mul_mem (Langlands.GeneralLinear.PositiveSpherical.transvectionUnit_mem_upperUnipotent
        (Langlands.GeneralLinear.PositiveSpherical.lt_of_succ hj) c') u.2)
        (inv_mem (Langlands.GeneralLinear.PositiveSpherical.transvectionUnit_mem_upperUnipotent
          (Langlands.GeneralLinear.PositiveSpherical.lt_of_succ hj) t))
    have hv0 : v j j' = 0 := Langlands.GeneralLinear.PositiveSpherical.transvection_conj_entry hj u.2 c'
    have hv' := Langlands.GeneralLinear.PositiveSpherical.permutation_inv_conj_mem_upperUnipotent_of_entry
      hj hvu hv0
    have hD := permutation_inv_mul_diagonalUnits_mul (F := ℂ) (simpleReflection j j') a
    have hx := transvectionUnit_mul_diagonalUnits hjj a c
    rw [← hP] at hD hv'
    have key : P⁻¹ * transvectionUnit j j' hjj c *
        ((Langlands.GeneralLinear.Iwasawa.diagonalUnits a : Langlands.GeneralLinear (m + 1) ℂ) * u.val * g) =
        ((Langlands.GeneralLinear.Iwasawa.diagonalUnits (fun i => a (simpleReflection j j' i)) :
            Langlands.GeneralLinear (m + 1) ℂ) * (P⁻¹ * v * P)) *
          ((P⁻¹ * transvectionUnit j j' hjj t) * g) := by
      rw [← hD]
      simp only [hv, mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left]
      rw [← mul_assoc (transvectionUnit j j' hjj c), hx, mul_assoc]
    rw [key]
    exact hf.2 _ ⟨_, hv'⟩ _
  rw [kpComplexIntertwiningIntegral_simpleReflection hj, kpComplexIntertwiningIntegral_simpleReflection hj,
    integral_congr_ae (Eventually.of_forall hpt), integral_const_mul,
    integral_comp_add_mul_complex _ (fun c => f (P⁻¹ * transvectionUnit j j' hjj c * g)) _ hlam,
    Complex.real_smul, mul_assoc]

include hj in
/-- The character of the torus under a simple reflection, corrected by the modulus of the
change of variables. -/
theorem principalSeriesCharacter_simpleReflection {χ χ' : ℕ → ℂˣ → ℂ}
    (hχ : ∀ i : Fin (m + 1), χ' (simpleReflection j j' i : ℕ) = χ i) (a : Fin (m + 1) → ℂˣ) :
    principalSeriesCharacter ℂ (m + 1) χ (fun i => a (simpleReflection j j' i)) *
        ((((‖(a j : ℂ)⁻¹ * (a j' : ℂ)‖ ^ 2)⁻¹ : ℝ)) : ℂ) =
      principalSeriesCharacter ℂ (m + 1) χ' a := by
  have hjj := Langlands.GeneralLinear.PositiveSpherical.ne_of_succ hj
  set σ := simpleReflection j j' with hσ
  set B : Fin (m + 1) → ℂ := fun i =>
    (((‖(a i : ℂ)‖ ^ Module.finrank ℝ ℂ : ℝ)) : ℂ) with hB
  set e : Fin (m + 1) → ℂ := fun i => (((m + 1 : ℕ) : ℂ) - 1) / 2 - ((i : ℕ) : ℂ) with he
  have hB0 : ∀ i, B i ≠ 0 := fun i => by
    simp only [hB, ne_eq, Complex.ofReal_eq_zero]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (a i).ne_zero)
  have hσj : σ j = j' := Equiv.swap_apply_left j j'
  have hσj' : σ j' = j := Equiv.swap_apply_right j j'
  have hej : e j = e j' + 1 := by
    simp only [he]
    rw [← hj]
    push_cast
    ring
  -- reindex the right side by `σ`
  have hR : principalSeriesCharacter ℂ (m + 1) χ' a =
      ∏ i : Fin (m + 1), χ i (a (σ i)) * B (σ i) ^ e (σ i) := by
    unfold principalSeriesCharacter
    rw [← Equiv.prod_comp σ]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hχ i]
  let d : Fin (m + 1) → ℂ := fun i => if i = j then B j' else if i = j' then (B j)⁻¹ else 1
  have hterm : ∀ i : Fin (m + 1), χ i (a (σ i)) * B (σ i) ^ e i =
      (χ i (a (σ i)) * B (σ i) ^ e (σ i)) * d i := by
    intro i
    by_cases hij : i = j
    · subst hij
      simp only [d, ↓reduceIte, hσj, hej, Complex.cpow_add _ _ (hB0 _), Complex.cpow_one]
      ring
    · by_cases hij' : i = j'
      · subst hij'
        simp only [d, hij, hσj', hej, Complex.cpow_add _ _ (hB0 _), Complex.cpow_one,
          ↓reduceIte]
        field_simp [hB0 j]
      · have hσi : σ i = i := Equiv.swap_apply_of_ne_of_ne hij hij'
        simp only [d, hij, hij', hσi, mul_one, ↓reduceIte]
  have hd : ∏ i, d i = B j' * (B j)⁻¹ := by
    rw [Fintype.prod_eq_mul j j' hjj fun p hp => by simp [d, hp.1, hp.2]]
    simp [d, hjj.symm]
  have hlam : ((((‖(a j : ℂ)⁻¹ * (a j' : ℂ)‖ ^ 2)⁻¹ : ℝ)) : ℂ) = B j * (B j')⁻¹ := by
    simp only [hB, Complex.finrank_real_complex, norm_mul, norm_inv]
    push_cast
    field_simp
  rw [hR, hlam]
  unfold principalSeriesCharacter
  rw [Finset.prod_congr rfl fun i _ => hterm i, Finset.prod_mul_distrib, hd]
  field_simp [hB0 j, hB0 j']

include hj in
/-- The intertwining integral of a simple reflection maps the principal series of `(k, s)` into
that of `(k ∘ s⁻¹, s ∘ s⁻¹)` on the region of the simple reflection. -/
theorem kpComplexIntertwiningIntegral_simpleReflection_mem {k : Fin (m + 1) → ℤ}
    {s : Fin (m + 1) → ℂ} (hs : s ∈ kpComplexIntertwiningRegion (simpleReflection j j'))
    {f : Langlands.GeneralLinear (m + 1) ℂ → ℂ}
    (hf : f ∈ principalSeries ℂ (m + 1) (kpComplexCharacterFamily k s)) :
    kpComplexIntertwiningIntegral (simpleReflection j j') f ∈
      principalSeries ℂ (m + 1) (kpComplexCharacterFamily (k ∘ (simpleReflection j j').symm)
        (s ∘ (simpleReflection j j').symm)) := by
  refine ⟨contMDiff_kpComplexIntertwiningIntegral hs hf, fun a u g => ?_⟩
  rw [kpComplexIntertwiningIntegral_simpleReflection_iwasawa hj hf,
    principalSeriesCharacter_simpleReflection hj (χ' := kpComplexCharacterFamily
      (k ∘ (simpleReflection j j').symm) (s ∘ (simpleReflection j j').symm)) (fun i => ?_)]
  funext z
  rw [kpComplexCharacterFamily_apply, kpComplexCharacterFamily_apply]
  simp only [Function.comp_apply, Equiv.symm_apply_apply]

end Simple

/-! ## Covariance for all permutations -/

section Covariance

private theorem mem_principalSeries_aux {m : ℕ} :
    ∀ (n : ℕ) (σ : Equiv.Perm (Fin (m + 1))), permutationInversionCount (m + 1) σ = n →
      ∀ {k : Fin (m + 1) → ℤ} {s : Fin (m + 1) → ℂ}, s ∈ kpComplexIntertwiningRegion σ →
      ∀ {f : Langlands.GeneralLinear (m + 1) ℂ → ℂ},
        f ∈ principalSeries ℂ (m + 1) (kpComplexCharacterFamily k s) →
        kpComplexIntertwiningIntegral σ f ∈
          principalSeries ℂ (m + 1) (kpComplexCharacterFamily (k ∘ σ.symm) (s ∘ σ.symm)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro σ hn k s hs f hf
  by_cases hσ : σ = 1
  · subst hσ
    rw [intertwiningIntegral_one]
    exact hf
  obtain ⟨j, j', hj, hdesc⟩ := Langlands.GeneralLinear.PositiveSpherical.exists_descent hσ
  set τ := simpleReflection j j' with hτ
  have hlen : permutationInversionCount (m + 1) (σ * τ * τ) =
      permutationInversionCount (m + 1) (σ * τ) + permutationInversionCount (m + 1) τ :=
    Langlands.GeneralLinear.PositiveSpherical.permutationInversionCount_descent hj hdesc
  have hστ : σ * τ * τ = σ := by
    rw [mul_assoc, hτ, Langlands.GeneralLinear.PositiveSpherical.simpleReflection_mul_self, mul_one]
  have hlt : permutationInversionCount (m + 1) (σ * τ) < n := by
    have : permutationInversionCount (m + 1) (σ * τ) + 1 = permutationInversionCount (m + 1) σ :=
      Langlands.GeneralLinear.permutationInversionCount_mul_simpleReflection hj hdesc
    omega
  have hs' : s ∈ kpComplexIntertwiningRegion (σ * τ * τ) := by rwa [hστ]
  obtain ⟨hs₂, hs₁⟩ := mem_region_of_mul hlen hs'
  have h₂ := kpComplexIntertwiningIntegral_simpleReflection_mem hj hs₂ hf
  have h₁ := ih _ hlt (σ * τ) rfl hs₁ h₂
  have heq : kpComplexIntertwiningIntegral σ f =
      kpComplexIntertwiningIntegral (σ * τ) (kpComplexIntertwiningIntegral τ f) := by
    funext g
    have := intertwiningIntegral_mul hlen hf.1.continuous g
      (integrable_kpComplexIntertwiningIntegrand hs' hf g)
    rwa [hστ] at this
  have hc : ∀ {α : Type} (v : Fin (m + 1) → α), v ∘ σ.symm = (v ∘ τ.symm) ∘ (σ * τ).symm := by
    intro α v
    funext x
    simp only [Function.comp_apply, Equiv.Perm.mul_def, Equiv.symm_trans_apply, hτ,
      simpleReflection, Equiv.symm_swap, Equiv.swap_apply_self]
  rw [heq, hc k, hc s]
  exact h₁

/-- **Covariance.** On the region, `kpComplexIntertwiningIntegral σ` maps the principal series
of `(k, s)` into the principal series of `(k ∘ σ⁻¹, s ∘ σ⁻¹)`. -/
theorem kpComplexIntertwiningIntegral_mem_principalSeries {r : ℕ} {σ : Equiv.Perm (Fin r)}
    {k : Fin r → ℤ} {s : Fin r → ℂ} (hs : s ∈ kpComplexIntertwiningRegion σ)
    {f : Langlands.GeneralLinear r ℂ → ℂ}
    (hf : f ∈ principalSeries ℂ r (kpComplexCharacterFamily k s)) :
    kpComplexIntertwiningIntegral σ f ∈
      principalSeries ℂ r (kpComplexCharacterFamily (k ∘ σ.symm) (s ∘ σ.symm)) := by
  cases r with
  | zero =>
    obtain rfl : σ = 1 := Subsingleton.elim _ _
    rw [intertwiningIntegral_one]
    exact hf
  | succ m => exact mem_principalSeries_aux _ σ rfl hs hf

end Covariance

/-! ## Holomorphy -/

section Holomorphy

variable {r : ℕ}

theorem isOpen_kpComplexIntertwiningRegion (σ : Equiv.Perm (Fin r)) :
    IsOpen (kpComplexIntertwiningRegion σ) := by
  have h : kpComplexIntertwiningRegion σ = ⋂ i, ⋂ j, ⋂ (_ : i < j), ⋂ (_ : σ j < σ i),
      {s : Fin r → ℂ | 0 < (s i - s j).re} := by
    ext s
    simp [kpComplexIntertwiningRegion]
  rw [h]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ => ?_
  exact isOpen_lt continuous_const
    (Complex.continuous_re.comp ((continuous_apply i).sub (continuous_apply j)))

/-- At a fixed point, a flat family is a constant times the exponential of a linear form in
`s`. -/
theorem exists_flatFamily_apply_eq_mul_exp {k : Fin r → ℤ}
    {F : (Fin r → ℂ) → Langlands.GeneralLinear r ℂ → ℂ} (hF : IsKPComplexFlatFamily k F)
    (h : Langlands.GeneralLinear r ℂ) :
    ∃ (A : ℂ) (L : (Fin r → ℂ) →ₗ[ℂ] ℂ), ∀ s, F s h = A * Complex.exp (L s) := by
  obtain ⟨a, u, κ, hκ, rfl⟩ :=
    PrincipalSeries.exists_diagonalUnits_mul_upperUnipotent_mul_unitaryCompact h
  set x : Fin r → ℂ := fun i => (((‖(a i : ℂ)‖ ^ 2 : ℝ)) : ℂ) with hx
  have hx0 : ∀ i, x i ≠ 0 := fun i => by
    simp only [hx, ne_eq, Complex.ofReal_eq_zero]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (a i).ne_zero)
  refine ⟨F 0 κ * ∏ i, ((a i : ℂ) / ((‖(a i : ℂ)‖ : ℝ) : ℂ)) ^ (k i) *
      (((‖(a i : ℂ)‖ ^ Module.finrank ℝ ℂ : ℝ)) : ℂ) ^ (((r : ℂ) - 1) / 2 - ((i : ℕ) : ℂ)),
    ∑ i, Complex.log (x i) • (LinearMap.proj i : (Fin r → ℂ) →ₗ[ℂ] ℂ), fun s => ?_⟩
  rw [(hF.1 s).2 a u κ, hF.2 s 0 κ hκ]
  have hP : principalSeriesCharacter ℂ r (kpComplexCharacterFamily k s) a =
      (∏ i, ((a i : ℂ) / ((‖(a i : ℂ)‖ : ℝ) : ℂ)) ^ (k i) *
        (((‖(a i : ℂ)‖ ^ Module.finrank ℝ ℂ : ℝ)) : ℂ) ^ (((r : ℂ) - 1) / 2 - ((i : ℕ) : ℂ))) *
      ∏ i, Complex.exp (Complex.log (x i) * s i) := by
    rw [← Finset.prod_mul_distrib]
    unfold principalSeriesCharacter
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [kpComplexCharacterFamily_apply, kpComplexCharacter, ← Complex.cpow_def_of_ne_zero (hx0 i)]
    ring
  rw [hP, LinearMap.sum_apply, Complex.exp_sum]
  simp only [LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  ring

/-- **Holomorphy.** For a flat family `F`, `s ↦ (I_σ (F s))(g)` is holomorphic on the region. -/
theorem differentiableOn_kpComplexIntertwiningIntegral {σ : Equiv.Perm (Fin r)} {k : Fin r → ℤ}
    {F : (Fin r → ℂ) → Langlands.GeneralLinear r ℂ → ℂ} (hF : IsKPComplexFlatFamily k F)
    (g : Langlands.GeneralLinear r ℂ) :
    DifferentiableOn ℂ (fun s => kpComplexIntertwiningIntegral σ (F s) g)
      (kpComplexIntertwiningRegion σ) := by
  set n : (InversionRoot σ → ℂ) → Langlands.GeneralLinear r ℂ := fun x =>
    (GeneralLinear.permutation r ℂ σ)⁻¹ * ((inversionCoordinates (F := ℂ) σ).symm x).val * g
    with hn
  have hnc : Continuous n :=
    (continuous_const.mul (continuous_subtype_val.comp
      (inversionCoordinates (F := ℂ) σ).symm.continuous)).mul continuous_const
  choose A L hAL using fun x => exists_flatFamily_apply_eq_mul_exp hF (n x)
  have key := Langlands.Analysis.SeveralComplex.differentiableOn_integral_interior_of_convex_norm
    (μ := kpComplexCoordinateMeasure (InversionRoot σ)) (f := fun s x => F s (n x))
    (fun x => by
      simp only [hAL]
      exact (differentiable_const _).mul (LinearMap.toContinuousLinearMap (L x)).differentiable.cexp)
    (fun s => ((hF.1 s).1.continuous.comp hnc).aestronglyMeasurable)
    (fun x => by
      simp only [hAL]
      exact Langlands.Analysis.SeveralComplex.convexOn_norm_mul_cexp_linear (A x) (L x))
  refine key.mono (interior_maximal (fun s hs => ?_) (isOpen_kpComplexIntertwiningRegion σ))
  exact integrable_kpComplexIntertwiningIntegrand hs (hF.1 s) g

end Holomorphy

/-- **Proposition I.6.1 of Kazhdan–Patterson over `ℂ`.** -/
theorem kpComplexIntertwiningConvergence : KPComplexIntertwiningConvergenceStatement :=
  fun _ _ _ => ⟨fun _ hs _ hf =>
      ⟨integrable_kpComplexIntertwiningIntegrand hs hf,
        kpComplexIntertwiningIntegral_mem_principalSeries hs hf⟩,
    fun _ hF g => differentiableOn_kpComplexIntertwiningIntegral hF g⟩

end Langlands.KazhdanPatterson
