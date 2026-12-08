import Langlands.Covering.KazhdanPatterson.KPComplexIntertwiningConvergenceStatement
import Langlands.Representation.NormalizedIntertwining.Archimedean.PositiveIntertwiningConvergence
import Langlands.Representation.Archimedean.PrincipalSeriesStability
import Langlands.Geometry.Manifold.SmoothGroupParametricIntegral
import Langlands.Group.ClosedPolarCompact

/-!
# Domination, absolute convergence and smoothness of the intertwining integrals of `GL_r(ℂ)`

For `f` in the principal series of `(k, s)` (module `KPComplexJacquetFunctionalEquationStatement`)
and the Iwasawa decomposition `h = diag(a) u κ`, `|f(h g)| = φ_e(h) |f(κ g)|`, where `φ_e` is the
spherical weight of `IntertwiningSphericalWeight` with exponent `e_i = 2 Re sᵢ + (r - 1) - 2i`
(`kpComplexExponent`). On `kpComplexIntertwiningRegion σ` this exponent satisfies the root
condition of `PositiveIntertwiningConvergence`, so the intertwining integrand of `f` is dominated,
locally uniformly in `g`, by an integrable multiple of the spherical weight. This gives the
absolute convergence of `kpComplexIntertwiningIntegral σ f` and, by differentiation under the
integral sign, its smoothness. See the paired Markdown.
-/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped Manifold ContDiff Matrix.Norms.Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open Langlands.Archimedean
open Langlands.GeneralLinear (InversionRoot inversionCoordinates)
open Langlands.NormalizedIntertwining.Archimedean.SphericalWeight
  (sphericalWeight sphericalWeight_iwasawa sphericalWeight_pos continuous_sphericalWeight)

variable {r : ℕ}

/-- `U(r)` is compact. -/
theorem isCompact_unitaryCompact_complex (r : ℕ) :
    IsCompact (unitaryCompact ℂ r : Set (Langlands.GeneralLinear r ℂ)) := by
  have h := Langlands.Group.MatrixPolarCompact.isCompact_unitarySubgroup
    (MonoidHom.id (Langlands.GeneralLinear r ℂ)) Topology.IsClosedEmbedding.id
  convert h using 1
  ext g
  exact (Langlands.Group.MatrixPolarCompact.mem_unitarySubgroup
    (MonoidHom.id (Langlands.GeneralLinear r ℂ)) g).symm

/-! ## The exponent of the principal series -/

/-- The exponent `e_i = 2 Re sᵢ + (r - 1) - 2 i`: `|χ(a)| = ∏ᵢ ‖aᵢ‖^{eᵢ}` for the character `χ` of
the principal series of `(k, s)`, the normalization `δ^{1/2}` included. -/
def kpComplexExponent (s : Fin r → ℂ) : Fin r → ℝ :=
  fun i => 2 * (s i).re + ((r : ℝ) - 1) - 2 * ((i : ℕ) : ℝ)

theorem norm_kpComplexCharacter (k : ℤ) (s : ℂ) (z : ℂˣ) :
    ‖kpComplexCharacter k s z‖ = ‖(z : ℂ)‖ ^ (2 * s.re) := by
  have hz : 0 < ‖(z : ℂ)‖ := norm_pos_iff.mpr z.ne_zero
  unfold kpComplexCharacter
  rw [norm_mul, norm_zpow, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz,
    div_self hz.ne', one_zpow, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
    ← Real.rpow_natCast, ← Real.rpow_mul hz.le]
  norm_num

theorem kpComplexCharacterFamily_apply (k : Fin r → ℤ) (s : Fin r → ℂ) (i : Fin r) (z : ℂˣ) :
    kpComplexCharacterFamily k s i z = kpComplexCharacter (k i) (s i) z := by
  simp [kpComplexCharacterFamily, i.is_lt]

/-- `|χ(a)| = ∏ᵢ ‖aᵢ‖^{eᵢ}` with `e = kpComplexExponent s`. -/
theorem norm_principalSeriesCharacter_kp (k : Fin r → ℤ) (s : Fin r → ℂ) (a : Fin r → ℂˣ) :
    ‖principalSeriesCharacter ℂ r (kpComplexCharacterFamily k s) a‖ =
      ∏ i, ‖(a i : ℂ)‖ ^ kpComplexExponent s i := by
  unfold principalSeriesCharacter
  rw [norm_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hz : 0 < ‖(a i : ℂ)‖ := norm_pos_iff.mpr (a i).ne_zero
  rw [norm_mul, kpComplexCharacterFamily_apply, norm_kpComplexCharacter,
    Complex.finrank_real_complex, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
    ← Real.rpow_natCast, ← Real.rpow_mul hz.le, ← Real.rpow_add hz]
  congr 1
  simp only [kpComplexExponent, Complex.sub_re, Complex.div_re, Complex.natCast_re,
    Complex.one_re, Complex.natCast_im, Complex.one_im, Complex.sub_im]
  norm_num
  ring

/-! ## Domination by the spherical weight -/

/-- If `|f(κ g)| ≤ C` on `U(r)`, then `|f(h g)| ≤ φ_e(h) C` for every `h`. -/
theorem norm_apply_mul_le_sphericalWeight {k : Fin r → ℤ} {s : Fin r → ℂ}
    {f : Langlands.GeneralLinear r ℂ → ℂ}
    (hf : f ∈ principalSeries ℂ r (kpComplexCharacterFamily k s)) {g : Langlands.GeneralLinear r ℂ}
    {C : ℝ} (hC : ∀ κ ∈ unitaryCompact ℂ r, ‖f (κ * g)‖ ≤ C) (h : Langlands.GeneralLinear r ℂ) :
    ‖f (h * g)‖ ≤ sphericalWeight (kpComplexExponent s) h * C := by
  obtain ⟨a, u, κ, hκ, rfl⟩ :=
    PrincipalSeries.exists_diagonalUnits_mul_upperUnipotent_mul_unitaryCompact h
  rw [sphericalWeight_iwasawa _ a u hκ, mul_assoc _ κ g, hf.2 a u (κ * g), norm_mul,
    norm_principalSeriesCharacter_kp]
  exact mul_le_mul_of_nonneg_left (hC κ hκ)
    (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)

/-- Locally uniform bound on compact translates: near `g₀`, `|f(κ g)| ≤ C` for all `κ ∈ U(r)`. -/
theorem exists_nhds_unitaryCompact_bound {f : Langlands.GeneralLinear r ℂ → ℂ} (hf : Continuous f)
    (g₀ : Langlands.GeneralLinear r ℂ) :
    ∃ C : ℝ, ∀ᶠ g in 𝓝 g₀, ∀ κ ∈ unitaryCompact ℂ r, ‖f (κ * g)‖ ≤ C := by
  have hK := isCompact_unitaryCompact_complex r
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    ((hf.comp (continuous_id.mul continuous_const)).continuousOn (s := unitaryCompact ℂ r)
      (f := fun κ : Langlands.GeneralLinear r ℂ => f (κ * g₀)))
  refine ⟨C + 1, ?_⟩
  have hev := hK.eventually_forall_of_forall_eventually (x₀ := g₀)
    (P := fun g κ => ‖f (κ * g)‖ < C + 1) fun κ hκ => by
      have hc : Continuous fun z : Langlands.GeneralLinear r ℂ × Langlands.GeneralLinear r ℂ =>
          ‖f (z.2 * z.1)‖ :=
        continuous_norm.comp (hf.comp (continuous_snd.mul continuous_fst))
      have hlt : ‖f (κ * g₀)‖ < C + 1 := by
        have := hC κ hκ
        linarith
      exact hc.continuousAt.eventually_lt continuousAt_const hlt
  exact hev.mono fun g hg κ hκ => (hg κ hκ).le

/-! ## The root condition -/

theorem rootCondition_kpComplexExponent {m : ℕ} {σ : Equiv.Perm (Fin (m + 1))}
    {s : Fin (m + 1) → ℂ} (hs : s ∈ kpComplexIntertwiningRegion σ) :
    Langlands.NormalizedIntertwining.Archimedean.PositiveIntertwining.RootCondition ℂ σ
      (kpComplexExponent s) := by
  intro i j hij hσ
  have h := hs i j hij hσ
  rw [Complex.sub_re] at h
  rw [Complex.finrank_real_complex]
  simp only [kpComplexExponent]
  push_cast
  linarith

/-- The spherical weight along the integration variable is integrable on the region. -/
theorem integrable_sphericalWeight_kp (σ : Equiv.Perm (Fin r)) {s : Fin r → ℂ}
    (hs : s ∈ kpComplexIntertwiningRegion σ) (y : Langlands.GeneralLinear r ℂ) :
    Integrable (fun x => sphericalWeight (kpComplexExponent s)
      ((GeneralLinear.permutation r ℂ σ)⁻¹ * ((inversionCoordinates (F := ℂ) σ).symm x).val * y))
      (kpComplexCoordinateMeasure (InversionRoot σ)) := by
  have hc : Continuous (fun x => sphericalWeight (kpComplexExponent s)
      ((GeneralLinear.permutation r ℂ σ)⁻¹ * ((inversionCoordinates (F := ℂ) σ).symm x).val *
        y)) :=
    (continuous_sphericalWeight _).comp ((continuous_const.mul
      (continuous_subtype_val.comp (inversionCoordinates (F := ℂ) σ).symm.continuous)).mul
        continuous_const)
  cases r with
  | zero =>
    have : IsEmpty (InversionRoot σ) := ⟨fun p => p.1.1.elim0⟩
    unfold kpComplexCoordinateMeasure
    rw [Measure.pi_of_empty]
    exact integrable_dirac' hc.stronglyMeasurable enorm_lt_top
  | succ m =>
    have hlt := Langlands.NormalizedIntertwining.Archimedean.PositiveIntertwining.positiveIntegral_spherical_lt_top
      Langlands.LocalFactor.Archimedean.complexStandardMeasure.measure σ
      (rootCondition_kpComplexExponent hs) y
    refine ⟨hc.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => (sphericalWeight_pos _ _).le)]
    exact hlt

/-- **Domination.** On the region, the intertwining integrand of `f` is dominated near every
`g₀`, uniformly in `g`, by an integrable function of the integration variable. -/
theorem exists_nhds_integrable_bound {σ : Equiv.Perm (Fin r)} {k : Fin r → ℤ} {s : Fin r → ℂ}
    (hs : s ∈ kpComplexIntertwiningRegion σ) {f : Langlands.GeneralLinear r ℂ → ℂ}
    (hf : f ∈ principalSeries ℂ r (kpComplexCharacterFamily k s))
    (g₀ : Langlands.GeneralLinear r ℂ) :
    ∃ U ∈ 𝓝 g₀, ∃ bound : (InversionRoot σ → ℂ) → ℝ,
      Integrable bound (kpComplexCoordinateMeasure (InversionRoot σ)) ∧
      ∀ x, ∀ g ∈ U, ‖f ((GeneralLinear.permutation r ℂ σ)⁻¹ *
        ((inversionCoordinates (F := ℂ) σ).symm x).val * g)‖ ≤ bound x := by
  obtain ⟨C, hC⟩ := exists_nhds_unitaryCompact_bound hf.1.continuous g₀
  refine ⟨_, hC, fun x => sphericalWeight (kpComplexExponent s)
      ((GeneralLinear.permutation r ℂ σ)⁻¹ * ((inversionCoordinates (F := ℂ) σ).symm x).val * 1) *
        C, (integrable_sphericalWeight_kp σ hs 1).mul_const C, fun x g hg => ?_⟩
  simp only [mul_one]
  exact norm_apply_mul_le_sphericalWeight hf hg _

/-- **Absolute convergence.** -/
theorem integrable_kpComplexIntertwiningIntegrand {σ : Equiv.Perm (Fin r)} {k : Fin r → ℤ}
    {s : Fin r → ℂ} (hs : s ∈ kpComplexIntertwiningRegion σ) {f : Langlands.GeneralLinear r ℂ → ℂ}
    (hf : f ∈ principalSeries ℂ r (kpComplexCharacterFamily k s))
    (g : Langlands.GeneralLinear r ℂ) :
    Integrable (fun x => f ((GeneralLinear.permutation r ℂ σ)⁻¹ *
        ((inversionCoordinates (F := ℂ) σ).symm x).val * g))
      (kpComplexCoordinateMeasure (InversionRoot σ)) := by
  obtain ⟨U, hU, bound, hb, hle⟩ := exists_nhds_integrable_bound hs hf g
  have hc : Continuous (fun x => f ((GeneralLinear.permutation r ℂ σ)⁻¹ *
      ((inversionCoordinates (F := ℂ) σ).symm x).val * g)) :=
    hf.1.continuous.comp ((continuous_const.mul
      (continuous_subtype_val.comp (inversionCoordinates (F := ℂ) σ).symm.continuous)).mul
        continuous_const)
  exact hb.mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun x => hle x g (mem_of_mem_nhds hU))

/-- **Smoothness.** On the region, `kpComplexIntertwiningIntegral σ f` is smooth in the group
variable. -/
theorem contMDiff_kpComplexIntertwiningIntegral {σ : Equiv.Perm (Fin r)} {k : Fin r → ℤ}
    {s : Fin r → ℂ} (hs : s ∈ kpComplexIntertwiningRegion σ)
    {f : Langlands.GeneralLinear r ℂ → ℂ}
    (hf : f ∈ principalSeries ℂ r (kpComplexCharacterFamily k s)) :
    ContMDiff (matrixModel ℂ r) 𝓘(ℝ, ℂ) ∞ (kpComplexIntertwiningIntegral σ f) := by
  let P := principalSeries ℂ r (kpComplexCharacterFamily k s)
  have key := Langlands.Geometry.Manifold.contMDiff_integral_of_dominated_invariantDerivatives
    (E := Matrix (Fin r) (Fin r) ℂ) (G := Langlands.GeneralLinear r ℂ)
    (μ := kpComplexCoordinateMeasure (InversionRoot σ))
    (f := fun (a : P) (x : InversionRoot σ → ℂ) (g : Langlands.GeneralLinear r ℂ) =>
      a.1 ((GeneralLinear.permutation r ℂ σ)⁻¹ * ((inversionCoordinates (F := ℂ) σ).symm x).val *
        g))
    (fun (X : Matrix (Fin r) (Fin r) ℂ) (a : P) =>
      (⟨rightDerivative (matrixModel ℂ r) X a.1,
        rightDerivative_mem_principalSeries _ a.2 X⟩ : P))
    (fun a x => a.2.1.comp contMDiff_mul_left)
    (fun a x X => by
      funext g
      exact Langlands.Geometry.Manifold.groupDirectionalValue_leftTranslation _ X _ a.1 g)
    (fun a g => (integrable_kpComplexIntertwiningIntegrand hs a.2 g).aestronglyMeasurable)
    (fun a g₀ => exists_nhds_integrable_bound hs a.2 g₀)
  exact key.1 ⟨f, hf⟩

end Langlands.KazhdanPatterson
