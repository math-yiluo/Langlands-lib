import Langlands.BaseChange.CyclicAlgebraTopology
import Langlands.BaseChange.EllipticLocusClopen
import Langlands.BaseChange.EllipticWindowCompactness
import Langlands.BaseChange.SupercuspidalCoefficientEllipticMatchingReduction
import Langlands.BaseChange.SupercuspidalCoefficientEllipticOrbitalStatement
import Langlands.BaseChange.SupercuspidalWindowCoefficientCuspForm
import Langlands.BaseChange.SupercuspidalWindowSchurOrthogonality
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Twisted elliptic orbital integrals of windowed supercuspidal coefficients

This module proves `SupercuspidalCoefficientEllipticOrbitalStatement`: the integral over
`GL_n(E)` of `x ↦ b(x) λ(τ(x⁻¹ δ x^σ)⁻¹ v)`, for the determinant window `b` and a σ-elliptic `δ`,
is the value at `δ⁻¹` of the twisted character of `A⁻¹` times `tr(τ(φ) ∘ A)` for the cut-off
coefficient `φ`. The proof smears the integral over a small neighbourhood of `δ⁻¹`, using the
uniform compactness of `exists_compact_windowed_twistedConjugators`, and evaluates the smeared
integral by windowed Schur orthogonality. See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open Filter MeasureTheory HarmonicAnalysis JacquetLanglands Set
open scoped _root_.Topology

universe u v uW

section SchurAverage

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {E : Type v} [Field E] [Algebra F E] [Module.Finite F E] [TopologicalSpace E]
  [IsTopologicalRing E] [IsModuleTopology F E]
  {σ : E ≃ₐ[F] E} {n : ℕ}
  {W : Type uW} [AddCommGroup W] [Module ℂ W]
  {τ : Representation ℂ (GeneralLinear n E) W}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Module.Finite F E] [TopologicalSpace E] [IsTopologicalRing E] [IsModuleTopology F E] in
/-- The intertwining relation `A τ(x) = τ(x^σ) A`, applied to a vector. -/
private theorem sigmaIntertwiner_apply_rep (A : SigmaIntertwiner σ n τ)
    (x : GeneralLinear n E) (w : W) :
    A (τ x w) = τ (entrywiseAut σ n x) (A w) :=
  DFunLike.congr_fun (A.comp_apply_eq x) w

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [Module.Finite F E] in
/-- The composite `λ ∘ A` of a smooth linear form with a σ-intertwiner is smooth. -/
private theorem smoothDual_comp_sigmaIntertwiner (A : SigmaIntertwiner σ n τ)
    (ℓ : SmoothDual τ) :
    IsSmoothVector τ.dual ((ℓ : Module.Dual ℂ W).comp A.toLinearMap) := by
  obtain ⟨K, hK⟩ := ℓ.property
  let J := K.comap (entrywiseAut σ n).toMonoidHom (continuous_entrywiseAut σ n)
  refine ⟨J, ?_⟩
  change ∀ j : J.toSubgroup, τ.dual (j : GeneralLinear n E)
    ((ℓ : Module.Dual ℂ W).comp A.toLinearMap) = (ℓ : Module.Dual ℂ W).comp A.toLinearMap
  intro j
  apply LinearMap.ext
  intro w
  change (ℓ : Module.Dual ℂ W) (A (τ (j : GeneralLinear n E)⁻¹ w)) =
    (ℓ : Module.Dual ℂ W) (A w)
  rw [sigmaIntertwiner_apply_rep, map_inv (entrywiseAut σ n)]
  exact DFunLike.congr_fun
    (hK (⟨entrywiseAut σ n (j : GeneralLinear n E), j.property⟩ : K.toSubgroup)) (A w)

/-- For every Schwartz–Bruhat `f`, the windowed average of `x ↦ λ(τ(x^σ)⁻¹ τ(f) τ(x) v)` is
`tr(τ(φ) ∘ A) · tr(τ(f) ∘ A⁻¹)`, where `φ` is the cut-off coefficient of `(λ, v)`. -/
private theorem windowed_average_integratedAction
    (hn : 0 < n) (hτ : GeneralLinear.IsSupercuspidal τ) (hirr : τ.IsIrreducible)
    (A : SigmaIntertwiner σ n τ) (v : W) (ℓ : SmoothDual τ) :
    haveI := generalLinear_t2Space_of_finite F E n
    haveI := generalLinear_locallyCompactSpace_of_finite F E n
    haveI := generalLinear_totallyDisconnectedSpace_of_finite F E n
    letI : MeasurableSpace (GeneralLinear n E) := borel _
    haveI : BorelSpace (GeneralLinear n E) := ⟨rfl⟩
    ∀ (μ : Measure (GeneralLinear n E)) [μ.IsHaarMeasure]
      (φ f : SchwartzBruhat (GeneralLinear n E)),
      (∀ x, φ x = determinantWindow F (n * Module.finrank F E) x *
        (ℓ : Module.Dual ℂ W) (τ x⁻¹ v)) →
      ∫ x, determinantWindow F (n * Module.finrank F E) x *
          (ℓ : Module.Dual ℂ W) (τ (entrywiseAut σ n x)⁻¹
            (Hecke.integratedAction μ τ hτ.1.1 f (τ x v))) ∂μ =
        twistedDistribution μ τ hτ.1 A.toLinearMap φ *
          twistedDistribution μ τ hτ.1 A.symm.toLinearMap f := by
  classical
  have := generalLinear_t2Space_of_finite F E n
  have := generalLinear_locallyCompactSpace_of_finite F E n
  have := generalLinear_totallyDisconnectedSpace_of_finite F E n
  let : MeasurableSpace (GeneralLinear n E) := borel _
  have : BorelSpace (GeneralLinear n E) := ⟨rfl⟩
  intro μ _ φ f hφ
  have hAd : IsAdmissible τ := hτ.1
  have hSm : IsSmooth τ := hAd.1
  let m := n * Module.finrank F E
  let ℓA : SmoothDual τ := ⟨(ℓ : Module.Dual ℂ W).comp A.toLinearMap,
    smoothDual_comp_sigmaIntertwiner A ℓ⟩
  let T := Character.finiteRankIntegratedAction μ τ hAd f
  let e := Module.finBasis ℂ T.val.range
  let B := Fin (Module.finrank ℂ T.val.range)
  let w : B → W := fun i => A.symm (e i : W)
  let L (i : B) : Module.Dual ℂ W := (e.coord i).comp T.val.rangeRestrict
  have hExpand (q : W) : T.val q = ∑ i : B, L i q • (e i : W) := by
    change (↑(T.val.rangeRestrict q) : W) = ∑ i : B, L i q • (e i : W)
    simpa only [map_sum, map_smul, L, LinearMap.comp_apply, Module.Basis.coord_apply,
      Submodule.subtype_apply] using
      congrArg T.val.range.subtype (e.sum_repr (T.val.rangeRestrict q)).symm
  have hTrace : twistedDistribution μ τ hτ.1 A.symm.toLinearMap f =
      ∑ i : B, L i (w i) := by
    rw [twistedDistribution_apply, FiniteRankEnd.trace_eq_of_factorization _
      (T.val.rangeRestrict.comp A.symm.toLinearMap) T.val.range.subtype rfl,
      LinearMap.trace_eq_matrix_trace ℂ e]
    simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
      ← Module.Basis.coord_apply, LinearMap.comp_apply, L, w]
    rfl
  obtain ⟨d, -, hd⟩ := supercuspidalWindowSchurOrthogonality F E n hn τ hτ hirr μ
  have hφTrace : twistedDistribution μ τ hτ.1 A.toLinearMap φ =
      d * (ℓ : Module.Dual ℂ W) (A v) :=
    twistedDistribution_eq_of_integratedAction μ τ hτ.1 _ φ d ℓ v (hd v ℓ φ hφ)
  have hex (i : B) : ∃ fᵢ : SchwartzBruhat (GeneralLinear n E),
      ∀ x, fᵢ x = determinantWindow F m x * (ℓA : Module.Dual ℂ W) (τ x⁻¹ (w i)) := by
    obtain ⟨fᵢ, hfᵢ, -⟩ := supercuspidalWindowCoefficientCuspForm F E n hn τ hτ
      m (fun _ => 1) (IsLocallyConstant.const 1) (w i) ℓA
    exact ⟨fᵢ, fun x => by rw [hfᵢ x, mul_one]⟩
  choose fᵢ hfᵢ using hex
  let term (i : B) (x : GeneralLinear n E) : ℂ := fᵢ i x * L i (τ x v)
  have hterm (i : B) : Integrable (term i) μ :=
    ((fᵢ i).continuous.mul ((Hecke.orbitMap_locallyConstant τ (hSm v)).comp
      (L i)).continuous).integrable_of_hasCompactSupport (fᵢ i).hasCompactSupport.mul_right
  have hSchur (i : B) : ∫ x, term i x ∂μ = (d * (ℓ : Module.Dual ℂ W) (A v)) * L i (w i) := by
    rw [← Hecke.integratedAction_dual μ τ hSm (fᵢ i) v (L i),
      hd (w i) ℓA (fᵢ i) (hfᵢ i), map_smul]
    rfl
  have hpoint (x : GeneralLinear n E) :
      determinantWindow F m x * (ℓ : Module.Dual ℂ W)
        (τ (entrywiseAut σ n x)⁻¹ (T.val (τ x v))) = ∑ i : B, term i x := by
    rw [hExpand]
    simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hA : τ (entrywiseAut σ n x)⁻¹ (e i : W) = A (τ x⁻¹ (w i)) := by
      rw [sigmaIntertwiner_apply_rep, map_inv (entrywiseAut σ n) x]
      exact congrArg (τ (entrywiseAut σ n x)⁻¹) (A.apply_symm_apply (e i : W)).symm
    rw [hA, show term i x = fᵢ i x * L i (τ x v) from rfl, hfᵢ i x]
    change determinantWindow F m x * (L i (τ x v) * (ℓ : Module.Dual ℂ W) (A (τ x⁻¹ (w i)))) =
      (determinantWindow F m x * (ℓ : Module.Dual ℂ W) (A (τ x⁻¹ (w i)))) * L i (τ x v)
    ring
  calc
    _ = ∫ x, (∑ i : B, term i x) ∂μ := integral_congr_ae (Eventually.of_forall hpoint)
    _ = _ := by
      rw [integral_finsetSum Finset.univ (fun i _ => hterm i), hTrace, hφTrace, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => hSchur i)

end SchurAverage

/-- The windowed twisted orbital integrand of the coefficient `x ↦ λ(τ(x)⁻¹ v)` at a σ-elliptic
`δ` has compact support, and its integral is `Θ · tr(τ(φ) ∘ A)` for every value `Θ` at `δ⁻¹` of
the twisted character of `A⁻¹`. -/
theorem supercuspidalCoefficientEllipticOrbital :
    SupercuspidalCoefficientEllipticOrbitalStatement.{u, v, uW} := by
  classical
  intro F _ _ _ _ _ E _ _ _ _ _ σ l n hE hn
  let : Module.Finite F E := hE.1
  have := generalLinear_t2Space_of_finite F E n
  have := generalLinear_locallyCompactSpace_of_finite F E n
  have := generalLinear_totallyDisconnectedSpace_of_finite F E n
  let : MeasurableSpace (GeneralLinear n E) := borel _
  have : BorelSpace (GeneralLinear n E) := ⟨rfl⟩
  intro W _ _ τ hτ hirr A μ _ v ℓ φ hφ δ γ hδγ hγ Θ hΘ
  let G := GeneralLinear n E
  let δinv : G := δ⁻¹
  have hδinv : δinv⁻¹ = δ := inv_inv δ
  let b : G → ℂ := determinantWindow F (n * l)
  let c (g : G) : ℂ := (ℓ : Module.Dual ℂ W) (τ g⁻¹ v)
  let I (p : G × G) : ℂ := b p.2 * c (p.2⁻¹ * p.1⁻¹ * entrywiseAut σ n p.2)
  have hc : IsLocallyConstant c :=
    ((Hecke.orbitMap_locallyConstant τ (hτ.1.1 v)).comp
      (ℓ : Module.Dual ℂ W)).comp_continuous continuous_inv
  have hI : IsLocallyConstant I :=
    ((isLocallyConstant_determinantWindow (F := F) (n * l)).comp_continuous
      (continuous_snd : Continuous fun p : G × G => p.2)).mul
      (hc.comp_continuous ((continuous_snd.inv.mul continuous_fst.inv).mul
        ((continuous_entrywiseAut σ n).comp continuous_snd)))
  let Y₀ : Set G := {y | IsSigmaElliptic σ l y} ∩
    {y | determinantNormOrder F y = determinantNormOrder F δ}
  have hY₀ : IsOpen Y₀ := (isOpen_setOf_isSigmaElliptic hE n).inter
    (isLocallyConstant_determinantNormOrder.isOpen_fiber (determinantNormOrder F δ))
  have hδY₀ : δ ∈ Y₀ := ⟨⟨γ, hδγ, hγ⟩, rfl⟩
  obtain ⟨Y, hYc, hYo, hδY, hYY₀⟩ := exists_isCompact_isClopen_subset hY₀ hδY₀
  obtain ⟨φ₀, hφ₀, -⟩ := supercuspidalWindowCoefficientCuspForm F E n hn τ hτ
    1 (fun _ => 1) (IsLocallyConstant.const 1) (τ δ⁻¹ v) ℓ
  let C : Set G := (fun z : G => δ * z) '' Function.support φ₀
  have hC : IsCompact C :=
    (Hecke.TestFunction.isCompact_support φ₀).image (continuous_const.mul continuous_id)
  have hτδ : τ δ (τ δ⁻¹ v) = v := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  have hCmem (y : G) (hy : y ∈ Y) (x : G) (hnz : c (x⁻¹ * y * entrywiseAut σ n x) ≠ 0) :
      x⁻¹ * y * entrywiseAut σ n x ∈ C := by
    let z := x⁻¹ * y * entrywiseAut σ n x
    have hord : determinantNormOrder F (δ⁻¹ * z) = 0 := by
      rw [determinantNormOrder_mul, determinantNormOrder_inv, determinantNormOrder_twistedConj,
        (hYY₀ hy).2, neg_add_cancel]
    have hb₀ : determinantWindow F 1 (δ⁻¹ * z) = 1 := by
      rw [determinantWindow_eq_ite, hord]
      norm_num [Set.mem_Ico]
    have hval : φ₀ (δ⁻¹ * z) = c z := by
      rw [hφ₀, hb₀, mul_one, one_mul, mul_inv_rev, inv_inv, map_mul, Module.End.mul_apply, hτδ]
    exact ⟨δ⁻¹ * z, fun h => hnz (hval ▸ h), mul_inv_cancel_left δ z⟩
  obtain ⟨K, hK, hKmem⟩ := exists_compact_windowed_twistedConjugators hE hn hYc hC
    (fun _ hy => (hYY₀ hy).1)
  have hsupport (g : G) (hg : g⁻¹ ∈ Y) (x : G) (hx : I (g, x) ≠ 0) : x ∈ K :=
    hKmem x (mul_ne_zero_iff.mp hx).1 g⁻¹ hg (hCmem g⁻¹ hg x (mul_ne_zero_iff.mp hx).2)
  have hδinvY : δinv⁻¹ ∈ Y := hδinv.symm ▸ hδY
  have hcompact : HasCompactSupport fun x : G => I (δinv, x) :=
    HasCompactSupport.of_support_subset_isCompact hK (fun x hx => hsupport δinv hδinvY x hx)
  have hIδ (x : G) : I (δinv, x) = b x * c (x⁻¹ * δ * entrywiseAut σ n x) := by
    change b x * c (x⁻¹ * δinv⁻¹ * entrywiseAut σ n x) = _
    rw [hδinv]
  refine ⟨by simpa only [hIδ, b, c] using hcompact, ?_⟩
  have hnearY : ∀ᶠ g in 𝓝 δinv, g⁻¹ ∈ Y :=
    (hYo.isOpen.preimage continuous_inv).mem_nhds hδinvY
  have hconstK : ∀ᶠ g in 𝓝 δinv, ∀ x ∈ K, I (g, x) = I (δinv, x) := by
    apply hK.eventually_forall_of_forall_eventually
    intro x _
    have hfix : IsLocallyConstant (fun p : G × G => I (δinv, p.2)) :=
      hI.comp_continuous (continuous_const.prodMk continuous_snd)
    filter_upwards [hI.eventually_eq (δinv, x), hfix.eventually_eq (δinv, x)] with p hp hp'
    exact hp.trans hp'.symm
  have hconst : ∀ᶠ g in 𝓝 δinv, ∀ x, I (g, x) = I (δinv, x) := by
    filter_upwards [hnearY, hconstK] with g hg hgc
    intro x
    by_cases hx : x ∈ K
    · exact hgc x hx
    · exact (not_ne_iff.mp fun h => hx (hsupport g hg x h)).trans
        (not_ne_iff.mp fun h => hx (hsupport δinv hδinvY x h)).symm
  obtain ⟨U, hUo, hδU, hU⟩ := hΘ μ
  have hnear : ∀ᶠ g in 𝓝 δinv, g ∈ U ∧ g⁻¹ ∈ Y ∧
      ∀ x, I (g, x) = I (δinv, x) :=
    Filter.Eventually.and (hUo.mem_nhds hδU) (hnearY.and hconst)
  obtain ⟨Ω, hΩsub, hΩo, hδΩ⟩ := mem_nhds_iff.mp hnear
  obtain ⟨S, hSc, hSo, hδS, hSΩ⟩ := exists_isCompact_isClopen_subset hΩo hδΩ
  let f := Hecke.TestFunction.characteristic hSo hSc
  have hfSupp : Function.support (f : G → ℂ) ⊆ Ω := by
    rw [Hecke.TestFunction.support_characteristic]
    exact hSΩ
  have hfTrace := hU f (fun g hg => (hΩsub (hfSupp hg)).1)
  have hfInteg : ∫ g, f g ∂μ = ((μ S).toReal : ℂ) := by
    change ∫ g, S.indicator (fun _ => (1 : ℂ)) g ∂μ = _
    rw [integral_indicator_const _ hSo.isClosed.measurableSet, Measure.real]
    simp
  have hfNonzero : (∫ g, f g ∂μ) ≠ 0 := by
    rw [hfInteg]
    exact Complex.ofReal_ne_zero.2
      (ENNReal.toReal_pos (hSo.isOpen.measure_pos μ ⟨δinv, hδS⟩).ne' hSc.measure_lt_top.ne).ne'
  let J (g x : G) : ℂ := f g * I (g, x)
  have hJc : Continuous (Function.uncurry J) :=
    (f.continuous.comp continuous_fst).mul hI.continuous
  have hJcs : HasCompactSupport (Function.uncurry J) := by
    apply HasCompactSupport.of_support_subset_isCompact
      ((Hecke.TestFunction.isCompact_support f).prod hK)
    intro p hp
    have hpi := mul_ne_zero_iff.mp (show f p.1 * I p ≠ 0 from hp)
    exact ⟨hpi.1, hsupport p.1 (hΩsub (hfSupp hpi.1)).2.1 p.2 hpi.2⟩
  suffices (∫ x, I (δinv, x) ∂μ) = Θ * twistedDistribution μ τ hτ.1 A.toLinearMap φ by
    simpa only [hIδ, b, c] using this
  apply mul_left_cancel₀ hfNonzero
  calc
    _ = ∫ g, f g * (∫ x, I (δinv, x) ∂μ) ∂μ := (integral_mul_const _ _).symm
    _ = ∫ g, (∫ x, J g x ∂μ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with g
      by_cases hg : f g = 0
      · simp [J, hg]
      · simp_rw [J, (hΩsub (hfSupp hg)).2.2, integral_const_mul]
    _ = ∫ x, (∫ g, J g x ∂μ) ∂μ := integral_integral_swap_of_hasCompactSupport hJc hJcs
    _ = ∫ x, b x * (ℓ : Module.Dual ℂ W) (τ (entrywiseAut σ n x)⁻¹
          (Hecke.integratedAction μ τ hτ.1.1 f (τ x v))) ∂μ := by
      congr 1 with x
      rw [show (ℓ : Module.Dual ℂ W) (τ (entrywiseAut σ n x)⁻¹
          (Hecke.integratedAction μ τ hτ.1.1 f (τ x v))) =
        ∫ g, f g * (ℓ : Module.Dual ℂ W) (τ (entrywiseAut σ n x)⁻¹ (τ g (τ x v))) ∂μ from
        Hecke.integratedAction_dual μ τ hτ.1.1 f (τ x v)
          ((ℓ : Module.Dual ℂ W).comp (τ (entrywiseAut σ n x)⁻¹)),
        ← integral_const_mul]
      congr 1 with g
      simp [J, I, c, mul_inv_rev, map_mul, Module.End.mul_apply, mul_left_comm]
    _ = twistedDistribution μ τ hτ.1 A.toLinearMap φ *
        twistedDistribution μ τ hτ.1 A.symm.toLinearMap f := by
      simpa only [hE.2.1, b] using windowed_average_integratedAction hn hτ hirr A v ℓ μ φ f
        (fun x => by rw [hE.2.1, hφ x])
    _ = _ := by rw [hfTrace]; ring

end Langlands.BaseChange
