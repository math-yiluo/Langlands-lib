import Langlands.Representation.RealReductive.KFiniteDensityLeftUnitStatement
import Mathlib.MeasureTheory.Integral.Prod

/-! # Proof of the compact density convolution identity -/

noncomputable section

open MeasureTheory

namespace Langlands.RealReductive

universe u v

set_option autoImplicit false

private theorem exists_compactDensityLeftUnitWeight {K : Type*} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
    (h : K → ℂ) (hh : Continuous h)
    (hW : (Submodule.span ℂ (Set.range fun a : K => fun k : K => h (a * k))).FG) :
    ∃ p : K → ℂ, Continuous p ∧
      (Submodule.span ℂ (Set.range fun a : K => fun k : K => p (a * k))).FG ∧
      ∀ k : K, (∫ x, p x * h (x⁻¹ * k) ∂μ) = h k := by
  let W := Submodule.span ℂ (Set.range fun a : K => fun k : K => h (a * k))
  let _ : FiniteDimensional ℂ W := (Submodule.fg_iff_finiteDimensional W).mp hW
  let translate (x : K) : W := ⟨fun k => h (x⁻¹ * k), Submodule.subset_span ⟨x⁻¹, rfl⟩⟩
  let coefficients : Module.Dual ℂ W →ₗ[ℂ] (K → ℂ) :=
    { toFun := fun ℓ x => ℓ (translate x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let q (k : K) : K → ℂ := fun x => h (x⁻¹ * k)
  let Q : Submodule ℂ (K → ℂ) := Submodule.span ℂ (Set.range q)
  let _ : FiniteDimensional ℂ Q := by
    apply Submodule.finiteDimensional_of_le (S₂ := LinearMap.range coefficients)
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨(LinearMap.proj k).comp W.subtype, rfl⟩
  have continuousQ {f : K → ℂ} (hf : f ∈ Q) : Continuous f := by
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨k, rfl⟩ := hf
      exact hh.comp (continuous_inv.mul continuous_const)
    | zero => exact continuous_const
    | add f g _ _ hf hg => exact hf.add hg
    | smul a f _ hf => exact continuous_const.smul hf
  have translateQ (a : K) {f : K → ℂ} (hf : f ∈ Q) : (fun x => f (a * x)) ∈ Q := by
    let L := LinearMap.funLeft ℂ ℂ (fun x : K => a * x)
    have hL : Q ≤ Q.comap L := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨k, rfl⟩
      change L (q k) ∈ Q
      apply Submodule.subset_span
      exact ⟨a⁻¹ * k, funext fun x => by simp [L, q, mul_assoc]⟩
    exact hL hf
  let starMap := (starLinearEquiv ℂ (A := K → ℂ)).toLinearMap
  let P := Q.map starMap
  have hP : P.FG := (Submodule.fg_iff_finiteDimensional Q).mpr inferInstance |>.map starMap
  let _ : FiniteDimensional ℂ P := (Submodule.fg_iff_finiteDimensional P).mp hP
  have continuousP (p : P) : Continuous p.val := by
    obtain ⟨f, hf, he⟩ := p.property
    rw [← he]
    exact (continuousQ hf).star
  have integrablePair (p : P) (f : Q) : Integrable (fun x => p.val x * f.val x) μ :=
    ((continuousP p).mul (continuousQ f.property)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let pairing : P →ₗ[ℂ] Module.Dual ℂ Q := LinearMap.mk₂ ℂ
    (fun p f => ∫ x, p.val x * f.val x ∂μ)
    (fun p p' f => by
      simp only [Submodule.coe_add, Pi.add_apply, add_mul]
      exact integral_add (integrablePair p f) (integrablePair p' f))
    (fun c p f => by simp only [SetLike.val_smul, Pi.smul_apply, smul_mul_assoc, integral_smul])
    (fun p f f' => by
      simp only [Submodule.coe_add, Pi.add_apply, mul_add]
      exact integral_add (integrablePair p f) (integrablePair p f'))
    (fun c p f => by simp only [SetLike.val_smul, Pi.smul_apply, mul_smul_comm, integral_smul])
  have injectivePairing : Function.Injective pairing := by
    apply LinearMap.ker_eq_bot.mp
    refine LinearMap.ker_eq_bot'.mpr fun p hp => ?_
    obtain ⟨f, hf, he⟩ := p.property
    let t : Q := ⟨f, hf⟩
    have hz : (∫ x, p.val x * t.val x ∂μ) = 0 :=
      DFunLike.congr_fun hp t
    apply Subtype.ext
    funext x
    change p.val x = 0
    by_contra hx
    have hfx : f x ≠ 0 := by
      intro hzero
      apply hx
      rw [← he]
      change star (f x) = 0
      rw [hzero, star_zero]
    have hpos : 0 < ∫ y, ‖f y‖ ^ 2 ∂μ :=
      ((continuousQ hf).norm.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
        (HasCompactSupport.of_compactSpace _) (fun y => sq_nonneg _) (pow_ne_zero _ (norm_ne_zero_iff.mpr hfx))
    have hreal := integral_re (integrablePair p t)
    rw [hz] at hreal
    have hnorm (y : K) : RCLike.re (p.val y * t.val y) = ‖f y‖ ^ 2 := by
      rw [← he]
      change (starRingEnd ℂ (f y) * f y).re = _
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simp_rw [hnorm] at hreal
    exact hpos.ne' (hreal.trans rfl)
  have hdim : Module.finrank ℂ P = Module.finrank ℂ (Module.Dual ℂ Q) := by
    rw [Subspace.dual_finrank_eq]
    let e := Submodule.equivMapOfInjective starMap
      (starLinearEquiv ℂ (A := K → ℂ)).injective Q
    have hrank := lift_rank_eq_of_equiv_equiv (starRingEnd ℂ) e.toAddEquiv
      (starRingAut (R := ℂ)).bijective (fun c z => e.map_smulₛₗ c z)
    simpa only [Module.finrank, Cardinal.toNat_lift] using
      congrArg Cardinal.toNat hrank.symm
  let evaluation : Module.Dual ℂ Q := (LinearMap.proj (1 : K)).comp Q.subtype
  obtain ⟨p, hp⟩ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp injectivePairing evaluation
  refine ⟨p.val, continuousP p, ?_, ?_⟩
  · apply (Submodule.fg_iff_finiteDimensional _).mpr
    apply Submodule.finiteDimensional_of_le (S₂ := P)
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, rfl⟩
    obtain ⟨f, hf, he⟩ := p.property
    refine ⟨fun x => f (a * x), translateQ a hf, funext fun x => ?_⟩
    exact congrFun he (a * x)
  · intro k
    let t : Q := ⟨q k, Submodule.subset_span ⟨k, rfl⟩⟩
    have ht : (∫ x, p.val x * h (x⁻¹ * k) ∂μ) = h ((1 : K)⁻¹ * k) :=
      DFunLike.congr_fun hp t
    simpa using ht

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

/-- A compact-finite density has a compact-finite left unit for convolution. -/
theorem kFiniteDensityLeftUnit (R : RealReductiveGroup 𝔸 G) :
    KFiniteDensityLeftUnitStatement R := by
  classical
  intro h hh
  let K := R.maximalCompact
  let _ := moduleNormedRing 𝔸
  let _ := moduleNormedAlgebra 𝔸
  let _ := R.expChartedSpace
  let _ : T2Space G := R.isEmbedding.t2Space
  let μ := R.maximalCompactHaar
  let hK : K → ℂ := fun k => h k
  obtain ⟨pK, hpK, hpFinite, hpair⟩ := exists_compactDensityLeftUnitWeight μ hK hh.1 hh.2
  let p (g : G) : ℂ := if hg : g ∈ K then pK ⟨g, hg⟩ else 0
  have hp (k : K) : p k = pK k := dite_eq_left k.property
  have hpDensity : R.IsKFiniteDensity p := by
    refine ⟨hpK.congr fun k => (hp k).symm, ?_⟩
    convert hpFinite using 3
    funext a k
    exact hp (a * k)
  refine ⟨p, hpDensity, ?_⟩
  ext f z
  change (R.densityOperator p (R.densityOperator h f) : G → ℂ) z =
    (R.densityOperator h f : G → ℂ) z
  rw [R.densityOperator_apply hpDensity.1, R.densityOperator_apply hh.1]
  simp_rw [R.densityOperator_apply hh.1, ← integral_const_mul]
  have hf : Continuous (f : G → ℂ) := (R.mem_smoothTestFunctions.mp f.property).1.continuous
  have hcont : Continuous fun t : K × K =>
      p t.1 * (h ((t.1⁻¹ * t.2 : K) : G) * (f : G → ℂ) (z * t.2)) :=
    (hpDensity.1.comp continuous_fst).mul
      ((hh.1.comp (continuous_fst.inv.mul continuous_snd)).mul
        (hf.comp (continuous_const.mul (continuous_subtype_val.comp continuous_snd))))
  change (∫ x : K, ∫ y : K, p x * (h y * (f : G → ℂ) ((z * x) * y)) ∂μ ∂μ) = _
  calc
    (∫ x : K, ∫ y : K, p x * (h y * (f : G → ℂ) ((z * x) * y)) ∂μ ∂μ) =
        ∫ x : K, ∫ k : K, p x * (h ((x⁻¹ * k : K) : G) * (f : G → ℂ) (z * k)) ∂μ ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simpa only [inv_mul_cancel_left, Subgroup.coe_mul, mul_assoc] using
        integral_mul_left_eq_self (μ := μ)
          (fun k : K => p x * (h ((x⁻¹ * k : K) : G) * (f : G → ℂ) (z * k))) x
    _ = ∫ k : K, ∫ x : K, p x * (h ((x⁻¹ * k : K) : G) * (f : G → ℂ) (z * k)) ∂μ ∂μ :=
      integral_integral_swap (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    _ = _ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
      change (∫ x : K, p x * (h ((x⁻¹ * k : K) : G) * (f : G → ℂ) (z * k)) ∂μ) =
        h k * (f : G → ℂ) (z * k)
      calc
        _ = (∫ x : K, p x * h ((x⁻¹ * k : K) : G) ∂μ) * (f : G → ℂ) (z * k) := by
          simpa only [mul_assoc] using integral_mul_const (μ := μ) ((f : G → ℂ) (z * k))
            (fun x : K => p x * h ((x⁻¹ * k : K) : G))
        _ = _ := by
          simp only [hp]
          exact congrArg (· * (f : G → ℂ) (z * k)) (hpair k)

end Langlands.RealReductive
