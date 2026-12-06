import Langlands.Shimura.Unitary.KottwitzSatakeUnipotentCounting
import Langlands.Shimura.Unitary.KottwitzSatakeDisplacementHaar
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # The unnormalized Satake coefficient and the regular orbital sum -/

noncomputable section

open NumberField MeasureTheory Topology
open scoped Classical TensorProduct ENNReal NNReal

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual LevelHecke Langlands.HarmonicAnalysis

variable {E : Type*} {K : Type*} {A : Type*}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {Φ : (E →+* ℝ) → (K →+* ℂ)} {hΦ : IsCMSection E K Φ}
variable {S : Type*} [Field S] [Algebra ℚ S]
variable {C : GeometricChart c θ} {e : S →ₐ[ℚ] PadicAlgCl p}
variable {J : Subgroup (σ.rationalInvolution.Points S)}
variable (I : IwasawaExponents (σ := σ) (c := c) (θ := θ) (S := S) hΦ C e J)

local notation "R" => S ⊗[ℚ] A
local notation "G" => σ.rationalInvolution.Points S
local notation "U" => upperUnipotentGroup C e

/-- The value of a Hecke function after left translation of an exponent-zero coset. -/
def IwasawaExponents.satakeCosetValue (F : LevelHeckeAlgebra ℚ J) (t : G)
    (q : I.zeroFibre) : ℚ :=
  F.val (t • q.val)

omit [IsScalarTower E K A] in
theorem IwasawaExponents.satakeCosetValue_finite (F : LevelHeckeAlgebra ℚ J) (t : G) :
    (Function.support (I.satakeCosetValue F t)).Finite := by
  have h : Function.Injective (fun q : I.zeroFibre => t • q.val) :=
    (MulAction.injective t).comp Subtype.val_injective
  exact F.val.hasFiniteSupport.preimage h.injOn

/-- Translating the exponent-zero cosets by a cocharacter point identifies
their Hecke sum with the coefficient before Satake normalization. -/
theorem IwasawaExponents.finsum_satakeCosetValue (F : LevelHeckeAlgebra ℚ J)
    {a : Cocharacter E n} {t : G} (ht : IsCocharacterPoint hΦ C e a t) :
    (∑ᶠ q : I.zeroFibre, I.satakeCosetValue F t q) = F.val.mapDomain I.exponent a := by
  let b : I.zeroFibre ≃ {q : G ⧸ J // I.exponent q = a} :=
    { toFun := fun q => ⟨t • q.val, by rw [I.exponent_smul_cocharacter ht, q.property, add_zero]⟩
      invFun := fun q =>
        ⟨t⁻¹ • q.val, by rw [I.exponent_smul_cocharacter ht.inv, q.property, neg_add_cancel]⟩
      left_inv := fun q => Subtype.ext (inv_smul_smul t q.val)
      right_inv := fun q => Subtype.ext (smul_inv_smul t q.val) }
  let Fv : G ⧸ J →₀ ℚ := F.val
  let s : Set (G ⧸ J) := {q | I.exponent q = a}
  change (∑ᶠ q : I.zeroFibre, Fv (b q).val) = Fv.mapDomain I.exponent a
  rw [finsum_comp_equiv b (f := fun q => Fv q.val)]
  change (∑ᶠ q : s, Fv q.val) = _
  rw [finsum_set_coe_eq_finsum_mem (f := (Fv : G ⧸ J → ℚ)) s, finsum_mem_def s (Fv : G ⧸ J → ℚ)]
  rw [finsum_eq_sum_of_support_subset _ (s := Fv.support)]
  · simp only [Finsupp.mapDomain_apply, Finsupp.sum, Finsupp.single_apply, Set.indicator, s,
      Set.mem_ofPred_eq]
    apply Finset.sum_congr rfl
    intro q _
    by_cases h : I.exponent q = a <;> simp [h]
  · intro q hq
    by_contra hnq
    have hz : Fv q = 0 := Finsupp.notMem_support_iff.mp hnq
    exact hq (by simp [Set.indicator, hz])

private theorem integral_count_eq_rat_finsum {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [Countable X] (g : X → ℚ) (hg : (Function.support g).Finite) :
    (∫ x, (g x : ℝ) ∂Measure.count) = Rat.cast (∑ᶠ x, g x) := by
  have hS : Function.support (fun x => (g x : ℝ)) = Function.support g := by
    ext x
    simp
  have hi : Integrable (fun x => (g x : ℝ)) Measure.count := by
    apply integrable_count_iff.mpr
    apply summable_of_ne_finset_zero (s := hg.toFinset)
    intro x hx
    have hz : g x = 0 := by simpa using hx
    simp [hz]
  rw [integral_countable hi]
  simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  have hgR : Function.HasFiniteSupport (fun x => (g x : ℝ)) := by
    change (Function.support (fun x => (g x : ℝ))).Finite
    rwa [hS]
  rw [tsum_eq_finsum hgR]
  exact ((Rat.castHom ℝ).map_finsum hg).symm

variable [CharZero S] [Module.Finite ℚ A]
variable [ValuativeRel S] [TopologicalSpace S] [IsNonarchimedeanLocalField S]
variable (hn : 0 < n) (f : BaseField p →ₐ[ℚ] S) (he : e.comp f = baseEmbedding p)

private local instance tensorTopology : TopologicalSpace R := moduleTopology S R
private local instance : IsModuleTopology S R := ⟨rfl⟩
private local instance : IsTopologicalRing R := IsModuleTopology.isTopologicalRing S R
private local instance : NontriviallyNormedField S := LocalGalois.localNormedField S
private local instance : MeasurableSpace U := borel U
private local instance : BorelSpace U := ⟨rfl⟩
private local instance : MeasurableSpace I.zeroFibre := ⊤

local notation "μ" => upperUnipotentHaar C e hn f he

include hn f he in
/-- At a regular diagonal point the orbital integrand has finite support on
the exponent-zero cosets. Its sum multiplied by the displacement modulus is
the unnormalized Satake sum. -/
theorem IwasawaExponents.satakeCosetValue_eq_orbitalValue
    (hJ : IsOpen (J : Set G)) (hJc : IsCompact (J : Set G))
    (F : LevelHeckeAlgebra ℚ J) (t : G) (ht : IsRegularDiagonalPoint (C := C) (e := e) t) :
    (Function.support (fun q : I.zeroFibre => orbitalValue F t q.val)).Finite ∧
      Rat.cast (∑ᶠ q : I.zeroFibre, I.satakeCosetValue F t q) =
        (distribHaarChar S (LinearEquiv.det (gradedUpperSkewDisplacementEquiv C e t ht)) : ℝ) *
          Rat.cast (∑ᶠ q : I.zeroFibre, orbitalValue F t q.val) := by
  let π := I.upperUnipotentQuotient
  let D := upperUnipotentCommutator C e t ht.diagonal
  let m := distribHaarChar S (LinearEquiv.det (gradedUpperSkewDisplacementEquiv C e t ht))
  let cJ := (μ) (Subtype.val ⁻¹' (J : Set G))
  let φ := I.satakeCosetValue F t
  let ψ := fun q : I.zeroFibre => orbitalValue F t q.val
  let : Countable I.zeroFibre := I.zeroFibre_countable hn f he hJ
  have hπ : Measurable π := I.measurable_upperUnipotentQuotient hn f he hJ
  have hD : Measurable D := by
    change Measurable (fun u : U => (⟨t⁻¹ * (u : G)⁻¹ * t * (u : G), _⟩ : U))
    exact ((((continuous_const.mul continuous_subtype_val.inv).mul continuous_const).mul
      continuous_subtype_val).subtype_mk _).measurable
  have hrel (u : U) : ψ (π u) = φ (π (D u)) := by
    change orbitalValue F t ((u : G) : G ⧸ J) = F.val (t • ((D u : G) : G ⧸ J))
    rw [orbitalValue_mk, MulAction.Quotient.smul_mk, smul_eq_mul]
    congr 2
    change (u : G)⁻¹ * t * (u : G) = t * (t⁻¹ * (u : G)⁻¹ * t * (u : G))
    group
  have hc : 0 < cJ ∧ cJ < ∞ := upperUnipotentLevel_measure_pos_lt_top (J := J) hn f he hJ hJc
  have hπmap : (μ).map π = cJ • Measure.count := I.map_upperUnipotentQuotient hn f he hJ
  have hDmap : (μ).map D = (↑m⁻¹ : ℝ≥0∞) • μ :=
    map_upperUnipotentCommutator C e hn f he t ht
  have hcompmap : (μ).map (π ∘ D) = (↑m⁻¹ : ℝ≥0∞) • (cJ • Measure.count) := by
    rw [← Measure.map_map hπ hD, hDmap, Measure.map_smul _ hπ.aemeasurable, hπmap]
  have hφ : (Function.support φ).Finite := I.satakeCosetValue_finite F t
  have hψ : (Function.support ψ).Finite := by
    have hpre : π ⁻¹' Function.support ψ = (π ∘ D) ⁻¹' Function.support φ := by
      ext u
      change ψ (π u) ≠ 0 ↔ φ (π (D u)) ≠ 0
      rw [hrel]
    have hcount : cJ * Measure.count (Function.support ψ) =
        (↑m⁻¹ : ℝ≥0∞) * (cJ * Measure.count (Function.support φ)) := by
      calc
        _ = (μ).map π (Function.support ψ) := by rw [hπmap, Measure.smul_apply, smul_eq_mul]
        _ = (μ).map (π ∘ D) (Function.support φ) := by
          rw [Measure.map_apply hπ MeasurableSet.of_discrete,
            Measure.map_apply (hπ.comp hD) MeasurableSet.of_discrete, hpre]
        _ = _ := by simp only [hcompmap, Measure.smul_apply, smul_eq_mul]
    apply Measure.count_apply_lt_top.mp
    by_contra! h
    rw [top_unique h, ENNReal.mul_top hc.1.ne'] at hcount
    exact (ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.mul_lt_top hc.2 (Measure.count_apply_lt_top.mpr hφ))).ne hcount.symm
  have hint :
      (∫ q, (ψ q : ℝ) ∂(μ).map π) = ∫ q, (φ q : ℝ) ∂(μ).map (π ∘ D) := by
    rw [integral_map_of_stronglyMeasurable hπ (measurable_of_countable _).stronglyMeasurable,
      integral_map_of_stronglyMeasurable (hπ.comp hD) (measurable_of_countable _).stronglyMeasurable]
    simp only [hrel, Function.comp_apply]
  rw [hπmap, hcompmap, integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_count_eq_rat_finsum ψ hψ, integral_count_eq_rat_finsum φ hφ] at hint
  have hdiv : Rat.cast (∑ᶠ q, ψ q) = (m : ℝ)⁻¹ * Rat.cast (∑ᶠ q, φ q) := by
    apply mul_left_cancel₀ (ENNReal.toReal_pos hc.1.ne' hc.2.ne).ne'
    simpa only [smul_eq_mul, ENNReal.coe_toReal, NNReal.coe_inv, mul_left_comm (m : ℝ)⁻¹]
      using hint
  have hm : (m : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr distribHaarChar_pos.ne'
  refine ⟨hψ, ?_⟩
  change Rat.cast (∑ᶠ q, φ q) = (m : ℝ) * Rat.cast (∑ᶠ q, ψ q)
  rw [hdiv, ← mul_assoc, mul_inv_cancel₀ hm, one_mul]

end Langlands.Shimura.KottwitzLocal
