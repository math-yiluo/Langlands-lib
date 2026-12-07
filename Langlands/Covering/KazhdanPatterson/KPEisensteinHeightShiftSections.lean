import Langlands.Covering.GenuineBorelIwasawaHeightSmooth
import Langlands.Covering.GenuineBorelUnipotentSplitting
import Langlands.Covering.KazhdanPatterson.KPEisensteinSeries
import Langlands.Global.ArchimedeanCharacterMultiplier
import Langlands.Global.AdelicGLInverseTranspose
import Langlands.Global.AdelicGLStandardCompact

/-!
# Height-shift multipliers of Kazhdan–Patterson inducing sections

For `a ∈ GL_r(𝔸_K)` the increments `log ‖tⱼ(g a)‖ - log ‖tⱼ(g)‖` of the logarithmic Iwasawa
norms are left invariant under the adelic upper triangular group, right invariant under an open
subgroup of the finite adelic group, and smooth on archimedean slices. Multiplying a
Kazhdan–Patterson inducing section by a smooth function of these increments therefore gives an
inducing section for the same character.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v

open Filter NumberField
open scoped NNReal Manifold Matrix.Norms.Operator Topology

namespace Langlands.Covering.GenuineAutomorphic

open Langlands.GeneralLinear Langlands.Global PrimitiveAdelicHeight
open scoped Classical ContDiff

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}

/-- Right multiplication by an archimedean element only changes the archimedean factor. -/
theorem adelicGL_mul_ofInfinite_eq_pair (g : AdelicGL K r) (x : InfiniteAdelicGL K r) :
    g * AdelicGL.ofInfinite K r x =
      AdelicGL.pair K r (AdelicGL.infinite K r g * x) (AdelicGL.finite K r g) := by
  refine AdelicGL.ext_infinite_finite K r ?_ ?_ <;> simp

/-- Left multiplication by an upper triangular adelic matrix adds the logarithm of the norm of
its diagonal entry to the logarithmic Iwasawa norm. -/
theorem log_iwasawaNorm_mul_left (b : upperTriangularSubgroup r (Adeles K)) (g : AdelicGL K r)
    (j : Fin r) :
    Real.log (((iwasawaNorm K r j ((b : AdelicGL K r) * g) : ℝ≥0ˣ) : ℝ≥0) : ℝ) =
      Real.log (((upperTriangularNorm K r j b : ℝ≥0ˣ) : ℝ≥0) : ℝ) +
        Real.log (((iwasawaNorm K r j g : ℝ≥0ˣ) : ℝ≥0) : ℝ) := by
  rw [iwasawaNorm_mul_left, Units.val_mul, NNReal.coe_mul, Real.log_mul]
  · exact NNReal.coe_ne_zero.mpr (Units.ne_zero _)
  · exact NNReal.coe_ne_zero.mpr (Units.ne_zero _)

/-- The increments `log ‖tⱼ(g a)‖ - log ‖tⱼ(g)‖` are left invariant under the adelic upper
triangular group. -/
theorem iwasawaHeightShift_mul_left (a : AdelicGL K r) {b : AdelicGL K r}
    (hb : b.val.IsUpperTriangular) (g : AdelicGL K r) (j : Fin r) :
    Real.log (((iwasawaNorm K r j (b * g * a) : ℝ≥0ˣ) : ℝ≥0) : ℝ) -
        Real.log (((iwasawaNorm K r j (b * g) : ℝ≥0ˣ) : ℝ≥0) : ℝ) =
      Real.log (((iwasawaNorm K r j (g * a) : ℝ≥0ˣ) : ℝ≥0) : ℝ) -
        Real.log (((iwasawaNorm K r j g : ℝ≥0ˣ) : ℝ≥0) : ℝ) := by
  have h₁ := log_iwasawaNorm_mul_left (K := K) ⟨b, hb⟩ (g * a) j
  have h₂ := log_iwasawaNorm_mul_left (K := K) ⟨b, hb⟩ g j
  simp only at h₁ h₂
  rw [mul_assoc, h₁, h₂]
  ring

/-- Right multiplication by the standard maximal compact subgroup does not change the Iwasawa
norms. -/
theorem iwasawaNorm_mul_of_mem_standardCompact {k : AdelicGL K r}
    (hk : k ∈ standardCompact K r) (g : AdelicGL K r) (j : Fin r) :
    iwasawaNorm K r j (g * k) = iwasawaNorm K r j g :=
  iwasawaNorm_mul_right K r j g ⟨k, hk⟩

/-- An adelic matrix with trivial archimedean component and integral finite component lies in
the standard maximal compact subgroup. -/
theorem mem_standardCompact_of_infinite_eq_one {k : AdelicGL K r}
    (hk : AdelicGL.infinite K r k = 1)
    (hf : AdelicGL.finite K r k ∈ FiniteAdelicGL.standardIntegral K r) :
    k ∈ standardCompact K r := by
  rw [mem_standardCompact_iff]
  exact ⟨by rw [hk]; exact one_mem _, hf⟩

variable {E : Type v} [Group E] [TopologicalSpace E] {p : E →* AdelicGL K r}

/-- A smooth function of the height increments is continuous on `E` when `p` is. -/
theorem continuous_iwasawaHeightShiftProfile (hp : Continuous p)
    {χ0 : (Fin r → ℝ) → ℂ} (hχ0 : Continuous χ0) (a : AdelicGL K r) :
    Continuous (fun e : E => χ0 (fun j =>
      Real.log (((iwasawaNorm K r j (p e * a) : ℝ≥0ˣ) : ℝ≥0) : ℝ) -
        Real.log (((iwasawaNorm K r j (p e) : ℝ≥0ˣ) : ℝ≥0) : ℝ))) := by
  have hlog (j : Fin r) : Continuous (fun g : AdelicGL K r =>
      Real.log (((iwasawaNorm K r j g : ℝ≥0ˣ) : ℝ≥0) : ℝ)) := by
    have hnorm : Continuous (fun g : AdelicGL K r =>
        (((iwasawaNorm K r j g : ℝ≥0ˣ) : ℝ≥0) : ℝ)) :=
      NNReal.continuous_coe.comp (Units.continuous_val.comp (continuous_iwasawaNorm K r j))
    exact hnorm.log fun g => NNReal.coe_ne_zero.mpr (iwasawaNorm K r j g).ne_zero
  apply hχ0.comp
  apply continuous_pi
  intro j
  exact ((hlog j).comp (hp.mul continuous_const)).sub ((hlog j).comp hp)

set_option synthInstance.maxSize 256 in
/-- The product of a smooth function of the height increments with an archimedean-smooth
function is archimedean-smooth: its slice at `e` is the product of the slice of the second
factor with the translate by the archimedean component of `p e` of the smooth profile
`iwasawaHeightShiftProfile_mem_smoothFunctions`. -/
theorem IsArchimedeanSmooth.iwasawaHeightShiftProfile_mul {χ0 : (Fin r → ℝ) → ℂ}
    (hχ0 : ContDiff ℝ ∞ χ0) (a : AdelicGL K r) {f : E → ℂ} (hf : IsArchimedeanSmooth p f) :
    IsArchimedeanSmooth p (fun e : E => χ0 (fun j =>
      Real.log (((iwasawaNorm K r j (p e * a) : ℝ≥0ˣ) : ℝ≥0) : ℝ) -
        Real.log (((iwasawaNorm K r j (p e) : ℝ≥0ˣ) : ℝ≥0) : ℝ)) * f e) := by
  intro e
  obtain ⟨k, hk⟩ := hf e
  let c := AdelicGL.infinite K r (p e)
  let b := AdelicGL.finite K r (p e)
  let k₀ : InfiniteAdelicGL K r → ℂ := fun x => χ0 (fun j =>
    Real.log (((iwasawaNorm K r j (AdelicGL.pair K r x b * a) : ℝ≥0ˣ) : ℝ≥0) : ℝ) -
      Real.log (((iwasawaNorm K r j (AdelicGL.pair K r x b) : ℝ≥0ˣ) : ℝ≥0) : ℝ))
  have hk₀ : k₀ ∈ ArchimedeanGL.smoothFunctions K r :=
    iwasawaHeightShiftProfile_mem_smoothFunctions χ0 hχ0 a b
  have hk₁ : (fun x => k₀ (c * x)) ∈ ArchimedeanGL.smoothFunctions K r := by
    change ContMDiff 𝓘(ℝ, ArchimedeanMatrix K r) 𝓘(ℝ, ℂ) ∞
      (fun x : ArchimedeanGL K r => k₀ (c * (archimedeanGLCoordinates K r).symm x))
    have hg : ContMDiff 𝓘(ℝ, ArchimedeanMatrix K r) 𝓘(ℝ, ArchimedeanMatrix K r) ∞
        (fun x : ArchimedeanGL K r => archimedeanGLCoordinates K r c * x) :=
      contMDiff_const.mul contMDiff_id
    simpa only [Function.comp_def, map_mul, ContinuousMulEquiv.symm_apply_apply] using
      hk₀.comp hg
  refine ⟨⟨fun x => k₀ (c * x) * k.val x,
    ArchimedeanGL.mul_mem_smoothFunctions ⟨_, hk₁⟩ k⟩, ?_⟩
  filter_upwards [hk] with y hy x hx
  change _ * f (e * y) = k₀ (c * x) * k.val x
  rw [hy x hx, map_mul, hx, adelicGL_mul_ofInfinite_eq_pair]

/-- The product of a function of the height increments with a function of finite level has
finite level: near the identity, an element with trivial archimedean component maps into the
standard maximal compact subgroup and into its conjugate by `a`, which leave the Iwasawa norms
unchanged. -/
theorem HasFiniteLevel.iwasawaHeightShiftProfile_mul (hp : Continuous p)
    (χ0 : (Fin r → ℝ) → ℂ) (a : AdelicGL K r) {f : E → ℂ} (hf : HasFiniteLevel p f) :
    HasFiniteLevel p (fun e : E => χ0 (fun j =>
      Real.log (((iwasawaNorm K r j (p e * a) : ℝ≥0ˣ) : ℝ≥0) : ℝ) -
        Real.log (((iwasawaNorm K r j (p e) : ℝ≥0ˣ) : ℝ≥0) : ℝ)) * f e) := by
  let S := FiniteAdelicGL.standardIntegral K r
  have hS : (S : Set (FiniteAdelicGL K r)) ∈ 𝓝 (AdelicGL.finite K r 1) := by
    rw [map_one]
    exact S.isOpen.mem_nhds S.one_mem
  have h₁ : ∀ᶠ y in 𝓝 (1 : E), AdelicGL.finite K r (p y) ∈ S := by
    have hc : Continuous (fun y : E => AdelicGL.finite K r (p y)) :=
      (AdelicGL.finite K r).continuous.comp hp
    have := hc.continuousAt (x := 1)
    rw [ContinuousAt, map_one] at this
    exact this hS
  have h₂ : ∀ᶠ y in 𝓝 (1 : E), AdelicGL.finite K r (a⁻¹ * p y * a) ∈ S := by
    have hc : Continuous (fun y : E => AdelicGL.finite K r (a⁻¹ * p y * a)) :=
      (AdelicGL.finite K r).continuous.comp ((continuous_const.mul hp).mul continuous_const)
    have := hc.continuousAt (x := 1)
    rw [ContinuousAt, map_one, mul_one, inv_mul_cancel] at this
    exact this hS
  filter_upwards [hf, h₁, h₂] with y hy hy₁ hy₂ hyinf e
  have hk₁ : p y ∈ standardCompact K r := mem_standardCompact_of_infinite_eq_one hyinf hy₁
  have hk₂ : a⁻¹ * p y * a ∈ standardCompact K r := by
    refine mem_standardCompact_of_infinite_eq_one ?_ hy₂
    simp [map_mul, map_inv, hyinf]
  have hya : p e * p y * a = p e * a * (a⁻¹ * p y * a) := by group
  simp only [map_mul]
  rw [hy hyinf e, hya]
  simp only [iwasawaNorm_mul_of_mem_standardCompact hk₁,
    iwasawaNorm_mul_of_mem_standardCompact hk₂]

omit [TopologicalSpace E] in
/-- A function of the height increments is left invariant under every element of `E` whose
image is upper triangular. -/
theorem iwasawaHeightShiftProfile_mul_left (χ0 : (Fin r → ℝ) → ℂ) (a : AdelicGL K r) {e' : E}
    (he' : (p e').val.IsUpperTriangular) (e : E) :
    χ0 (fun j => Real.log (((iwasawaNorm K r j (p (e' * e) * a) : ℝ≥0ˣ) : ℝ≥0) : ℝ) -
        Real.log (((iwasawaNorm K r j (p (e' * e)) : ℝ≥0ˣ) : ℝ≥0) : ℝ)) =
      χ0 (fun j => Real.log (((iwasawaNorm K r j (p e * a) : ℝ≥0ˣ) : ℝ≥0) : ℝ) -
        Real.log (((iwasawaNorm K r j (p e) : ℝ≥0ˣ) : ℝ≥0) : ℝ)) := by
  congr 1
  funext j
  rw [map_mul]
  exact iwasawaHeightShift_mul_left a he' (p e) j

end Langlands.Covering.GenuineAutomorphic

namespace Langlands.KazhdanPatterson

open Langlands.GeneralLinear Langlands.Global PrimitiveAdelicHeight
open Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe w

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)

/-- **Height-shift multipliers of inducing sections.** For an inducing section `f`, an adelic
matrix `a` and a smooth `χ0 : ℝʳ → ℂ`, the function
`e ↦ χ0 (log ‖t(p(e) a)‖ - log ‖t(p(e))‖) f(e)`, with `t` the Iwasawa diagonal, is an inducing
section for the same character. -/
theorem iwasawaHeightShiftProfile_mul_mem_kpEisensteinSections
    {ω : kpPowerCenterPreimage D c →* ℂˣ} {f : D.cocycle.Extension → ℂ}
    (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω) {χ0 : (Fin r → ℝ) → ℂ}
    (hχ0 : ContDiff ℝ (⊤ : ℕ∞) χ0) (a : AdelicGL K r) :
    (fun e => χ0 (fun j =>
      Real.log (((iwasawaNorm K r j (kpNumberFieldAdelicProjection D e * a) : ℝ≥0ˣ) : ℝ≥0) :
        ℝ) -
        Real.log (((iwasawaNorm K r j (kpNumberFieldAdelicProjection D e) : ℝ≥0ˣ) : ℝ≥0) :
          ℝ)) * f e) ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω := by
  let := D.adelicTopology
  let p := kpNumberFieldAdelicProjection D
  let U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
  have hp : Continuous p := kpNumberFieldAdelicProjection_continuous D hOpen hπ
  obtain ⟨hi, ht⟩ := Submodule.mem_inf.mp hf
  obtain ⟨hc, hs, hl, hm, hu⟩ :=
    (mem_borelInducedFunctions p U _ (kpPowerCenterPreimage_le_borelPreimage D c) ω f).mp hi
  refine Submodule.mem_inf.mpr ⟨(mem_borelInducedFunctions p U _ _ ω _).mpr
    ⟨(continuous_iwasawaHeightShiftProfile hp hχ0.continuous a).mul hc,
      hs.iwasawaHeightShiftProfile_mul hχ0 a, hl.iwasawaHeightShiftProfile_mul hp χ0 a,
      fun m e => ?_, fun h x e => ?_⟩, ?_⟩
  · have hb : (p (m : D.cocycle.Extension)).val.IsUpperTriangular :=
      (BlockShape.singletons_mem_parabolic_iff _ _).mp
        (kpPowerCenterPreimage_le_borelPreimage D c m.2)
    change χ0 _ * f (m * e) = _ * (χ0 _ * f e)
    rw [iwasawaHeightShiftProfile_mul_left χ0 a hb e, hm m e]
    ring
  · have hb : (p (U.lift h x)).val.IsUpperTriangular := by
      rw [show x = Multiplicative.ofAdd (Multiplicative.toAdd x) from rfl,
        U.isUnipotentLift h (Multiplicative.toAdd x)]
      exact (blockUnipotent_mem_upperUnipotent h _).1
    change χ0 _ * f (U.lift h x * e) = χ0 _ * f e
    rw [iwasawaHeightShiftProfile_mul_left χ0 a hb e, hu h x e]
  · apply (mem_rationalTorusInvariantFunctions σ _).mpr
    intro t e
    have hb : (p (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K t))).val.IsUpperTriangular := by
      intro i j hij
      have hij' : i ≠ j := (ne_of_lt (show j < i from hij)).symm
      change (kpNumberFieldAdelicProjection D _) i j = 0
      rw [hσ, AdelicGL.rational_apply, GroupScheme.GeneralLinear.diagonalMatrixUnits_val,
        Matrix.diagonal_apply_ne _ hij', map_zero]
    change χ0 _ * f (σ _ * e) = χ0 _ * f e
    rw [iwasawaHeightShiftProfile_mul_left χ0 a hb e,
      (mem_rationalTorusInvariantFunctions σ f).mp ht t e]

end Langlands.KazhdanPatterson
