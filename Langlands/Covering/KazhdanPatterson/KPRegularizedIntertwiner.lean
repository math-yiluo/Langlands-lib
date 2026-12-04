import Langlands.Covering.KazhdanPatterson.KPSimpleBruhatTorus
import Langlands.Covering.KazhdanPatterson.KPRegularizedIntegral

/-! # The regularized intertwining operator of a simple reflection -/

noncomputable section

open MeasureTheory
open scoped NNReal Topology

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation simpleReflection upperUnipotent)
open GeneralLinear.Iwasawa (diagonalUnits)
open GeneralLinear.PositiveSpherical (transvectionUnit lt_of_succ ne_of_succ simpleRootUnique)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

local notation "‖" x "‖ₐ" => LocalField.residueNormalizedAbsoluteValue F x

/-! ### Balls of the residue-normalized absolute value -/

section Balls

/-- The residue-normalized absolute value is monotone in the valuation. -/
theorem residueAbs_le_of_valuation_le {x y : F}
    (h : ValuativeRel.valuation F x ≤ ValuativeRel.valuation F y) : ‖x‖ₐ ≤ ‖y‖ₐ := by
  have hq : (1 : ℝ≥0) < (LocalField.residueCardinality F : ℝ≥0) := by
    exact_mod_cast LocalField.residueCardinality_gt_one F
  change (WithZeroMulInt.toNNReal hq.ne_zero
      (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F
        (ValuativeRel.valuation F x)) : ℝ) ≤
    (WithZeroMulInt.toNNReal hq.ne_zero
      (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F
        (ValuativeRel.valuation F y)) : ℝ)
  exact NNReal.coe_le_coe.mpr ((WithZeroMulInt.toNNReal_strictMono hq).monotone
    ((IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F).strictMono.monotone h))

/-- Every neighbourhood of zero contains a closed ball of positive radius. -/
theorem exists_residueAbs_le_subset {U : Set F} (hU : U ∈ 𝓝 (0 : F)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : F, ‖x‖ₐ ≤ δ → x ∈ U := by
  obtain ⟨γ, hγ0, hγ⟩ := (IsValuativeTopology.hasBasis_nhds_zero' F).mem_iff.mp hU
  obtain ⟨x₀, hx₀⟩ := ValuativeRel.valuation_surjective (K := F) γ
  have hx₀0 : x₀ ≠ 0 := by
    rintro rfl
    rw [map_zero] at hx₀
    exact hγ0 hx₀.symm
  have hpos : 0 < ‖x₀‖ₐ := (AbsoluteValue.pos_iff _).mpr hx₀0
  refine ⟨‖x₀‖ₐ / 2, half_pos hpos, fun x hx => hγ ?_⟩
  change ValuativeRel.valuation F x < γ
  rw [← hx₀]
  by_contra hcon
  have h := residueAbs_le_of_valuation_le (not_lt.mp hcon)
  linarith

end Balls

/-! ### The integrand of a simple reflection -/

section Simple

variable {m n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0) {k k' : Fin (m + 1)} (hk : k.val + 1 = k'.val)

variable (D) in
/-- The conjugates `x⁻¹ (1 + e E_{k k'})~ x` lie in a given open subgroup for all `e` in a ball
of positive radius. -/
theorem exists_ball_conj_kpTransvectionLift_mem (x : σ.Extension)
    (K : letI := D.topology; OpenSubgroup σ.Extension) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e : F, ‖e‖ₐ ≤ δ → x⁻¹ * kpTransvectionLift σ hn hk e * x ∈ K := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  have hc : Continuous fun e : F => x⁻¹ * kpTransvectionLift σ hn hk e * x :=
    (continuous_const.mul (continuous_kpTransvectionLift D hn hk)).mul continuous_const
  have h0 : x⁻¹ * kpTransvectionLift σ hn hk 0 * x ∈ (K : Set σ.Extension) := by
    rw [kpTransvectionLift_zero, mul_one, inv_mul_cancel]
    exact one_mem K
  obtain ⟨δ, hδ, h⟩ := exists_residueAbs_le_subset
    (hc.continuousAt.preimage_mem_nhds (K.isOpen.mem_nhds h0))
  exact ⟨δ, hδ, fun e he => h e he⟩

namespace KPPrincipalSeriesCharacter

variable (P : KPPrincipalSeriesCharacter σ D ε)

/-- The integrand `s ↦ S_f(g⁻¹ (1 + s E_{k k'})~ x)` of the intertwining integral of a lift `g` of
a simple reflection. -/
def simpleIntegrand (g : σ.Extension) (f : letI := D.topology; (P.principalSeries hn).obj)
    (x : σ.Extension) (s : F) : ℂ :=
  P.scalarValue hn f (g⁻¹ * kpTransvectionLift σ hn hk s * x)

/-- The integrand is invariant under translation by a ball. -/
theorem simpleIntegrand_uniform (g : σ.Extension)
    (f : letI := D.topology; (P.principalSeries hn).obj) (x : σ.Extension) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s e : F, ‖e‖ₐ ≤ δ →
      P.simpleIntegrand hn hk g f x (s + e) = P.simpleIntegrand hn hk g f x s := by
  obtain ⟨K, hK⟩ := P.scalarValue_exists_openSubgroup hn f
  obtain ⟨δ, hδ, h⟩ := exists_ball_conj_kpTransvectionLift_mem D hn hk x K
  refine ⟨δ, hδ, fun s e he => ?_⟩
  have hfac : g⁻¹ * kpTransvectionLift σ hn hk (s + e) * x =
      (g⁻¹ * kpTransvectionLift σ hn hk s * x) * (x⁻¹ * kpTransvectionLift σ hn hk e * x) := by
    rw [kpTransvectionLift_add]
    group
  simp only [simpleIntegrand]
  rw [hfac]
  exact hK ⟨_, h e he⟩ _

/-- Far out, the integrand is the scalar value at the middle factor `T(s)` of the factorization
`kpSimpleBruhat_eq`: `S_f(g⁻¹ ũ(s) x) = S_f(T(s) x)` for large `|s|`. -/
theorem exists_simpleIntegrand_eq_bruhatTorus (g : σ.Extension)
    (f : letI := D.topology; (P.principalSeries hn).obj) (x : σ.Extension) :
    ∃ R : ℝ, 0 < R ∧ ∀ s : F, R < ‖s‖ₐ →
      P.simpleIntegrand hn hk g f x s = P.scalarValue hn f (kpSimpleBruhatTorus hn hk g s * x) := by
  obtain ⟨K, hK⟩ := P.scalarValue_exists_openSubgroup hn f
  obtain ⟨δ, hδ, h⟩ := exists_ball_conj_kpTransvectionLift_mem D hn hk (g * x) K
  refine ⟨δ⁻¹, inv_pos.mpr hδ, fun s hs => ?_⟩
  have hs' : ‖s⁻¹‖ₐ ≤ δ := by
    rw [map_inv₀]
    exact inv_le_of_inv_le₀ hδ hs.le
  have hu : kpTransvectionLift σ hn hk s⁻¹ ∈ kpWhittakerSubgroup σ D hn :=
    kpUpperUnipotentLift_mem σ D hn _
  have hfac : g⁻¹ * kpTransvectionLift σ hn hk s * x =
      kpTransvectionLift σ hn hk s⁻¹ * ((kpSimpleBruhatTorus hn hk g s * x) *
        ((g * x)⁻¹ * kpTransvectionLift σ hn hk s⁻¹ * (g * x))) := by
    rw [kpSimpleBruhat_eq hn hk g s]
    group
  simp only [simpleIntegrand]
  rw [hfac, P.scalarValue_unipotent_mul hn f hu]
  exact hK ⟨_, h _ hs'⟩ _

variable {g : σ.Extension} (hg : projection σ g = permutation (m + 1) F (simpleReflection k k'))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t v : Fin (m + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)

/-- The central element `z_y` of the covered torus, as an element of the inducing subgroup. -/
def simpleCenterElement (y : Fˣ) : P.subgroup :=
  ⟨kpSimpleCenter hg H c hA hσ y, P.maximal.center_le (kpSimpleCenter hg H c hA hσ y).property⟩

/-- The multiplier `κ(y) = δ^{1/2}(z_y) ω(z_y)` by which the integrand is homogeneous far out. -/
def simpleMultiplier (y : Fˣ) : ℂ :=
  (((kpTorusHalfModulus σ D hn (P.simpleCenterElement hg H c hA hσ y) : ℝ≥0) : ℝ) : ℂ) *
    (P.character (P.simpleCenterElement hg H c hA hσ y) : ℂ)

include hk in
/-- The integrand is regularizable with multiplier `κ`. -/
theorem isKPRegularizable_simpleIntegrand (f : letI := D.topology; (P.principalSeries hn).obj)
    (x : σ.Extension) :
    IsKPRegularizable n (P.simpleMultiplier hn hg H c hA hσ) (P.simpleIntegrand hn hk g f x) := by
  refine ⟨P.simpleIntegrand_uniform hn hk g f x, ?_⟩
  obtain ⟨R, hR, hfar⟩ := P.exists_simpleIntegrand_eq_bruhatTorus hn hk g f x
  refine ⟨R, fun s y hs hys => ?_⟩
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [map_zero] at hs
    exact absurd hs (not_lt.mpr hR.le)
  rw [hfar _ hys, hfar _ hs]
  have hT := kpSimpleBruhatTorus_pow_mul hn hk hg H c hA hσ y (Units.mk0 s hs0)
  rw [Units.val_mk0] at hT
  rw [hT, mul_assoc]
  exact P.scalarValue_mul hn f (P.simpleCenterElement hg H c hA hσ y) _

include hg in
/-- Left translation by the lifted upper unipotent group translates the integrand. -/
theorem simpleIntegrand_unipotent_mul (f : letI := D.topology; (P.principalSeries hn).obj)
    {u : σ.Extension} (hu : u ∈ kpWhittakerSubgroup σ D hn) (y : σ.Extension) :
    P.simpleIntegrand hn hk g f (u * y) =
      fun s => P.simpleIntegrand hn hk g f y (s + (projection σ u) k k') := by
  have hv : projection σ u ∈ upperUnipotent (m + 1) F :=
    kpParabolicRadical_projection_mem_upperUnipotent σ D hn _ hu
  have hu' : kpUpperUnipotentLift σ hn ⟨projection σ u, hv⟩ = u :=
    kpUpperUnipotentLift_projection σ D hn hu hv
  have hT : ∀ d : F, transvectionUnit k k' (ne_of_succ hk) d ∈ upperUnipotent (m + 1) F :=
    fun d => GeneralLinear.PositiveSpherical.transvectionUnit_mem_upperUnipotent (lt_of_succ hk) d
  funext c
  rw [add_comm c]
  let N := transvectionUnit k k' (ne_of_succ hk) c * projection σ u *
    (transvectionUnit k k' (ne_of_succ hk) ((projection σ u) k k' + c))⁻¹
  have hN : N ∈ upperUnipotent (m + 1) F := mul_mem (mul_mem (hT c) hv) (inv_mem (hT _))
  have hconj : (permutation (m + 1) F (simpleReflection k k'))⁻¹ * N *
      permutation (m + 1) F (simpleReflection k k') ∈ upperUnipotent (m + 1) F :=
    GeneralLinear.PositiveSpherical.permutation_inv_conj_mem_upperUnipotent_of_entry hk hN
      (GeneralLinear.PositiveSpherical.transvection_conj_entry hk hv c)
  have hfac : kpTransvectionLift σ hn hk c * u = kpUpperUnipotentLift σ hn ⟨N, hN⟩ *
      kpTransvectionLift σ hn hk ((projection σ u) k k' + c) := by
    conv_lhs => rw [← hu']
    rw [kpTransvectionLift, kpTransvectionLift, ← map_mul, ← map_mul]
    refine congrArg (kpUpperUnipotentLift σ hn) (Subtype.ext ?_)
    change transvectionUnit k k' (ne_of_succ hk) c * projection σ u =
      N * transvectionUnit k k' (ne_of_succ hk) ((projection σ u) k k' + c)
    simp only [N]
    group
  have hx : projection σ g⁻¹ * N * (projection σ g⁻¹)⁻¹ ∈ upperUnipotent (m + 1) F := by
    rw [map_inv, inv_inv, hg]
    exact hconj
  have hc := conj_kpUpperUnipotentLift hn g⁻¹ ⟨N, hN⟩ hx
  rw [inv_inv] at hc
  have hmem := kpUpperUnipotentLift_mem σ D hn ⟨_, hx⟩
  have hsplit : g⁻¹ * kpTransvectionLift σ hn hk c * (u * y) =
      (g⁻¹ * kpUpperUnipotentLift σ hn ⟨N, hN⟩ * g) *
        (g⁻¹ * kpTransvectionLift σ hn hk ((projection σ u) k k' + c) * y) := by
    rw [show g⁻¹ * kpTransvectionLift σ hn hk c * (u * y) =
      g⁻¹ * (kpTransvectionLift σ hn hk c * u) * y by group, hfac]
    group
  simp only [simpleIntegrand]
  rw [hsplit, hc]
  exact P.scalarValue_unipotent_mul hn f hmem _

include hg in
/-- Left translation by the inducing subgroup of the Weyl pullback rescales the integrand. -/
theorem simpleIntegrand_torus_mul (f : letI := D.topology; (P.principalSeries hn).obj)
    (b : (P.weylTwist hg).subgroup) (y : σ.Extension) (t : Fin (m + 1) → Fˣ)
    (ht : projection σ ((b : leviPreimage (BlockShape.singletons (m + 1)) σ) : σ.Extension) =
      diagonalUnits t) :
    P.simpleIntegrand hn hk g f (((b : leviPreimage (BlockShape.singletons (m + 1)) σ) :
        σ.Extension) * y) =
      fun s => (((kpTorusHalfModulus σ D hn (torusPermutationConj σ hg b) : ℝ≥0) : ℝ) : ℂ) *
        ((P.weylTwist hg).character b : ℂ) *
          P.simpleIntegrand hn hk g f y (((t k : F))⁻¹ * (t k' : F) * s) := by
  funext s
  let b' : P.subgroup := ⟨torusPermutationConj σ hg b, b.property⟩
  have hb' : ((b' : leviPreimage (BlockShape.singletons (m + 1)) σ) : σ.Extension) =
      g⁻¹ * ((b : leviPreimage (BlockShape.singletons (m + 1)) σ) : σ.Extension) * g :=
    torusPermutationConj_apply_coe σ hg _
  have h1 := inv_mul_kpTransvectionLift_mul hn hk ht s
  have h2 : g⁻¹ * kpTransvectionLift σ hn hk s *
      (((b : leviPreimage (BlockShape.singletons (m + 1)) σ) : σ.Extension) * y) =
      ((b' : leviPreimage (BlockShape.singletons (m + 1)) σ) : σ.Extension) *
        (g⁻¹ * kpTransvectionLift σ hn hk (((t k : F))⁻¹ * (t k' : F) * s) * y) := by
    rw [hb', ← h1]
    group
  simp only [simpleIntegrand]
  rw [h2, P.scalarValue_mul hn f b']
  rfl

/-! ### The regularized operator -/

variable [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure]

/-- The regularized scalar function `x ↦ L(s ↦ S_f(g⁻¹ ũ(s) x))` of a simple reflection. -/
def regularizedSimpleScalar (f : letI := D.topology; (P.principalSeries hn).obj)
    (x : σ.Extension) : ℂ :=
  kpRegularizedIntegral μ n (P.simpleMultiplier hn hg H c hA hσ) (P.simpleIntegrand hn hk g f x)

/-- The regularized scalar function is left invariant under the lifted upper unipotent group. -/
theorem regularizedSimpleScalar_unipotent_mul (f : letI := D.topology; (P.principalSeries hn).obj)
    {u : σ.Extension} (hu : u ∈ kpWhittakerSubgroup σ D hn) (y : σ.Extension) :
    P.regularizedSimpleScalar hn hk hg H c hA hσ μ f (u * y) =
      P.regularizedSimpleScalar hn hk hg H c hA hσ μ f y := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hn Nat.cast_zero
  unfold regularizedSimpleScalar
  rw [P.simpleIntegrand_unipotent_mul hn hk hg f hu y]
  exact kpRegularizedIntegral_comp_add
    (P.isKPRegularizable_simpleIntegrand hn hk hg H c hA hσ f y) hn0 _

/-- The regularized scalar function is covariant under the inducing subgroup of the Weyl
pullback. -/
theorem regularizedSimpleScalar_torus_mul (f : letI := D.topology; (P.principalSeries hn).obj)
    (b : (P.weylTwist hg).subgroup) (y : σ.Extension) :
    P.regularizedSimpleScalar hn hk hg H c hA hσ μ f
        (((b : leviPreimage (BlockShape.singletons (m + 1)) σ) : σ.Extension) * y) =
      (((kpTorusHalfModulus σ D hn b : ℝ≥0) : ℝ) : ℂ) * ((P.weylTwist hg).character b : ℂ) *
        P.regularizedSimpleScalar hn hk hg H c hA hσ μ f y := by
  obtain ⟨t, ht⟩ :=
    exists_projection_eq_diagonalUnits (b : leviPreimage (BlockShape.singletons (m + 1)) σ)
  have hd : ((t k : F))⁻¹ * (t k' : F) ≠ 0 :=
    mul_ne_zero (inv_ne_zero (Units.ne_zero _)) (Units.ne_zero _)
  have hreg := P.isKPRegularizable_simpleIntegrand hn hk hg H c hA hσ f y
  set φ := P.simpleIntegrand hn hk g f y with hφ
  set κ := P.simpleMultiplier hn hg H c hA hσ with hκ
  set K : ℂ := (((kpTorusHalfModulus σ D hn (torusPermutationConj σ hg b) : ℝ≥0) : ℝ) : ℂ) *
    ((P.weylTwist hg).character b : ℂ) with hK
  have e₁ : kpRegularizedIntegral μ n κ (fun s => K * φ (((t k : F))⁻¹ * (t k' : F) * s)) =
      K * kpRegularizedIntegral μ n κ (fun s => φ (((t k : F))⁻¹ * (t k' : F) * s)) :=
    kpRegularizedIntegral_const_mul (hreg.comp_mul hd) K
  have e₂ : kpRegularizedIntegral μ n κ (fun s => φ (((t k : F))⁻¹ * (t k' : F) * s)) =
      ((‖((t k : F))⁻¹ * (t k' : F)‖ₐ)⁻¹ : ℝ) * kpRegularizedIntegral μ n κ φ :=
    kpRegularizedIntegral_comp_mul hreg hd
  have hδ : (kpTorusHalfModulus σ D hn b : ℝ≥0) =
      (kpTorusHalfModulus σ D hn (torusPermutationConj σ hg b) : ℝ≥0) *
        (BaseChange.residueAbsoluteNNReal F (((t k : F))⁻¹ * (t k' : F)))⁻¹ := by
    rw [kpTorusHalfModulus_eq_mul hn hg (b : leviPreimage (BlockShape.singletons (m + 1)) σ) t ht]
    congr 1
    let _ : Unique (GeneralLinear.InversionRoot (simpleReflection k k')) := simpleRootUnique hk
    rw [Fintype.prod_unique]
    change (((LocalFieldData.ofInstances F).normalizedAbsUnits (t k) /
      (LocalFieldData.ofInstances F).normalizedAbsUnits (t k') : ℝ≥0ˣ) : ℝ≥0) = _
    rw [Units.val_div_eq_div_val, normalizedAbsUnits_val, normalizedAbsUnits_val, map_mul,
      map_inv₀, mul_inv, inv_inv, div_eq_mul_inv]
  have hdabs : (((BaseChange.residueAbsoluteNNReal F (((t k : F))⁻¹ * (t k' : F)))⁻¹ : ℝ≥0) :
      ℝ) = (‖((t k : F))⁻¹ * (t k' : F)‖ₐ)⁻¹ := by
    rw [NNReal.coe_inv]
    rfl
  unfold regularizedSimpleScalar
  rw [P.simpleIntegrand_torus_mul hn hk hg f b y t ht, ← hφ, ← hκ, ← hK, e₁, e₂, hδ,
    NNReal.coe_mul, hdabs, Complex.ofReal_mul, hK]
  ring

/-- The regularized scalar functions of a simple reflection are the scalar values of an
intertwiner into the Weyl pullback. No condition on the inducing character is needed. -/
theorem exists_regularized_simple_intertwiner :
    ∃ I : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg),
      ∀ f x, (P.weylTwist hg).scalarValue hn (I f) x =
        P.regularizedSimpleScalar hn hk hg H c hA hσ μ f x := by
  let : TopologicalSpace σ.Extension := D.topology
  have hreg := P.isKPRegularizable_simpleIntegrand hn hk hg H c hA hσ
  refine P.exists_intertwiner_of_scalar hn (P.weylTwist hg)
    (P.regularizedSimpleScalar hn hk hg H c hA hσ μ)
    (fun f => ?_) (fun f f' => ?_) (fun a f => ?_) (fun y f x => ?_)
  · obtain ⟨K, hK⟩ := P.scalarValue_exists_openSubgroup hn f
    refine (P.weylTwist hg).exists_scalarValue_eq hn
      (P.regularizedSimpleScalar hn hk hg H c hA hσ μ f)
      (fun u hu y => P.regularizedSimpleScalar_unipotent_mul hn hk hg H c hA hσ μ f hu y)
      (fun b y => P.regularizedSimpleScalar_torus_mul hn hk hg H c hA hσ μ f b y) K
      (fun k y => ?_)
    unfold regularizedSimpleScalar
    congr 1
    funext s
    simp only [simpleIntegrand]
    rw [← mul_assoc, hK]
  · funext x
    unfold regularizedSimpleScalar
    rw [Pi.add_apply, ← kpRegularizedIntegral_add (hreg f x) (hreg f' x)]
    rfl
  · funext x
    unfold regularizedSimpleScalar
    rw [Pi.smul_apply, smul_eq_mul, ← kpRegularizedIntegral_const_mul (hreg f x)]
    rfl
  · unfold regularizedSimpleScalar
    congr 1
    funext s
    simp only [simpleIntegrand]
    change P.scalarValue hn f (g⁻¹ * kpTransvectionLift σ hn hk s * x * y) = _
    simp only [mul_assoc]

end KPPrincipalSeriesCharacter

end Simple

end Langlands.KazhdanPatterson
