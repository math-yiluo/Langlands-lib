import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesInterpolation
import Langlands.Covering.KazhdanPatterson.KPLaurentFunctions
import Langlands.Covering.KazhdanPatterson.KPUnramifiedEulerFactors
import Langlands.Covering.KazhdanPatterson.KPWeylStabilizer
import Langlands.Covering.KazhdanPatterson.KPIntertwiningConvergenceProof
import Langlands.Covering.KazhdanPatterson.KPSimpleBruhatTorus

/-! # Laurent continuation of the rank-one genuine intertwining integral

For a lift `g` of the simple reflection `s = (k k')` and a vector `f` of the genuine principal
series, the scalar integral `ξ ↦ S_f(g⁻¹ x̃(ξ) x)` over `F` has a self-similar tail: conjugating
by the central element of the covered torus over `diag(a^n)` in the `k`-th place rescales the
tail by `|a|^{-n}` and multiplies the integrand by `|a|^n ω_α^n(a)`, where `ω_α^n` is the root
power character. Summing the geometric series of the tails, the integral of the unramified
twist, multiplied by the reciprocal Euler factor, is a finite Laurent polynomial in the twist
parameter on the rank-one convergence region (Kazhdan–Patterson, proof of Proposition I.2.3,
p. 65). -/

noncomputable section

open scoped NNReal ENNReal Topology
open MeasureTheory Filter

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation simpleReflection InversionRoot)
open GeneralLinear.Iwasawa (IsUniformizingElement diagonalUnits)
open GeneralLinear.PositiveSpherical (transvectionUnit rootValue simpleRootUnique lt_of_succ
  ne_of_succ)
open NormalizedTwoCocycle.Extension (projection projection_surjective sectionMap)

attribute [local instance] trivialCoefficientAction

universe u

/-! ### Integrals of locally constant Laurent families over compact sets -/

section Generic

/-- A function on a topological group that is right invariant under an open subgroup is locally
constant. -/
theorem isLocallyConstant_of_mul_mem {G Y : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (K : OpenSubgroup G) {f : G → Y}
    (hf : ∀ y, ∀ k ∈ K, f (y * k) = f y) : IsLocallyConstant f := by
  intro s
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  have hn : (fun y => x⁻¹ * y) ⁻¹' (K : Set G) ∈ 𝓝 x :=
    (K.isOpen.preimage (continuous_const.mul continuous_id)).mem_nhds (by simp)
  refine mem_of_superset hn fun y hy => ?_
  have h := hf x _ hy
  rw [mul_inv_cancel_left] at h
  rw [Set.mem_preimage, h]
  exact hx

/-- Let `μ` be a measure, finite on compact sets, on a space whose open sets are measurable. The
`μ`-integral over a measurable subset of a compact set of a locally constant family of finite
Laurent functions is a finite Laurent function. -/
theorem IsFiniteLaurentOn.setIntegral_of_isLocallyConstant {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {r : ℕ} (μ : Measure X)
    [IsFiniteMeasureOnCompacts μ] {C C₀ : Set X} (hC₀ : IsCompact C₀) (hC : C ⊆ C₀)
    (hCm : MeasurableSet C) {S : Set (Fin r → ℂˣ)} {ψ : X → (Fin r → ℂˣ) → ℂ}
    (hψ : IsLocallyConstant ψ) (hL : ∀ x, IsFiniteLaurentOn S (ψ x)) :
    IsFiniteLaurentOn S (fun z => ∫ x in C, ψ x z ∂μ) := by
  classical
  have : CompactSpace C₀ := isCompact_iff_compactSpace.mp hC₀
  have hfin : (Set.range fun c : C₀ => ψ c).Finite :=
    (hψ.comp_continuous continuous_subtype_val).range_finite
  let V := hfin.toFinset
  let E : ((Fin r → ℂˣ) → ℂ) → Set X := fun v => C ∩ ψ ⁻¹' {v}
  have hEm (v : (Fin r → ℂˣ) → ℂ) : MeasurableSet (E v) :=
    hCm.inter (hψ.isOpen_fiber v).measurableSet
  have hEfin (v : (Fin r → ℂˣ) → ℂ) : μ (E v) ≠ ⊤ :=
    ((measure_mono (Set.inter_subset_left.trans hC)).trans_lt hC₀.measure_lt_top).ne
  have hcover : ⋃ v ∈ V, E v = C := by
    ext x
    simp only [Set.mem_iUnion, exists_prop, E, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff, V, Set.Finite.mem_toFinset, Set.mem_range]
    constructor
    · rintro ⟨v, -, hx, -⟩
      exact hx
    · intro hx
      exact ⟨ψ x, ⟨⟨x, hC hx⟩, rfl⟩, hx, rfl⟩
  have hdisj : Set.Pairwise (↑V) (Function.onFun Disjoint E) := fun v _ w _ hvw =>
    Set.disjoint_left.mpr fun x hx hy =>
      hvw ((show ψ x = v from hx.2).symm.trans (show ψ x = w from hy.2))
  have hint (z : Fin r → ℂˣ) :
      ∫ x in C, ψ x z ∂μ = ∑ v ∈ V, (μ.real (E v) : ℂ) * v z := by
    have hconst (v : (Fin r → ℂˣ) → ℂ) : ∫ x in E v, ψ x z ∂μ = (μ.real (E v) : ℂ) * v z := by
      rw [setIntegral_congr_fun (hEm v) (fun x hx => congrFun (show ψ x = v from hx.2) z),
        setIntegral_const, Complex.real_smul]
    have hI (v : (Fin r → ℂˣ) → ℂ) : IntegrableOn (fun x => ψ x z) (E v) μ := by
      have h : IntegrableOn (fun _ => v z) (E v) μ := integrableOn_const (hEfin v)
      exact h.congr_fun (fun x hx => (congrFun (show ψ x = v from hx.2) z).symm) (hEm v)
    have h := integral_biUnion_finset (μ := μ) (f := fun x => ψ x z) V (fun v _ => hEm v) hdisj
      (fun v _ => hI v)
    rw [hcover] at h
    rw [h]
    exact Finset.sum_congr rfl fun v _ => hconst v
  have hV (v : (Fin r → ℂˣ) → ℂ) (hv : v ∈ V) : IsFiniteLaurentOn S v := by
    obtain ⟨c, rfl⟩ := (Set.Finite.mem_toFinset hfin).mp hv
    exact hL c
  exact (IsFiniteLaurentOn.sum V fun v hv => (hV v hv).const_mul (μ.real (E v) : ℂ)).congr
    fun z _ => (hint z).symm

end Generic

/-! ### Tails of the valuation -/

section Tail

private theorem vg_mul_lt_mul_left {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {a b c : Γ₀}
    (ha : a ≠ 0) : a * b < a * c ↔ b < c := by
  constructor
  · intro h
    by_contra h'
    exact (not_le.mpr h) (mul_le_mul_right (not_lt.mp h') a)
  · intro h
    by_contra h'
    have h'' := mul_le_mul_right (not_lt.mp h') a⁻¹
    rw [inv_mul_cancel_left₀ ha, inv_mul_cancel_left₀ ha] at h''
    exact (not_le.mpr h) h''

private theorem vg_inv_lt_of_inv_lt {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {a b : Γ₀}
    (ha : a ≠ 0) (hb : b ≠ 0) (h : a⁻¹ < b) : b⁻¹ < a := by
  have e1 : (b⁻¹ * a) * a⁻¹ = b⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ ha, mul_one]
  have e2 : (b⁻¹ * a) * b = a := by rw [mul_comm b⁻¹ a, mul_assoc, inv_mul_cancel₀ hb, mul_one]
  have h' := (vg_mul_lt_mul_left (mul_ne_zero (inv_ne_zero hb) ha)).mpr h
  rwa [e1, e2] at h'

private theorem vg_le_inv_mul {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {x : Γ₀}
    (hx0 : x ≠ 0) (hx : x ≤ 1) (Γ : Γ₀) : Γ ≤ x⁻¹ * Γ := by
  have h1 : 1 ≤ x⁻¹ :=
    calc (1 : Γ₀) = x * x⁻¹ := (mul_inv_cancel₀ hx0).symm
      _ ≤ 1 * x⁻¹ := mul_le_mul_left hx _
      _ = x⁻¹ := one_mul _
  calc Γ = 1 * Γ := (one_mul Γ).symm
    _ ≤ x⁻¹ * Γ := mul_le_mul_left h1 Γ

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The tail `{ξ | Γ < v(ξ)}` of the valuation. -/
def valuationTail (Γ : ValuativeRel.ValueGroupWithZero F) : Set F :=
  {ξ | Γ < ValuativeRel.valuation F ξ}

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem compl_valuationTail (Γ : ValuativeRel.ValueGroupWithZero F) :
    (valuationTail Γ)ᶜ = {ξ : F | ValuativeRel.valuation F ξ ≤ Γ} := by
  ext ξ
  simp [valuationTail]

/-- The complement of a tail is a closed ball, hence compact. -/
theorem isCompact_compl_valuationTail (Γ : ValuativeRel.ValueGroupWithZero F) :
    IsCompact (valuationTail Γ)ᶜ := by
  rw [compl_valuationTail]
  exact IsNonarchimedeanLocalField.isCompact_closedBall F Γ

theorem measurableSet_valuationTail [MeasurableSpace F] [OpensMeasurableSpace F]
    (Γ : ValuativeRel.ValueGroupWithZero F) : MeasurableSet (valuationTail Γ) := by
  have h : IsClosed (valuationTail Γ)ᶜ := (isCompact_compl_valuationTail Γ).isClosed
  simpa using h.isOpen_compl.measurableSet

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem valuationTail_anti {Γ Γ' : ValuativeRel.ValueGroupWithZero F} (h : Γ ≤ Γ') :
    valuationTail (F := F) Γ' ⊆ valuationTail Γ :=
  fun _ hξ => lt_of_le_of_lt h hξ

/-- Rescaling a tail by `d`. If `φ(d η) = A φ(η)` on the tail of `Γ`, the integral over the tail
of `v(d) Γ` is `|d| A` times the integral over the tail of `Γ`. -/
theorem setIntegral_valuationTail_mul_left [MeasurableSpace F] [BorelSpace F] (μF : Measure F)
    [μF.IsAddHaarMeasure] (φ : F → ℂ) {d : F} (hd : d ≠ 0) (Γ : ValuativeRel.ValueGroupWithZero F)
    (A : ℂ) (h : ∀ η, Γ < ValuativeRel.valuation F η → φ (d * η) = A * φ η) :
    ∫ ξ in valuationTail (ValuativeRel.valuation F d * Γ), φ ξ ∂μF =
      ((BaseChange.residueAbsoluteNNReal F d : ℝ) : ℂ) * A * ∫ ξ in valuationTail Γ, φ ξ ∂μF := by
  have hvd : ValuativeRel.valuation F d ≠ 0 := (ValuativeRel.valuation F).ne_zero_iff.mpr hd
  have hind : (fun η => (valuationTail (ValuativeRel.valuation F d * Γ)).indicator φ (d * η)) =
      (valuationTail Γ).indicator (fun η => A * φ η) := by
    funext η
    by_cases hη : Γ < ValuativeRel.valuation F η
    · have hm : d * η ∈ valuationTail (ValuativeRel.valuation F d * Γ) := by
        show ValuativeRel.valuation F d * Γ < ValuativeRel.valuation F (d * η)
        rw [map_mul]
        exact (vg_mul_lt_mul_left hvd).mpr hη
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem (show η ∈ valuationTail Γ from hη), h η hη]
    · have hm : d * η ∉ valuationTail (ValuativeRel.valuation F d * Γ) := by
        intro hm'
        apply hη
        have hm'' : ValuativeRel.valuation F d * Γ < ValuativeRel.valuation F (d * η) := hm'
        rw [map_mul] at hm''
        exact (vg_mul_lt_mul_left hvd).mp hm''
      rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (show η ∉ valuationTail Γ from hη)]
  have hs := integral_mul_left_scaling μF
    ((valuationTail (ValuativeRel.valuation F d * Γ)).indicator φ) hd
  rw [hind, integral_indicator (measurableSet_valuationTail Γ),
    integral_indicator (measurableSet_valuationTail _), integral_const_mul] at hs
  have hne : ((BaseChange.residueAbsoluteNNReal F d : ℝ) : ℂ) ≠ 0 := by
    have h0 : BaseChange.residueAbsoluteNNReal F d ≠ 0 := (map_ne_zero _).mpr hd
    exact_mod_cast h0
  rw [mul_assoc, hs, NNReal.coe_inv, Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

variable [MeasurableSpace F] [BorelSpace F] {μF : Measure F}

/-- The geometric series of the tails: if the tail of `Γ'` is `χ` times the tail of `Γ ≤ Γ'`,
then `(1 - χ) ∫ φ` is the sum of `(1 - χ)` times the integral over the closed ball of `Γ` and the
integral over the annulus between `Γ` and `Γ'`. -/
theorem integral_eq_of_valuationTail_geometric {φ : F → ℂ} (hφ : Integrable φ μF)
    {Γ Γ' : ValuativeRel.ValueGroupWithZero F} (hΓ : Γ ≤ Γ') (χ : ℂ)
    (htail : ∫ ξ in valuationTail Γ', φ ξ ∂μF = χ * ∫ ξ in valuationTail Γ, φ ξ ∂μF) :
    (1 - χ) * ∫ ξ, φ ξ ∂μF = (1 - χ) * ∫ ξ in (valuationTail Γ)ᶜ, φ ξ ∂μF +
      ∫ ξ in valuationTail Γ \ valuationTail Γ', φ ξ ∂μF := by
  have h1 := integral_add_compl (measurableSet_valuationTail Γ) hφ
  have h2 := integral_inter_add_sdiff (measurableSet_valuationTail Γ') (hφ.integrableOn (s :=
    valuationTail Γ))
  rw [Set.inter_eq_right.mpr (valuationTail_anti hΓ)] at h2
  linear_combination (χ - 1) * h1 - h2 + htail

/-- If the tail of `Γ` is `χ` times itself for `χ ≠ 1`, the integral is the integral over the
closed ball of `Γ`. -/
theorem integral_eq_of_valuationTail_eq_mul {φ : F → ℂ} (hφ : Integrable φ μF)
    {Γ : ValuativeRel.ValueGroupWithZero F} {χ : ℂ} (hχ : χ ≠ 1)
    (htail : ∫ ξ in valuationTail Γ, φ ξ ∂μF = χ * ∫ ξ in valuationTail Γ, φ ξ ∂μF) :
    ∫ ξ, φ ξ ∂μF = ∫ ξ in (valuationTail Γ)ᶜ, φ ξ ∂μF := by
  have h1 := integral_add_compl (measurableSet_valuationTail Γ) hφ
  have h0 : ∫ ξ in valuationTail Γ, φ ξ ∂μF = 0 := by
    have h' : (1 - χ) * ∫ ξ in valuationTail Γ, φ ξ ∂μF = 0 := by linear_combination htail
    exact (mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr hχ.symm)
  rw [← h1, h0, zero_add]

end Tail

/-! ### Uniformizing elements have order one -/

section Order

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- A uniformizing element of the canonical valuation has normalized order one. -/
theorem ord_eq_one_of_isUniformizingElement {ϖ : Fˣ}
    (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ) : FML.ord F (ϖ : F) = 1 := by
  obtain ⟨x, hx0, hx⟩ := FML.ord_surjective_nonzero F 1
  let π : Fˣ := Units.mk0 x hx0
  have hπ : IsUniformizingElement (ValuativeRel.valuation F) π :=
    GeneralLinear.PositiveSpherical.isUniformizingElement_of_ord_eq_one (by simpa [π] using hx)
  obtain ⟨m, hm⟩ := hπ.2 (ϖ : F) ϖ.ne_zero
  obtain ⟨m', hm'⟩ := hϖ.2 (π : F) π.ne_zero
  have hpos := GeneralLinear.Iwasawa.valuation_pos (ValuativeRel.valuation F) ϖ
  have hanti := zpow_right_strictAnti₀ hpos hϖ.1
  have h1 : m' * m = 1 := by
    have he : ValuativeRel.valuation F (ϖ : F) ^ (m' * m) =
        ValuativeRel.valuation F (ϖ : F) ^ (1 : ℤ) := by
      rw [zpow_mul, ← hm', ← hm, zpow_one]
    exact hanti.injective he
  have hm'1 : m' = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h1 with h | h
    · exact h
    · exfalso
      have hlt : ValuativeRel.valuation F (ϖ : F) ^ (0 : ℤ) <
          ValuativeRel.valuation F (ϖ : F) ^ (-1 : ℤ) := hanti (by norm_num)
      rw [zpow_zero, ← h, ← hm'] at hlt
      exact (lt_asymm hlt hπ.1)
  have hv : ValuativeRel.valuation F (ϖ : F) = ValuativeRel.valuation F (π : F) := by
    rw [hm', hm'1, zpow_one]
  have hnv : FML.normalizedMultiplicativeValuation F (ϖ : F) =
      FML.normalizedMultiplicativeValuation F (π : F) := by
    simp only [FML.normalizedMultiplicativeValuation, Valuation.map_apply, hv]
  rw [FML.ord_of_ne_zero F ϖ.ne_zero, hnv, ← FML.ord_of_ne_zero F π.ne_zero]
  simpa [π] using hx

end Order

/-! ### Identities in the cover -/

section Cover

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t v : Fin (m + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
  {k k' : Fin (m + 1)} (hk : k.val + 1 = k'.val)
  {g : σ.Extension} (hg : projection σ g = permutation (m + 1) F (simpleReflection k k'))

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hk in
/-- Conjugating the lower elementary matrix by the simple reflection gives the upper one. -/
theorem permutation_inv_conj_transvectionUnit_swap (d : F) :
    (permutation (m + 1) F (simpleReflection k k'))⁻¹ *
        transvectionUnit k' k (ne_of_succ hk).symm d *
          permutation (m + 1) F (simpleReflection k k') =
      transvectionUnit k k' (ne_of_succ hk) d := by
  have hkk := ne_of_succ hk
  apply Units.ext
  ext i j
  rw [GeneralLinear.permutation_inv_conj_entry]
  change Matrix.transvection k' k d (simpleReflection k k' i) (simpleReflection k k' j) =
    Matrix.transvection k k' d i j
  have e1 : (k' = Equiv.swap k k' i) ↔ (k = i) := by
    rw [eq_comm, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right, eq_comm]
  have e2 : (k = Equiv.swap k k' j) ↔ (k' = j) := by
    rw [eq_comm, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left, eq_comm]
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
    simpleReflection, EmbeddingLike.apply_eq_iff_eq, e1, e2]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hg in
/-- For `ξ ≠ 0`, the element `x̃(ξ⁻¹)⁻¹ g⁻¹ x̃(ξ) (g x̃(ξ⁻¹) g⁻¹)⁻¹` lies in the covered diagonal
torus: this is the rank-one Bruhat factorization `s⁻¹ x(ξ) = x(ξ⁻¹) diag(-ξ⁻¹, ξ) x̄(ξ⁻¹)`. -/
theorem exists_leviPreimage_eq_simpleTorusFactor {ξ : F} (hξ : ξ ≠ 0) :
    ∃ l : leviPreimage (BlockShape.singletons (m + 1)) σ, (l : σ.Extension) =
      (kpTransvectionLift σ hn hk ξ⁻¹)⁻¹ * g⁻¹ * kpTransvectionLift σ hn hk ξ *
        (g * kpTransvectionLift σ hn hk ξ⁻¹ * g⁻¹)⁻¹ := by
  let t : Fin (m + 1) → Fˣ := fun i => if i = k then -(Units.mk0 ξ hξ)⁻¹
    else if i = k' then Units.mk0 ξ hξ else 1
  have h1 := GeneralLinear.PositiveSpherical.permutation_inv_mul_transvectionUnit hk hξ
  have h2 : permutation (m + 1) F (simpleReflection k k') *
      transvectionUnit k k' (ne_of_succ hk) ξ⁻¹ *
        (permutation (m + 1) F (simpleReflection k k'))⁻¹ =
      transvectionUnit k' k (ne_of_succ hk).symm ξ⁻¹ := by
    rw [← permutation_inv_conj_transvectionUnit_swap hk ξ⁻¹]
    group
  have hproj : projection σ ((kpTransvectionLift σ hn hk ξ⁻¹)⁻¹ * g⁻¹ *
      kpTransvectionLift σ hn hk ξ * (g * kpTransvectionLift σ hn hk ξ⁻¹ * g⁻¹)⁻¹) =
      diagonalUnits t := by
    simp only [map_mul, map_inv, hg, projection_kpTransvectionLift hn hk]
    rw [h2, mul_assoc (transvectionUnit k k' (ne_of_succ hk) ξ⁻¹)⁻¹, h1]
    group
    simp only [zpow_neg_one, t]
  refine ⟨⟨_, BlockShape.singletonLevi F t, ?_⟩, rfl⟩
  refine Eq.trans ?_ hproj.symm
  apply Units.ext
  rw [BlockShape.leviEmbedding_singletonLevi_val, GeneralLinear.Iwasawa.diagonalUnits_val]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hA hσ in
/-- The section over an `n`-th diagonal power commutes with the covered diagonal torus. -/
theorem sectionMap_diagonalUnits_pow_comm (t : Fin (m + 1) → Fˣ)
    (l : leviPreimage (BlockShape.singletons (m + 1)) σ) :
    sectionMap σ (diagonalUnits (t ^ n)) * l = l * sectionMap σ (diagonalUnits (t ^ n)) := by
  have h := Subgroup.mem_center_iff.mp (kpTorusPowerSection σ H c n hA hσ t).property l
  exact (congrArg Subtype.val h).symm

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Conjugating the lift of `1 + d E_{k k'}` by the section over `diag(a^n)` in the place `k`. -/
theorem inv_mul_kpTransvectionLift_mul_mulSingle_left (a : Fˣ) (d : F) :
    (sectionMap σ (diagonalUnits (Pi.mulSingle k a ^ n)))⁻¹ * kpTransvectionLift σ hn hk d *
        sectionMap σ (diagonalUnits (Pi.mulSingle k a ^ n)) =
      kpTransvectionLift σ hn hk (((a : F) ^ n)⁻¹ * d) := by
  rw [inv_mul_kpTransvectionLift_mul hn hk
    (by rw [NormalizedTwoCocycle.Extension.projection_sectionMap]) d]
  congr 1
  simp [Pi.mulSingle_eq_of_ne (ne_of_succ hk).symm]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Conjugating the lift of `1 + d E_{k k'}` by the section over `diag(a^n)` in the place `k'`. -/
theorem inv_mul_kpTransvectionLift_mul_mulSingle_right (a : Fˣ) (d : F) :
    (sectionMap σ (diagonalUnits (Pi.mulSingle k' a ^ n)))⁻¹ * kpTransvectionLift σ hn hk d *
        sectionMap σ (diagonalUnits (Pi.mulSingle k' a ^ n)) =
      kpTransvectionLift σ hn hk ((a : F) ^ n * d) := by
  rw [inv_mul_kpTransvectionLift_mul hn hk
    (by rw [NormalizedTwoCocycle.Extension.projection_sectionMap]) d]
  congr 1
  simp [Pi.mulSingle_eq_of_ne (ne_of_succ hk)]

/-- The group identity behind the self-similarity of the tail. -/
theorem simple_tail_group_identity {G : Type*} [Group G] (g b X Xi τ : G)
    (hτ : τ = Xi⁻¹ * g⁻¹ * X * (g * Xi * g⁻¹)⁻¹) (hc : b * τ = τ * b) :
    g⁻¹ * (b⁻¹ * X * b) = ((g⁻¹ * b * g)⁻¹ * b) * (b⁻¹ * Xi * b) * τ *
      (g * ((g⁻¹ * b * g)⁻¹ * Xi * (g⁻¹ * b * g)) * g⁻¹) := by
  have h' : τ = b⁻¹ * τ * b := by rw [mul_assoc, ← hc, inv_mul_cancel_left]
  rw [h', hτ]
  group

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hk in
/-- The diagonal power of the coroot `e_k - e_{k'}` is inverted by the simple reflection. -/
theorem kpRootDiagonal_pow_comp_simpleReflection (a : Fˣ) :
    (kpRootDiagonal k k' a ^ n) ∘ simpleReflection k k' = (kpRootDiagonal k k' a ^ n)⁻¹ := by
  have hkk := ne_of_succ hk
  funext i
  simp only [Function.comp_apply, Pi.pow_apply, Pi.inv_apply, ← inv_pow]
  congr 1
  rw [kpRootDiagonal_apply hkk, kpRootDiagonal_apply hkk]
  by_cases h1 : i = k
  · subst h1
    simp [simpleReflection, hkk.symm]
  · by_cases h2 : i = k'
    · subst h2
      simp [simpleReflection, hkk.symm]
    · simp [simpleReflection, Equiv.swap_apply_of_ne_of_ne h1 h2, h1, h2]

private theorem nnreal_eq_of_eq_inv_mul_sq {x y : ℝ≥0} (hx : x ≠ 0) (h : x = x⁻¹ * y ^ 2) :
    x = y := by
  have hxx : x ^ 2 = y ^ 2 :=
    calc x ^ 2 = x * x := sq x
      _ = x * (x⁻¹ * y ^ 2) := congrArg (x * ·) h
      _ = y ^ 2 := by rw [← mul_assoc, mul_inv_cancel₀ hx, one_mul]
  exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp hxx

include hk in
/-- The half modulus at the section over the `n`-th power of the coroot `e_k - e_{k'}` at `a` is
`|a|^n`. -/
theorem kpTorusHalfModulus_kpTorusPowerSection_rootDiagonal (a : Fˣ) :
    (kpTorusHalfModulus σ D hn (kpTorusPowerSection σ H c n hA hσ (kpRootDiagonal k k' a)).val :
      ℝ≥0) = BaseChange.residueAbsoluteNNReal F (a : F) ^ n := by
  have hkk := ne_of_succ hk
  obtain ⟨g₀, hg₀⟩ := projection_surjective σ (permutation (m + 1) F (simpleReflection k k'))
  let l := (kpTorusPowerSection σ H c n hA hσ (kpRootDiagonal k k' a)).val
  let t : Fin (m + 1) → Fˣ := kpRootDiagonal k k' a ^ n
  have ht : projection σ l.val = diagonalUnits t :=
    NormalizedTwoCocycle.Extension.projection_sectionMap σ _
  have h := kpTorusHalfModulus_eq_mul hn (D := D) hg₀ l t ht
  have hconj : projection σ (torusPermutationConj σ hg₀ l).val = projection σ (l⁻¹).val := by
    change projection σ (g₀⁻¹ * l.val * g₀) = projection σ (l.val)⁻¹
    rw [map_mul, map_mul, map_inv, map_inv, hg₀, ht, permutation_inv_conj_diagonalUnits,
      kpRootDiagonal_pow_comp_simpleReflection hk, map_inv]
  rw [kpTorusHalfModulus_eq_of_projection_eq hn hconj, map_inv] at h
  have htk : t k = a ^ n := by
    simp only [t, Pi.pow_apply, kpRootDiagonal_apply hkk]
    simp
  have htk' : t k' = a⁻¹ ^ n := by
    simp only [t, Pi.pow_apply, kpRootDiagonal_apply hkk]
    simp [hkk.symm]
  have hIM : ((∏ c : InversionRoot (simpleReflection k k'),
      (LocalFieldData.ofInstances F).normalizedAbsUnits (t c.val.1) /
        (LocalFieldData.ofInstances F).normalizedAbsUnits (t c.val.2) : ℝ≥0ˣ) : ℝ≥0) =
      (BaseChange.residueAbsoluteNNReal F (a : F) ^ n) ^ 2 := by
    let _ : Unique (InversionRoot (simpleReflection k k')) := simpleRootUnique hk
    rw [Fintype.prod_unique]
    change (((LocalFieldData.ofInstances F).normalizedAbsUnits (t k) /
      (LocalFieldData.ofInstances F).normalizedAbsUnits (t k') : ℝ≥0ˣ) : ℝ≥0) = _
    rw [Units.val_div_eq_div_val, normalizedAbsUnits_val, normalizedAbsUnits_val, htk, htk',
      Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, map_pow,
      map_pow, map_inv₀, inv_pow, div_inv_eq_mul, sq]
  rw [Units.val_inv_eq_inv_val, hIM] at h
  exact nnreal_eq_of_eq_inv_mul_sq (kpTorusHalfModulus σ D hn l).ne_zero h

namespace KPPrincipalSeriesCharacter

include hg hA hσ in
/-- The self-similarity of the scalar integrand of a simple reflection. If the scalar function
is right invariant under the conjugates `x⁻¹ g x̃(d) g⁻¹ x` for `d ∈ W`, and `ξ⁻¹, a^n ξ⁻¹ ∈ W`,
then the value at `(a^n)⁻¹ ξ` is `δ^{1/2}(β) ω_α^n(a)` times the value at `ξ`, where `β` is the
section over the `n`-th power of the coroot at `a`. -/
theorem scalarValue_simple_tail (Q : KPPrincipalSeriesCharacter σ D ε)
    (v : letI := D.topology; (Q.principalSeries hn).obj) (x : σ.Extension) {W : Set F}
    (hW : ∀ d ∈ W, ∀ y, Q.scalarValue hn v (y * ((g * kpTransvectionLift σ hn hk d * g⁻¹) * x)) =
      Q.scalarValue hn v (y * x))
    (a : Fˣ) {ξ : F} (hξ : ξ ≠ 0) (h1 : ξ⁻¹ ∈ W) (h2 : (a : F) ^ n * ξ⁻¹ ∈ W) :
    Q.scalarValue hn v (g⁻¹ * kpTransvectionLift σ hn hk (((a : F) ^ n)⁻¹ * ξ) * x) =
      (((kpTorusHalfModulus σ D hn (kpTorusPowerSection σ H c n hA hσ (kpRootDiagonal k k' a)).val :
          ℝ≥0) : ℝ) : ℂ) *
        (kpRootPowerCharacter σ H c n hA hσ Q.centralCharacter k k' a : ℂ) *
        Q.scalarValue hn v (g⁻¹ * kpTransvectionLift σ hn hk ξ * x) := by
  let b := sectionMap σ (diagonalUnits (Pi.mulSingle k a ^ n))
  let b' := sectionMap σ (diagonalUnits (Pi.mulSingle k' a ^ n))
  obtain ⟨l, hl⟩ := exists_leviPreimage_eq_simpleTorusFactor hn hk hg hξ
  have hgb : g⁻¹ * b * g = b' := by
    refine (conj_sectionMap_diagonalUnits_mulSingle_pow σ H c n hA hσ hg k a).trans ?_
    rw [show (simpleReflection k k')⁻¹ k = k' by simp [simpleReflection]]
  have hc' : b * (l : σ.Extension) = l * b := sectionMap_diagonalUnits_pow_comm H c hA hσ _ l
  have hrd : kpRootDiagonal k k' a = (Pi.mulSingle k' a)⁻¹ * Pi.mulSingle k a := by
    rw [mul_comm]
    rfl
  let β : Q.subgroup := ⟨(kpTorusPowerSection σ H c n hA hσ (kpRootDiagonal k k' a)).val,
    Q.maximal.center_le (kpTorusPowerSection σ H c n hA hσ (kpRootDiagonal k k' a)).property⟩
  have hβ : b'⁻¹ * b = ((β : leviPreimage (BlockShape.singletons (m + 1)) σ) : σ.Extension) := by
    change b'⁻¹ * b = (((kpTorusPowerSection σ H c n hA hσ (kpRootDiagonal k k' a)).val :
      leviPreimage (BlockShape.singletons (m + 1)) σ) : σ.Extension)
    rw [hrd, map_mul, map_inv]
    rfl
  have hχ : (Q.character β : ℂ) =
      (kpRootPowerCharacter σ H c n hA hσ Q.centralCharacter k k' a : ℂ) := rfl
  have hid : g⁻¹ * kpTransvectionLift σ hn hk (((a : F) ^ n)⁻¹ * ξ) =
      (b'⁻¹ * b) * kpTransvectionLift σ hn hk (((a : F) ^ n)⁻¹ * ξ⁻¹) * l *
        (g * kpTransvectionLift σ hn hk ((a : F) ^ n * ξ⁻¹) * g⁻¹) := by
    rw [← inv_mul_kpTransvectionLift_mul_mulSingle_left hn hk a ξ,
      ← inv_mul_kpTransvectionLift_mul_mulSingle_left hn hk a ξ⁻¹,
      ← inv_mul_kpTransvectionLift_mul_mulSingle_right hn hk a ξ⁻¹]
    change g⁻¹ * (b⁻¹ * kpTransvectionLift σ hn hk ξ * b) =
      (b'⁻¹ * b) * (b⁻¹ * kpTransvectionLift σ hn hk ξ⁻¹ * b) * l *
        (g * (b'⁻¹ * kpTransvectionLift σ hn hk ξ⁻¹ * b') * g⁻¹)
    rw [← hgb]
    exact simple_tail_group_identity g b _ _ _ hl hc'
  have hid' : g⁻¹ * kpTransvectionLift σ hn hk ξ =
      kpTransvectionLift σ hn hk ξ⁻¹ * l * (g * kpTransvectionLift σ hn hk ξ⁻¹ * g⁻¹) := by
    rw [hl]
    group
  have hmem (d : F) : kpTransvectionLift σ hn hk d ∈ kpWhittakerSubgroup σ D hn :=
    kpUpperUnipotentLift_mem σ D hn _
  have hL : Q.scalarValue hn v (g⁻¹ * kpTransvectionLift σ hn hk (((a : F) ^ n)⁻¹ * ξ) * x) =
      (((kpTorusHalfModulus σ D hn β : ℝ≥0) : ℝ) : ℂ) * (Q.character β : ℂ) *
        Q.scalarValue hn v ((l : σ.Extension) * x) := by
    rw [hid, hβ]
    have e : ((β : leviPreimage (BlockShape.singletons (m + 1)) σ) : σ.Extension) *
        kpTransvectionLift σ hn hk (((a : F) ^ n)⁻¹ * ξ⁻¹) * l *
          (g * kpTransvectionLift σ hn hk ((a : F) ^ n * ξ⁻¹) * g⁻¹) * x =
        ((β : leviPreimage (BlockShape.singletons (m + 1)) σ) : σ.Extension) *
          (kpTransvectionLift σ hn hk (((a : F) ^ n)⁻¹ * ξ⁻¹) *
            ((l : σ.Extension) * ((g * kpTransvectionLift σ hn hk ((a : F) ^ n * ξ⁻¹) * g⁻¹) *
              x))) := by
      simp only [mul_assoc]
    rw [e, Q.scalarValue_mul hn v β, Q.scalarValue_unipotent_mul hn v (hmem _), hW _ h2]
  have hR : Q.scalarValue hn v (g⁻¹ * kpTransvectionLift σ hn hk ξ * x) =
      Q.scalarValue hn v ((l : σ.Extension) * x) := by
    rw [hid']
    have e : kpTransvectionLift σ hn hk ξ⁻¹ * l * (g * kpTransvectionLift σ hn hk ξ⁻¹ * g⁻¹) * x =
        kpTransvectionLift σ hn hk ξ⁻¹ *
          ((l : σ.Extension) * ((g * kpTransvectionLift σ hn hk ξ⁻¹ * g⁻¹) * x)) := by
      simp only [mul_assoc]
    rw [e, Q.scalarValue_unipotent_mul hn v (hmem _), hW _ h1]
  rw [hL, hR, hχ]

end KPPrincipalSeriesCharacter

/-- Small entries give elements of a given open subgroup after conjugating by `x`. -/
theorem exists_valuation_lt_conj_mem (K : letI := D.topology; OpenSubgroup σ.Extension)
    (x : σ.Extension) :
    ∃ γ₀ : ValuativeRel.ValueGroupWithZero F, γ₀ ≠ 0 ∧ ∀ d : F,
      ValuativeRel.valuation F d < γ₀ →
        x⁻¹ * (g * kpTransvectionLift σ hn hk d * g⁻¹) * x ∈ K := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  have hc : Continuous fun d : F => x⁻¹ * (g * kpTransvectionLift σ hn hk d * g⁻¹) * x :=
    (continuous_const.mul ((continuous_const.mul (continuous_kpTransvectionLift D hn hk)).mul
      continuous_const)).mul continuous_const
  have hK : (fun d : F => x⁻¹ * (g * kpTransvectionLift σ hn hk d * g⁻¹) * x) ⁻¹'
      (K : Set σ.Extension) ∈ 𝓝 (0 : F) := by
    refine hc.continuousAt.preimage_mem_nhds ?_
    rw [kpTransvectionLift_zero hn hk, mul_one, mul_inv_cancel, mul_one, inv_mul_cancel]
    exact K.isOpen.mem_nhds K.one_mem
  obtain ⟨γ₀, hγ₀, hsub⟩ := (IsValuativeTopology.hasBasis_nhds_zero' F).mem_iff.mp hK
  exact ⟨γ₀, hγ₀, fun d hd => hsub hd⟩

namespace KPPrincipalSeriesCharacter

variable [MeasurableSpace F] [BorelSpace F] (μF : Measure F) [μF.IsAddHaarMeasure]

include hg hA hσ in
/-- The tail of the scalar integral of a simple reflection is self-similar: the tail of
`v((a^n)⁻¹) γ₀⁻¹` is `ω_α^n(a)` times the tail of `γ₀⁻¹`, for `|a| ≤ 1`. -/
theorem setIntegral_valuationTail_simple (Q : KPPrincipalSeriesCharacter σ D ε)
    (v : letI := D.topology; (Q.principalSeries hn).obj) (x : σ.Extension)
    {γ₀ : ValuativeRel.ValueGroupWithZero F} (hγ₀ : γ₀ ≠ 0)
    (hW : ∀ d : F, ValuativeRel.valuation F d < γ₀ → ∀ y,
      Q.scalarValue hn v (y * ((g * kpTransvectionLift σ hn hk d * g⁻¹) * x)) =
        Q.scalarValue hn v (y * x))
    (a : Fˣ) (ha : ValuativeRel.valuation F (a : F) ≤ 1) :
    ∫ ξ in valuationTail (ValuativeRel.valuation F (((a : F) ^ n)⁻¹) * γ₀⁻¹),
        Q.scalarValue hn v (g⁻¹ * kpTransvectionLift σ hn hk ξ * x) ∂μF =
      (kpRootPowerCharacter σ H c n hA hσ Q.centralCharacter k k' a : ℂ) *
        ∫ ξ in valuationTail γ₀⁻¹,
          Q.scalarValue hn v (g⁻¹ * kpTransvectionLift σ hn hk ξ * x) ∂μF := by
  have ha0 : (a : F) ^ n ≠ 0 := pow_ne_zero _ a.ne_zero
  have hd : ((a : F) ^ n)⁻¹ ≠ 0 := inv_ne_zero ha0
  have hs := setIntegral_valuationTail_mul_left μF
    (fun ξ => Q.scalarValue hn v (g⁻¹ * kpTransvectionLift σ hn hk ξ * x)) hd γ₀⁻¹
    ((((kpTorusHalfModulus σ D hn (kpTorusPowerSection σ H c n hA hσ
      (kpRootDiagonal k k' a)).val : ℝ≥0) : ℝ) : ℂ) *
        (kpRootPowerCharacter σ H c n hA hσ Q.centralCharacter k k' a : ℂ)) (fun η hη => by
      have hvη : ValuativeRel.valuation F η ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hη)
      have hη0 : η ≠ 0 := (ValuativeRel.valuation F).ne_zero_iff.mp hvη
      have h1 : ValuativeRel.valuation F η⁻¹ < γ₀ := by
        rw [map_inv₀]
        exact vg_inv_lt_of_inv_lt hγ₀ hvη hη
      have h2 : ValuativeRel.valuation F ((a : F) ^ n * η⁻¹) < γ₀ := by
        refine lt_of_le_of_lt ?_ h1
        rw [map_mul, map_pow]
        calc ValuativeRel.valuation F (a : F) ^ n * ValuativeRel.valuation F η⁻¹
            ≤ 1 * ValuativeRel.valuation F η⁻¹ := mul_le_mul_left (pow_le_one' ha n) _
          _ = _ := one_mul _
      exact scalarValue_simple_tail hn H c hA hσ hk hg Q v x
        (W := {d | ValuativeRel.valuation F d < γ₀}) hW a hη0 h1 h2)
  rw [hs, kpTorusHalfModulus_kpTorusPowerSection_rootDiagonal hn H c hA hσ hk a]
  have hne : BaseChange.residueAbsoluteNNReal F (a : F) ≠ 0 := (map_ne_zero _).mpr a.ne_zero
  have hone : ((BaseChange.residueAbsoluteNNReal F ((a : F) ^ n)⁻¹ : ℝ) : ℂ) *
      (((BaseChange.residueAbsoluteNNReal F (a : F) ^ n : ℝ≥0) : ℝ) : ℂ) = 1 := by
    rw [map_inv₀, map_pow]
    push_cast
    exact inv_mul_cancel₀ (by exact_mod_cast pow_ne_zero n hne)
  rw [← mul_assoc, hone, one_mul]

end KPPrincipalSeriesCharacter

end Cover

/-! ### The rank-one Laurent continuation -/

section Main

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)
  {m n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t v : Fin (m + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
  {k k' : Fin (m + 1)} (hk : k.val + 1 = k'.val)
  {g : σ.Extension} (hg : projection σ g = permutation (m + 1) F (simpleReflection k k'))
  (μF : @Measure F (borel F)) (hF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure)

/-- The unramified twist `P_z` of a genuine inducing datum `P`. -/
local notation "𝒯" => KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ

namespace KPPrincipalSeriesCharacter

include hϖ hg hF in
/-- Kazhdan–Patterson, proof of Proposition I.2.3, p. 65: for a lift `g` of the simple reflection
`(k k')`, the scalar integral of the unramified twist `P_z` at the unramified section of `f`,
multiplied by the reciprocal Euler factor of the root power character, is a finite Laurent
polynomial in `z` on the rank-one convergence region `|ω_α^n(ϖ)| < 1`. -/
theorem isFiniteLaurentOn_simpleScalar (P : KPPrincipalSeriesCharacter σ D ε)
    (f : letI := D.topology; (P.principalSeries hn).obj) (x : σ.Extension) :
    IsFiniteLaurentOn
      {z | ‖(kpRootPowerCharacter σ H c n hA hσ (𝒯 P z).centralCharacter k k' ϖ : ℂ)‖ < 1}
      (fun z => kpInverseTateFactor ϖ
          (kpRootPowerCharacter σ H c n hA hσ (𝒯 P z).centralCharacter k k') *
        (𝒯 P z).simpleScalar hn hk g μF (P.unramifiedSectionEquiv hϖ hn z f) x) := by
  classical
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  let : μF.IsAddHaarMeasure := hF
  have hπ : FML.ord F (ϖ : F) = 1 := ord_eq_one_of_isUniformizingElement hϖ
  let χP := kpRootPowerCharacter σ H c n hA hσ P.centralCharacter k k'
  let χ := fun z => kpRootPowerCharacter σ H c n hA hσ (𝒯 P z).centralCharacter k k'
  have hχz (z : Fin (m + 1) → ℂˣ) :
      χ z = χP * Conductor.UnramifiedPrincipalSeries.character hϖ (z k ^ n / z k' ^ n) :=
    kpRootPowerCharacter_unramifiedTwist hϖ σ H c hA hσ P z k k'
  have hunit (z : Fin (m + 1) → ℂˣ) (a : Fˣ) (ha : a ∈ FML.unitGroup F) : χ z a = χP a := by
    rw [hχz z, MonoidHom.mul_apply, Conductor.UnramifiedPrincipalSeries.character_unit hϖ _
      ((Valuation.mem_unitGroup_iff F (ValuativeRel.valuation F) a).mp ha), mul_one]
  -- the scalar values of the unramified sections
  have hS (z : Fin (m + 1) → ℂˣ) (y : σ.Extension) :
      (𝒯 P z).scalarValue hn (P.unramifiedSectionEquiv hϖ hn z f) y =
        (kpUnramifiedMultiplier hϖ z y : ℂ) * P.scalarValue hn f y :=
    P.unramifiedSectionEquiv_scalarValue hϖ hn z f y
  obtain ⟨K₁, hK₁⟩ := P.scalarValue_exists_openSubgroup hn f
  let K : OpenSubgroup σ.Extension := K₁ ⊓ kpIntegralOpenSubgroup σ D
  have hKinv (z : Fin (m + 1) → ℂˣ) (y : σ.Extension) (k₀ : σ.Extension) (hk₀ : k₀ ∈ K) :
      (𝒯 P z).scalarValue hn (P.unramifiedSectionEquiv hϖ hn z f) (y * k₀) =
        (𝒯 P z).scalarValue hn (P.unramifiedSectionEquiv hϖ hn z f) y := by
    rw [hS, hS, kpUnramifiedMultiplier_mul_integral hϖ z y hk₀.2, hK₁ ⟨k₀, hk₀.1⟩ y]
  obtain ⟨γ₀, hγ₀, hsmall⟩ := exists_valuation_lt_conj_mem hn hk (g := g) K x
  have hW (z : Fin (m + 1) → ℂˣ) (d : F) (hd : ValuativeRel.valuation F d < γ₀)
      (y : σ.Extension) :
      (𝒯 P z).scalarValue hn (P.unramifiedSectionEquiv hϖ hn z f)
          (y * ((g * kpTransvectionLift σ hn hk d * g⁻¹) * x)) =
        (𝒯 P z).scalarValue hn (P.unramifiedSectionEquiv hϖ hn z f) (y * x) := by
    have h := hKinv z (y * x) _ (hsmall d hd)
    rwa [show y * x * (x⁻¹ * (g * kpTransvectionLift σ hn hk d * g⁻¹) * x) =
      y * ((g * kpTransvectionLift σ hn hk d * g⁻¹) * x) by group] at h
  -- the locally constant Laurent integrand
  let Ψ : σ.Extension → (Fin (m + 1) → ℂˣ) → ℂ :=
    fun y z => (kpUnramifiedMultiplier hϖ z y : ℂ) * P.scalarValue hn f y
  have hΨ : IsLocallyConstant Ψ := isLocallyConstant_of_mul_mem K fun y k₀ hk₀ =>
    funext fun z => by
      simp only [Ψ, kpUnramifiedMultiplier_mul_integral hϖ z y hk₀.2, hK₁ ⟨k₀, hk₀.1⟩ y]
  let h : F → σ.Extension := fun ξ => g⁻¹ * kpTransvectionLift σ hn hk ξ * x
  have hh : Continuous h :=
    (continuous_const.mul (continuous_kpTransvectionLift D hn hk)).mul continuous_const
  let ψ : F → (Fin (m + 1) → ℂˣ) → ℂ := fun ξ => Ψ (h ξ)
  have hψ : IsLocallyConstant ψ := hΨ.comp_continuous hh
  set S := {z | ‖(χ z ϖ : ℂ)‖ < 1}
  have hψL (ξ : F) : IsFiniteLaurentOn S (ψ ξ) :=
    ((IsFiniteLaurentOn.monomial (GeneralLinear.Iwasawa.exponent hϖ (projection σ (h ξ)))).mul
      (IsFiniteLaurentOn.const (P.scalarValue hn f (h ξ)))).congr fun z _ => by
        simp only [ψ, Ψ, kpUnramifiedMultiplier, kpUnramifiedIwasawaMultiplier, Units.coe_prod]
  have hψφ (z : Fin (m + 1) → ℂˣ) (ξ : F) : ψ ξ z =
      (𝒯 P z).scalarValue hn (P.unramifiedSectionEquiv hϖ hn z f)
        (g⁻¹ * kpTransvectionLift σ hn hk ξ * x) := (hS z _).symm
  -- the regions
  let Γ : ValuativeRel.ValueGroupWithZero F := γ₀⁻¹
  let Γ' : ValuativeRel.ValueGroupWithZero F :=
    ValuativeRel.valuation F (((ϖ : F) ^ n)⁻¹) * Γ
  have hϖ1 : ValuativeRel.valuation F (ϖ : F) ≤ 1 := hϖ.1.le
  have hΓ : Γ ≤ Γ' := by
    have hx0 : ValuativeRel.valuation F ((ϖ : F) ^ n) ≠ 0 :=
      (ValuativeRel.valuation F).ne_zero_iff.mpr (pow_ne_zero _ ϖ.ne_zero)
    have hx1 : ValuativeRel.valuation F ((ϖ : F) ^ n) ≤ 1 := by
      rw [map_pow]
      exact pow_le_one' hϖ1 n
    change Γ ≤ ValuativeRel.valuation F (((ϖ : F) ^ n)⁻¹) * Γ
    rw [map_inv₀]
    exact vg_le_inv_mul hx0 hx1 Γ
  have hB := IsFiniteLaurentOn.setIntegral_of_isLocallyConstant μF
    (isCompact_compl_valuationTail Γ) subset_rfl (measurableSet_valuationTail Γ).compl hψ hψL
  have hC := IsFiniteLaurentOn.setIntegral_of_isLocallyConstant μF
    (isCompact_compl_valuationTail Γ') (fun _ hξ => hξ.2)
    ((measurableSet_valuationTail Γ).diff (measurableSet_valuationTail Γ')) hψ hψL
  -- the reciprocal Euler factor
  have hfac : IsFiniteLaurentOn S (fun z => kpInverseTateFactor ϖ (χ z)) :=
    (IsFiniteLaurentOn.eval (kpRootEulerFactorPolynomial n ϖ χP k k')).congr fun z _ => by
      rw [kpRootEulerFactorPolynomial_eval hϖ, ← hχz z]
  -- convergence on the region
  have hint (z : Fin (m + 1) → ℂˣ) (hz : z ∈ S) :
      Integrable (fun ξ => (𝒯 P z).scalarValue hn
        (P.unramifiedSectionEquiv hϖ hn z f) (g⁻¹ * kpTransvectionLift σ hn hk ξ * x)) μF := by
    have hroot : rootValue F ((𝒯 P z).exponentCharacter hn ϖ) k k' < 1 := by
      rw [(𝒯 P z).rootValue_exponentCharacter_simple hn hk hπ]
      have h1 : ‖(χ z ϖ : ℂ)‖ < 1 := hz
      rw [← coe_nnnorm, (𝒯 P z).norm_kpRootPowerCharacter hn H c hA hσ
        (ne_of_succ hk) ϖ] at h1
      have h2 : ((𝒯 P z).powerAbs hn
          (torusLift σ ϖ (Pi.single k 1 - Pi.single k' 1)) : ℝ≥0) < 1 :=
        (pow_lt_one_iff_of_nonneg zero_le (ne_zero_of_cast_ne_zero hn)).mp (by exact_mod_cast h1)
      exact Units.val_lt_val.mp (by rwa [Units.val_one])
    exact (𝒯 P z).integrable_simpleScalar hn hk hg μF hF hπ hroot _ x
  have hsimple (z : Fin (m + 1) → ℂˣ) :
      (𝒯 P z).simpleScalar hn hk g μF (P.unramifiedSectionEquiv hϖ hn z f) x =
        ∫ ξ, (𝒯 P z).scalarValue hn (P.unramifiedSectionEquiv hϖ hn z f)
          (g⁻¹ * kpTransvectionLift σ hn hk ξ * x) ∂μF := rfl
  by_cases hur : ∀ a ∈ FML.unitGroup F, χP a = 1
  · refine ((hfac.mul hB).add hC).congr fun z hz => ?_
    have hfz : kpInverseTateFactor ϖ (χ z) = 1 - (χ z ϖ : ℂ) := by
      unfold kpInverseTateFactor
      split_ifs with h
      · rfl
      · exact absurd (fun a ha => (hunit z a ha).trans (hur a ha)) h
    have htail := (𝒯 P z).setIntegral_valuationTail_simple hn H c hA hσ hk hg μF
      (P.unramifiedSectionEquiv hϖ hn z f) x hγ₀ (hW z) ϖ hϖ1
    have key := integral_eq_of_valuationTail_geometric (hint z hz) hΓ (χ z ϖ : ℂ) htail
    simp only [hψφ, hsimple]
    rw [hfz]
    exact key.symm
  · push Not at hur
    obtain ⟨u, hu, hχu⟩ := hur
    have hvu : ValuativeRel.valuation F (u : F) = 1 :=
      (Valuation.mem_unitGroup_iff F (ValuativeRel.valuation F) u).mp hu
    refine (hfac.mul hB).congr fun z hz => ?_
    have htail := (𝒯 P z).setIntegral_valuationTail_simple hn H c hA hσ hk hg μF
      (P.unramifiedSectionEquiv hϖ hn z f) x hγ₀ (hW z) u hvu.le
    have hset : ValuativeRel.valuation F (((u : F) ^ n)⁻¹) * γ₀⁻¹ = γ₀⁻¹ := by
      rw [map_inv₀, map_pow, hvu, one_pow, inv_one, one_mul]
    rw [hset] at htail
    have hχ1 : (χ z u : ℂ) ≠ 1 := by
      rw [hunit z u hu]
      intro h1
      exact hχu (Units.val_eq_one.mp h1)
    have key := integral_eq_of_valuationTail_eq_mul (hint z hz) hχ1 htail
    simp only [hψφ, hsimple]
    rw [key]

end KPPrincipalSeriesCharacter

end Main

/-! ### The coordinate measure for a simple reflection -/

section Coordinate

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0) {k k' : Fin (m + 1)} (hk : k.val + 1 = k'.val)
  {g : σ.Extension} (hg : projection σ g = permutation (m + 1) F (simpleReflection k k'))
  (μF : @Measure F (borel F))

namespace KPPrincipalSeriesCharacter

/-- For a simple reflection, the integral over the lifted intertwining subgroup with the
coordinate measure is the integral over the single root coordinate. -/
theorem integral_kpInversionMeasure_simple (Q : KPPrincipalSeriesCharacter σ D ε)
    (v : letI := D.topology; (Q.principalSeries hn).obj) (x : σ.Extension) :
    ∫ a, Q.scalarValue hn v (g⁻¹ * a.val * x) ∂(kpInversionMeasure D hn hg μF) =
      Q.simpleScalar hn hk g μF v x := by
  let : MeasurableSpace F := borel F
  have hp : MeasurePreserving (@MeasurableEquiv.funUnique _ F (simpleRootUnique hk) _)
      (Measure.pi fun _ : InversionRoot (simpleReflection k k') => μF) μF := by
    let _ := simpleRootUnique hk
    convert measurePreserving_funUnique μF (InversionRoot (simpleReflection k k'))
  let φ : F → ℂ := fun c => Q.scalarValue hn v (g⁻¹ * kpTransvectionLift σ hn hk c * x)
  have hfun : (fun X => (fun a : kpIntertwiningSubgroup σ D hn g =>
      Q.scalarValue hn v (g⁻¹ * a.val * x))
        ⟨kpInversionLift σ hn (simpleReflection k k') X, kpInversionLift_mem hg X⟩) =
      φ ∘ (@MeasurableEquiv.funUnique _ F (simpleRootUnique hk) _) := by
    funext X
    change Q.scalarValue hn v (g⁻¹ * kpInversionLift σ hn (simpleReflection k k') X * x) =
      Q.scalarValue hn v (g⁻¹ * kpTransvectionLift σ hn hk (X (simpleRootUnique hk).default) * x)
    rw [kpInversionLift_simpleReflection hn hk X]
  rw [integral_kpInversionMeasure hg μF _, hfun]
  exact hp.integral_comp' φ

end KPPrincipalSeriesCharacter

end Coordinate

end Langlands.KazhdanPatterson
