import Langlands.BaseChange.WeylHaarScaling
import Langlands.HarmonicAnalysis.Basic
import Mathlib.NumberTheory.GaussSum

/-! # Shell integrals of an additive character on a nonarchimedean local field

For an additive character `ψ` trivial on the valuation ring and nontrivial on an element of
order `≥ -1`, the integrals `∫_{ord t = k} ψ(t⁻¹) Φ(t) dt` over the shells of fixed order:
they vanish for `k ≥ 2` (`setIntegral_ordShell_addChar_inv_eq_zero`), give a Gauss sum of the
residue field for `k = 1` (`setIntegral_ordShell_one_eq_gaussSum`) and a character sum for
`k ≤ 0` (`setIntegral_ordShell_of_nonpos`). These are the shell integrals in Kazhdan–Patterson's
computation of the rank-one intertwining operator on Whittaker functionals (*Metaplectic forms*,
Section I.3, Lemma I.3.3 and its proof). -/

noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal

namespace Langlands.KazhdanPatterson

universe u

section AddCharIntegral

variable {G : Type*} [AddGroup G] [MeasurableSpace G] [MeasurableAdd G] (μ : Measure G)
  [μ.IsAddLeftInvariant]

/-- The integral of an additive character over a measurable subgroup on which it is nontrivial
vanishes. -/
theorem setIntegral_addChar_eq_zero (L : AddSubgroup G) (hL : MeasurableSet (L : Set G))
    (χ : AddChar G ℂ) {x₀ : G} (hx₀ : x₀ ∈ L) (hχ : χ x₀ ≠ 1) :
    ∫ x in (L : Set G), χ x ∂μ = 0 := by
  have h : ∫ x, (L : Set G).indicator χ (x₀ + x) ∂μ = ∫ x, (L : Set G).indicator χ x ∂μ :=
    integral_add_left_eq_self _ x₀
  have h' : (fun x => (L : Set G).indicator χ (x₀ + x)) =
      fun x => χ x₀ * (L : Set G).indicator χ x := by
    funext x
    by_cases hx : x ∈ L
    · rw [Set.indicator_of_mem (L.add_mem hx₀ hx), Set.indicator_of_mem hx,
        AddChar.map_add_eq_mul]
    · have hx' : x₀ + x ∉ L := fun h => hx (by
        simpa using L.add_mem (L.neg_mem hx₀) h)
      rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx, mul_zero]
  rw [h', integral_const_mul, integral_indicator hL] at h
  have h₂ : (χ x₀ - 1) * ∫ x in (L : Set G), χ x ∂μ = 0 := by
    rw [sub_mul, h, one_mul, sub_self]
  exact (mul_eq_zero.mp h₂).resolve_left (sub_ne_zero.mpr hχ)

end AddCharIntegral

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

section Lattices

theorem ord_uniformizer_zpow (j : ℤ) :
    FML.ord F (LocalField.uniformizer F ^ j) = ((j : ℤ) : WithTop ℤ) := by
  have h1 : ∀ n : ℕ, FML.ord F (LocalField.uniformizer F ^ n) = ((n : ℤ) : WithTop ℤ) := by
    intro n
    rw [(FML.ord F).map_pow, LocalField.ord_uniformizer, nsmul_one]
    rfl
  cases j with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, h1]
  | negSucc n =>
    rw [zpow_negSucc, (FML.ord F).map_inv, h1]
    rfl

/-- The lattice of order at least `j` is the image of the valuation ring under multiplication
by `ϖ^j`. -/
theorem lattice_eq_image (j : ℤ) :
    (FML.lattice F j : Set F) = (fun c => LocalField.uniformizer F ^ j * c) ''
      ((ValuativeRel.valuation F).integer : Set F) := by
  have hπ : LocalField.uniformizer F ^ j ≠ 0 := zpow_ne_zero _ (LocalField.uniformizer_ne_zero F)
  ext x
  constructor
  · intro hx
    refine ⟨(LocalField.uniformizer F ^ j)⁻¹ * x, ?_, by field_simp⟩
    rw [SetLike.mem_coe, ← FML.ord_nonneg_iff_mem_integer, FML.ord_mul, (FML.ord F).map_inv,
      ord_uniformizer_zpow]
    change ((j : ℤ) : WithTop ℤ) ≤ FML.ord F x at hx
    generalize FML.ord F x = o at hx ⊢
    induction o using WithTop.recTopCoe with
    | top => simp
    | coe m =>
      have hm : j ≤ m := WithTop.coe_le_coe.mp hx
      change ((0 : ℤ) : WithTop ℤ) ≤ ((-j + m : ℤ) : WithTop ℤ)
      exact WithTop.coe_le_coe.mpr (by omega)
  · rintro ⟨c, hc, rfl⟩
    change _ ≤ FML.ord F _
    rw [FML.ord_mul, ord_uniformizer_zpow]
    have hc' : 0 ≤ FML.ord F c := (FML.ord_nonneg_iff_mem_integer F c).mpr hc
    simpa using add_le_add_right hc' ((j : ℤ) : WithTop ℤ)

theorem isCompact_lattice (j : ℤ) : IsCompact (FML.lattice F j : Set F) := by
  rw [lattice_eq_image]
  exact (IsNonarchimedeanLocalField.isCompact_closedBall F 1).image
    (continuous_const.mul continuous_id)

theorem isOpen_lattice (j : ℤ) : IsOpen (FML.lattice F j : Set F) := by
  have hπ : LocalField.uniformizer F ^ j ≠ 0 := zpow_ne_zero _ (LocalField.uniformizer_ne_zero F)
  rw [lattice_eq_image]
  exact (Homeomorph.mulLeft₀ _ hπ).isOpenMap _ (Valuation.isOpen_integer
    (v := ValuativeRel.valuation F))

theorem isClosed_lattice (j : ℤ) : IsClosed (FML.lattice F j : Set F) :=
  (isCompact_lattice j).isClosed

/-- The shell of elements of order exactly `k`. -/
def ordShell (k : ℤ) : Set F := {t | FML.ord F t = ((k : ℤ) : WithTop ℤ)}

theorem ordShell_eq_diff (k : ℤ) :
    (ordShell k : Set F) = (FML.lattice F k : Set F) \ (FML.lattice F (k + 1) : Set F) := by
  ext t
  simp only [ordShell, Set.mem_ofPred_eq, Set.mem_sdiff, SetLike.mem_coe, FML.mem_lattice]
  generalize FML.ord F t = o
  induction o using WithTop.recTopCoe with
  | top => simp
  | coe m =>
    constructor
    · intro h
      have hm : m = k := by exact_mod_cast h
      subst hm
      exact ⟨le_rfl, fun h' => by
        have := WithTop.coe_le_coe.mp h'
        omega⟩
    · rintro ⟨h₁, h₂⟩
      have h₁' : k ≤ m := WithTop.coe_le_coe.mp h₁
      have h₂' : ¬ k + 1 ≤ m := fun h => h₂ (WithTop.coe_le_coe.mpr h)
      have : m = k := by omega
      rw [this]

theorem isCompact_ordShell (k : ℤ) : IsCompact (ordShell k : Set F) := by
  rw [ordShell_eq_diff]
  exact (isCompact_lattice k).diff (isOpen_lattice (k + 1))

theorem measurableSet_ordShell [MeasurableSpace F] [BorelSpace F] (k : ℤ) :
    MeasurableSet (ordShell k : Set F) := by
  rw [ordShell_eq_diff]
  exact (isClosed_lattice k).measurableSet.diff (isOpen_lattice (k + 1)).measurableSet

theorem ne_zero_of_mem_ordShell {k : ℤ} {t : F} (ht : t ∈ ordShell k) : t ≠ 0 := by
  intro h
  rw [ordShell, Set.mem_ofPred_eq, h, FML.ord_zero] at ht
  exact WithTop.top_ne_coe ht

end Lattices

/-- A unit congruent to one modulo the maximal ideal has order zero. -/
theorem ord_one_add_eq_zero {x : F} (hx : 0 < FML.ord F x) : FML.ord F (1 + x) = 0 := by
  rw [(FML.ord F).map_add_eq_of_lt_left (by rwa [FML.ord_one]), FML.ord_one]

theorem residueAbsoluteNNReal_one_add {x : F} (hx : 0 < FML.ord F x) :
    BaseChange.residueAbsoluteNNReal F (1 + x) = 1 := by
  apply Subtype.ext
  change LocalField.residueNormalizedAbsoluteValue F (1 + x) = 1
  have h := LocalField.residueNormalizedAbsoluteValue_of_ord_eq F
    (x := 1 + x) (n := 0) (by rw [ord_one_add_eq_zero hx]; rfl)
  simpa using h

theorem le_ord_mul {a b : F} {i j : ℤ} (ha : ((i : ℤ) : WithTop ℤ) ≤ FML.ord F a)
    (hb : ((j : ℤ) : WithTop ℤ) ≤ FML.ord F b) :
    ((i + j : ℤ) : WithTop ℤ) ≤ FML.ord F (a * b) := by
  rw [FML.ord_mul, WithTop.coe_add]
  exact add_le_add ha hb

theorem ord_inv_of_eq {t : F} {k : ℤ} (ht : FML.ord F t = ((k : ℤ) : WithTop ℤ)) :
    FML.ord F t⁻¹ = ((-k : ℤ) : WithTop ℤ) := by
  rw [(FML.ord F).map_inv, ht]
  rfl

theorem ord_mul_one_add {x t : F} (hx : 0 < FML.ord F x) :
    FML.ord F ((1 + x) * t) = FML.ord F t := by
  rw [FML.ord_mul, ord_one_add_eq_zero hx, zero_add]

/-- For `k ≥ 2`, `x` of order at least `k - 1` and `t` of order `k`, an additive character trivial
on the valuation ring satisfies `ψ(((1 + x) t)⁻¹) = ψ(t⁻¹) ψ(-x t⁻¹)`. -/
theorem addChar_inv_mul_one_add (ψ : AddChar F ℂ) (hψ0 : ∀ z ∈ FML.lattice F 0, ψ z = 1)
    {k : ℤ} (hk : 2 ≤ k) {x t : F} (hx : x ∈ FML.lattice F (k - 1)) (ht : t ∈ ordShell k) :
    ψ ((1 + x) * t)⁻¹ = ψ t⁻¹ * ψ (x * -t⁻¹) := by
  have hxpos : 0 < FML.ord F x :=
    lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < k - 1)) hx
  have ht0 : t ≠ 0 := ne_zero_of_mem_ordShell ht
  have hx1 : FML.ord F (1 + x) = 0 := ord_one_add_eq_zero hxpos
  have hx0 : (1 + x : F) ≠ 0 := fun h => by
    rw [h, FML.ord_zero] at hx1
    exact WithTop.top_ne_coe hx1
  have hid : ((1 + x) * t)⁻¹ = t⁻¹ + x * -t⁻¹ + x * x * t⁻¹ * (1 + x)⁻¹ := by
    field_simp
    ring
  have hrest : ψ (x * x * t⁻¹ * (1 + x)⁻¹) = 1 := by
    apply hψ0
    rw [FML.mem_lattice]
    have htinv : FML.ord F t⁻¹ = ((-k : ℤ) : WithTop ℤ) := ord_inv_of_eq ht
    have hinv : FML.ord F (1 + x)⁻¹ = ((-(0 : ℤ) : ℤ) : WithTop ℤ) :=
      ord_inv_of_eq (k := 0) hx1
    have h := le_ord_mul (le_ord_mul (le_ord_mul hx hx) htinv.ge) hinv.ge
    refine le_trans (WithTop.coe_le_coe.mpr ?_) h
    omega
  rw [hid, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, hrest, mul_one]

section Shell

variable [MeasurableSpace F] [BorelSpace F]

/-- Multiplication by a unit congruent to one preserves every additive Haar measure. -/
theorem measurePreserving_mul_one_add (μF : Measure F) [μF.IsAddHaarMeasure] {x : F}
    (hx : 0 < FML.ord F x) : MeasurePreserving (fun t => (1 + x) * t) μF μF := by
  have hx0 : (1 + x : F) ≠ 0 := fun h => by
    have := ord_one_add_eq_zero hx
    rw [h, FML.ord_zero] at this
    exact WithTop.top_ne_coe this
  refine ⟨(continuous_const.mul continuous_id).measurable, ?_⟩
  rw [BaseChange.map_mul_residueAbsolute F μF _ hx0, residueAbsoluteNNReal_one_add hx, inv_one,
    one_smul]

end Shell

section ShellVanishing

variable [MeasurableSpace F] [BorelSpace F]

/-- **Vanishing of deep shell integrals.** Let `ψ` be a continuous additive character trivial on
the valuation ring and nontrivial on the elements of order at least `-1`. If `g` is continuous on
the shell of order `k ≥ 2` and invariant there under multiplication by `1 + x` for `x` of order at
least `k - 1`, then `∫_{ord t = k} ψ(t⁻¹) g(t) dt = 0`. -/
theorem setIntegral_ordShell_addChar_inv_eq_zero (μF : Measure F) [μF.IsAddHaarMeasure]
    (ψ : AddChar F ℂ) (hψc : Continuous ψ) (hψ0 : ∀ z ∈ FML.lattice F 0, ψ z = 1)
    {y : F} (hy : ((-1 : ℤ) : WithTop ℤ) ≤ FML.ord F y) (hψy : ψ y ≠ 1)
    {k : ℤ} (hk : 2 ≤ k) (g : F → ℂ) (hg : ContinuousOn g (ordShell k))
    (hginv : ∀ x ∈ FML.lattice F (k - 1), ∀ t ∈ ordShell k, g ((1 + x) * t) = g t) :
    ∫ t in ordShell k, ψ t⁻¹ * g t ∂μF = 0 := by
  have : SecondCountableTopology F := HarmonicAnalysis.GeneralLocalField.secondCountableTopology F
  set S : Set F := ordShell k with hS
  set L : AddSubgroup F := (FML.lattice F (k - 1)).toAddSubgroup with hL
  have hSm : MeasurableSet S := measurableSet_ordShell k
  have hLm : MeasurableSet (L : Set F) := (isClosed_lattice (k - 1)).measurableSet
  set I : ℂ := ∫ t in S, ψ t⁻¹ * g t ∂μF with hI
  -- the integrand after averaging
  let Φ : F → F → ℂ := fun x t => ψ t⁻¹ * g t * ψ (x * -t⁻¹)
  -- Step 1: the integral is unchanged by `t ↦ (1 + x) t`.
  have hstep : ∀ x ∈ (L : Set F), I = ∫ t in S, Φ x t ∂μF := by
    intro x hx
    have hxpos : 0 < FML.ord F x :=
      lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < k - 1)) hx
    have hx0 : (1 + x : F) ≠ 0 := fun h => by
      have := ord_one_add_eq_zero hxpos
      rw [h, FML.ord_zero] at this
      exact WithTop.top_ne_coe this
    have hmp := measurePreserving_mul_one_add μF hxpos
    have hemb : MeasurableEmbedding (fun t : F => (1 + x) * t) :=
      (Homeomorph.mulLeft₀ (1 + x) hx0).measurableEmbedding
    have hpre : (fun t : F => (1 + x) * t) ⁻¹' S = S := by
      ext t
      change FML.ord F ((1 + x) * t) = _ ↔ FML.ord F t = _
      rw [ord_mul_one_add hxpos]
    have h := hmp.setIntegral_preimage_emb hemb (fun t => ψ t⁻¹ * g t) S
    rw [hpre] at h
    rw [hI, ← h]
    refine setIntegral_congr_fun hSm fun t ht => ?_
    change ψ ((1 + x) * t)⁻¹ * g ((1 + x) * t) = ψ t⁻¹ * g t * ψ (x * -t⁻¹)
    rw [addChar_inv_mul_one_add ψ hψ0 hk hx ht, hginv x hx t ht]
    ring
  -- Step 2: the inner integral over `x` vanishes.
  have hinner : ∀ t ∈ S, ∫ x in (L : Set F), Φ x t ∂μF = 0 := by
    intro t ht
    have ht0 : t ≠ 0 := ne_zero_of_mem_ordShell ht
    let χ : AddChar F ℂ := ψ.compAddMonoidHom (AddMonoidHom.mulRight (-t⁻¹))
    have hmem : -(y * t) ∈ L := by
      have h := le_ord_mul hy (le_of_eq ht.symm)
      change _ ≤ FML.ord F (-(y * t))
      rw [FML.ord_neg]
      refine le_trans (WithTop.coe_le_coe.mpr ?_) h
      omega
    have hχ : χ (-(y * t)) ≠ 1 := by
      change ψ (-(y * t) * -t⁻¹) ≠ 1
      rwa [neg_mul_neg, mul_assoc, mul_inv_cancel₀ ht0, mul_one]
    have h0 := setIntegral_addChar_eq_zero μF L hLm χ hmem hχ
    change ∫ x in (L : Set F), ψ t⁻¹ * g t * χ x ∂μF = 0
    rw [integral_const_mul, h0, mul_zero]
  -- Step 3: Fubini on the compact set `L × S`.
  have hLfin : μF (L : Set F) ≠ ∞ := (isCompact_lattice (k - 1)).measure_lt_top.ne
  have hSfin : μF S ≠ ∞ := (isCompact_ordShell k).measure_lt_top.ne
  have : IsFiniteMeasure (μF.restrict (L : Set F)) := isFiniteMeasure_restrict.mpr hLfin
  have : IsFiniteMeasure (μF.restrict S) := isFiniteMeasure_restrict.mpr hSfin
  have hcont : ContinuousOn (Function.uncurry Φ) ((L : Set F) ×ˢ S) := by
    have hinv : ContinuousOn (fun p : F × F => p.2⁻¹) ((L : Set F) ×ˢ S) :=
      continuousOn_snd.inv₀ fun p hp => ne_zero_of_mem_ordShell hp.2
    have hg' : ContinuousOn (fun p : F × F => g p.2) ((L : Set F) ×ˢ S) :=
      hg.comp continuousOn_snd fun p hp => hp.2
    exact ((hψc.comp_continuousOn hinv).mul hg').mul
      (hψc.comp_continuousOn (continuousOn_fst.mul hinv.neg))
  have hint : Integrable (Function.uncurry Φ) ((μF.restrict (L : Set F)).prod (μF.restrict S)) := by
    rw [Measure.prod_restrict]
    exact hcont.integrableOn_compact ((isCompact_lattice (k - 1)).prod (isCompact_ordShell _))
  have hswap := integral_integral_swap hint
  have hpos : 0 < μF.real (L : Set F) := by
    refine ENNReal.toReal_pos ?_ hLfin
    exact ((isOpen_lattice (k - 1)).measure_pos μF ⟨0, (L).zero_mem⟩).ne'
  have hmain : μF.real (L : Set F) • I = 0 := by
    calc μF.real (L : Set F) • I = ∫ _ in (L : Set F), I ∂μF := (setIntegral_const I).symm
      _ = ∫ x in (L : Set F), ∫ t in S, Φ x t ∂μF ∂μF := setIntegral_congr_fun hLm hstep
      _ = ∫ t in S, ∫ x in (L : Set F), Φ x t ∂μF ∂μF := hswap
      _ = ∫ t in S, (0 : ℂ) ∂μF := setIntegral_congr_fun hSm hinner
      _ = 0 := integral_zero _ _
  exact (smul_eq_zero.mp hmain).resolve_left hpos.ne'

end ShellVanishing

section ResidueClasses

open scoped ValuativeRel

/-- A chosen representative in the valuation ring of a residue class. -/
def residueLift (a : 𝓀[F]) : F := ((IsLocalRing.residue_surjective a).choose : 𝒪[F])

theorem residueLift_mem (a : 𝓀[F]) : residueLift a ∈ 𝒪[F] :=
  (IsLocalRing.residue_surjective a).choose.property

theorem residue_residueLift (a : 𝓀[F]) :
    IsLocalRing.residue 𝒪[F] ⟨residueLift a, residueLift_mem a⟩ = a :=
  (IsLocalRing.residue_surjective a).choose_spec

/-- Two integral elements have the same residue class iff their difference has positive order. -/
theorem residue_eq_residue_iff {x y : 𝒪[F]} :
    IsLocalRing.residue 𝒪[F] x = IsLocalRing.residue 𝒪[F] y ↔
      ((1 : ℤ) : WithTop ℤ) ≤ FML.ord F ((x : F) - y) := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
    FML.mem_maximalIdeal_iff_ord_pos F (x - y)]
  have hc : ((x - y : 𝒪[F]) : F) = (x : F) - y := rfl
  rw [hc]
  generalize FML.ord F ((x : F) - y) = o
  induction o using WithTop.recTopCoe with
  | top => simp
  | coe m =>
    rw [← WithTop.coe_zero, WithTop.coe_lt_coe, WithTop.coe_le_coe]
    omega

theorem ord_residueLift_of_ne_zero {a : 𝓀[F]} (ha : a ≠ 0) : FML.ord F (residueLift a) = 0 := by
  have h0 : 0 ≤ FML.ord F (residueLift a) :=
    (FML.ord_nonneg_iff_mem_integer F _).mpr (residueLift_mem a)
  refine le_antisymm (not_lt.mp fun hpos => ha ?_) h0
  rw [← residue_residueLift a, IsLocalRing.residue_eq_zero_iff]
  exact (FML.mem_maximalIdeal_iff_ord_pos F _).mpr hpos

/-- The residue-class cell `{t | ord (t - ϖ^k ã) ≥ k + 1}` of the shell of order `k`. -/
def shellCell (k : ℤ) (a : 𝓀[F]) : Set F :=
  {t | t - LocalField.uniformizer F ^ k * residueLift a ∈ FML.lattice F (k + 1)}

theorem ord_uniformizer_zpow_mul_residueLift (k : ℤ) {a : 𝓀[F]} (ha : a ≠ 0) :
    FML.ord F (LocalField.uniformizer F ^ k * residueLift a) = ((k : ℤ) : WithTop ℤ) := by
  rw [FML.ord_mul, ord_uniformizer_zpow, ord_residueLift_of_ne_zero ha, add_zero]

theorem uniformizer_zpow_mul_residueLift_mem_ordShell (k : ℤ) {a : 𝓀[F]} (ha : a ≠ 0) :
    LocalField.uniformizer F ^ k * residueLift a ∈ ordShell k :=
  ord_uniformizer_zpow_mul_residueLift k ha

theorem shellCell_subset_ordShell (k : ℤ) {a : 𝓀[F]} (ha : a ≠ 0) :
    shellCell k a ⊆ ordShell k := by
  intro t ht
  set c := LocalField.uniformizer F ^ k * residueLift a
  have hc : FML.ord F c = ((k : ℤ) : WithTop ℤ) := ord_uniformizer_zpow_mul_residueLift k ha
  have hlt : FML.ord F c < FML.ord F (t - c) := by
    rw [hc]
    exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega : k < k + 1)) ht
  change FML.ord F t = _
  rw [show t = c + (t - c) by ring, (FML.ord F).map_add_eq_of_lt_left hlt, hc]

theorem ordShell_eq_iUnion_shellCell (k : ℤ) :
    (ordShell k : Set F) = ⋃ a : 𝓀[F]ˣ, shellCell k (a : 𝓀[F]) := by
  ext t
  simp only [Set.mem_iUnion]
  constructor
  · intro ht
    have hπ : LocalField.uniformizer F ^ k ≠ 0 :=
      zpow_ne_zero _ (LocalField.uniformizer_ne_zero F)
    set x : F := LocalField.uniformizer F ^ (-k) * t with hxdef
    have hxord : FML.ord F x = 0 := by
      rw [hxdef, FML.ord_mul, ord_uniformizer_zpow, show FML.ord F t = _ from ht]
      change ((-k + k : ℤ) : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ)
      rw [neg_add_cancel]
    have hx : x ∈ 𝒪[F] := (FML.ord_nonneg_iff_mem_integer F x).mp hxord.ge
    set a : 𝓀[F] := IsLocalRing.residue 𝒪[F] ⟨x, hx⟩ with hadef
    have ha : a ≠ 0 := by
      intro h0
      rw [hadef, IsLocalRing.residue_eq_zero_iff, FML.mem_maximalIdeal_iff_ord_pos] at h0
      change 0 < FML.ord F x at h0
      rw [hxord] at h0
      exact lt_irrefl _ h0
    refine ⟨Units.mk0 a ha, ?_⟩
    change t - LocalField.uniformizer F ^ k * residueLift a ∈ FML.lattice F (k + 1)
    have hxa : ((1 : ℤ) : WithTop ℤ) ≤ FML.ord F (x - residueLift a) := by
      have h := (residue_eq_residue_iff (x := ⟨x, hx⟩) (y := ⟨residueLift a, residueLift_mem a⟩)).mp
        (by rw [residue_residueLift])
      exact h
    have heq : t - LocalField.uniformizer F ^ k * residueLift a =
        LocalField.uniformizer F ^ k * (x - residueLift a) := by
      rw [hxdef, mul_sub, ← mul_assoc, ← zpow_add₀ (LocalField.uniformizer_ne_zero F),
        add_neg_cancel, zpow_zero, one_mul]
    rw [heq, FML.mem_lattice]
    exact le_ord_mul (ord_uniformizer_zpow k).ge hxa
  · rintro ⟨a, ha⟩
    exact shellCell_subset_ordShell k a.ne_zero ha

theorem pairwise_disjoint_shellCell (k : ℤ) :
    Pairwise (Function.onFun Disjoint fun a : 𝓀[F]ˣ => shellCell k (a : 𝓀[F])) := by
  intro a b hab
  refine Set.disjoint_left.mpr fun t hta htb => hab ?_
  have hd : LocalField.uniformizer F ^ k * (residueLift (b : 𝓀[F]) - residueLift (a : 𝓀[F])) ∈
      FML.lattice F (k + 1) := by
    have h := (FML.lattice F (k + 1)).sub_mem hta htb
    rwa [show t - LocalField.uniformizer F ^ k * residueLift (a : 𝓀[F]) -
        (t - LocalField.uniformizer F ^ k * residueLift (b : 𝓀[F])) =
        LocalField.uniformizer F ^ k * (residueLift (b : 𝓀[F]) - residueLift (a : 𝓀[F])) by ring]
      at h
  have h1 : ((1 : ℤ) : WithTop ℤ) ≤
      FML.ord F (residueLift (b : 𝓀[F]) - residueLift (a : 𝓀[F])) := by
    have hm := le_ord_mul (ord_uniformizer_zpow (F := F) (-k)).ge hd
    rw [← mul_assoc, ← zpow_add₀ (LocalField.uniformizer_ne_zero F), neg_add_cancel, zpow_zero,
      one_mul] at hm
    refine le_trans (WithTop.coe_le_coe.mpr ?_) hm
    omega
  have h2 := (residue_eq_residue_iff (x := ⟨residueLift (b : 𝓀[F]), residueLift_mem _⟩)
    (y := ⟨residueLift (a : 𝓀[F]), residueLift_mem _⟩)).mpr h1
  rw [residue_residueLift, residue_residueLift] at h2
  exact (Units.ext h2).symm

variable [MeasurableSpace F] [BorelSpace F]

theorem measurableSet_shellCell (k : ℤ) (a : 𝓀[F]) : MeasurableSet (shellCell k a) :=
  (isClosed_lattice (k + 1)).measurableSet.preimage
    (continuous_id.sub continuous_const).measurable

theorem measure_shellCell (μF : Measure F) [μF.IsAddHaarMeasure] (k : ℤ) (a : 𝓀[F]) :
    μF (shellCell k a) = μF (FML.lattice F (k + 1) : Set F) := by
  have h : shellCell k a = (fun t => t + -(LocalField.uniformizer F ^ k * residueLift a)) ⁻¹'
      (FML.lattice F (k + 1) : Set F) := by
    ext t
    simp only [shellCell, Set.mem_preimage, SetLike.mem_coe, sub_eq_add_neg]
    rfl
  rw [h, measure_preimage_add_right]

/-- **Residue-class decomposition of a shell.** If `f` is invariant on the shell of order `k`
under translation by the lattice of order `k + 1`, then its integral over the shell is the
volume of that lattice times the sum of `f` over the representatives `ϖ^k ã`, `a ∈ 𝓀ˣ`. -/
theorem setIntegral_ordShell_eq_finsum (μF : Measure F) [μF.IsAddHaarMeasure] (k : ℤ)
    (f : F → ℂ) (hf : ∀ t ∈ ordShell k, ∀ y ∈ FML.lattice F (k + 1), f (t + y) = f t) :
    ∫ t in ordShell k, f t ∂μF = μF.real (FML.lattice F (k + 1) : Set F) •
      ∑ᶠ a : 𝓀[F]ˣ, f (LocalField.uniformizer F ^ k * residueLift (a : 𝓀[F])) := by
  classical
  have : Fintype 𝓀[F]ˣ := Fintype.ofFinite _
  have hL : μF (FML.lattice F (k + 1) : Set F) ≠ ∞ :=
    (isCompact_lattice (k + 1)).measure_lt_top.ne
  have hconst : ∀ a : 𝓀[F]ˣ, ∀ t ∈ shellCell k (a : 𝓀[F]),
      f t = f (LocalField.uniformizer F ^ k * residueLift (a : 𝓀[F])) := by
    intro a t ht
    have h := hf _ (uniformizer_zpow_mul_residueLift_mem_ordShell k a.ne_zero) _ ht
    rwa [add_sub_cancel] at h
  rw [finsum_eq_sum_of_fintype, ordShell_eq_iUnion_shellCell,
    integral_iUnion_fintype (fun a => measurableSet_shellCell k _) (pairwise_disjoint_shellCell k)
      fun a => (integrableOn_const (by rw [measure_shellCell]; exact hL)).congr_fun
        (fun t ht => (hconst a t ht).symm) (measurableSet_shellCell k _),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [setIntegral_congr_fun (measurableSet_shellCell k _) (hconst a), setIntegral_const]
  congr 1
  simp only [Measure.real, measure_shellCell]

end ResidueClasses

section GaussShell

open scoped ValuativeRel

theorem residueLift_ne_zero {a : 𝓀[F]} (ha : a ≠ 0) : residueLift a ≠ 0 := fun h => by
  have := ord_residueLift_of_ne_zero ha
  rw [h, FML.ord_zero] at this
  exact WithTop.top_ne_coe this

theorem residueLift_inv_mem {a : 𝓀[F]} (ha : a ≠ 0) : (residueLift a)⁻¹ ∈ 𝒪[F] := by
  rw [← FML.ord_nonneg_iff_mem_integer, (FML.ord F).map_inv, ord_residueLift_of_ne_zero ha,
    neg_zero]

theorem residue_residueLift_inv {a : 𝓀[F]} (ha : a ≠ 0) :
    IsLocalRing.residue 𝒪[F] ⟨(residueLift a)⁻¹, residueLift_inv_mem ha⟩ = a⁻¹ := by
  have h1 : (⟨residueLift a, residueLift_mem a⟩ * ⟨(residueLift a)⁻¹, residueLift_inv_mem ha⟩ :
      𝒪[F]) = 1 := Subtype.ext (mul_inv_cancel₀ (residueLift_ne_zero ha))
  have h2 := congrArg (IsLocalRing.residue 𝒪[F]) h1
  rw [map_mul, map_one, residue_residueLift] at h2
  exact eq_inv_of_mul_eq_one_right h2

variable (ψ : AddChar F ℂ) (hψ0 : ∀ z ∈ FML.lattice F 0, ψ z = 1)

include hψ0 in
theorem addChar_uniformizer_inv_mul_eq {x y : 𝒪[F]}
    (h : IsLocalRing.residue 𝒪[F] x = IsLocalRing.residue 𝒪[F] y) :
    ψ ((LocalField.uniformizer F)⁻¹ * x) = ψ ((LocalField.uniformizer F)⁻¹ * y) := by
  have hxy := residue_eq_residue_iff.mp h
  have hmem : (LocalField.uniformizer F)⁻¹ * ((x : F) - y) ∈ FML.lattice F 0 := by
    rw [FML.mem_lattice]
    have hπ : FML.ord F (LocalField.uniformizer F)⁻¹ = ((-1 : ℤ) : WithTop ℤ) :=
      ord_inv_of_eq (LocalField.ord_uniformizer F)
    exact le_trans (WithTop.coe_le_coe.mpr (by omega)) (le_ord_mul hπ.ge hxy)
  rw [show (LocalField.uniformizer F)⁻¹ * (x : F) =
      (LocalField.uniformizer F)⁻¹ * y + (LocalField.uniformizer F)⁻¹ * ((x : F) - y) by ring,
    AddChar.map_add_eq_mul, hψ0 _ hmem, mul_one]

/-- The additive character `a ↦ ψ(ϖ⁻¹ ã)` of the residue field attached to an additive character
`ψ` trivial on the valuation ring. -/
def residueAddChar : AddChar 𝓀[F] ℂ where
  toFun a := ψ ((LocalField.uniformizer F)⁻¹ * residueLift a)
  map_zero_eq_one' := by
    have h := addChar_uniformizer_inv_mul_eq ψ hψ0 (x := ⟨residueLift 0, residueLift_mem 0⟩)
      (y := 0) (by rw [residue_residueLift, map_zero])
    simpa using h
  map_add_eq_mul' a b := by
    have h := addChar_uniformizer_inv_mul_eq ψ hψ0
      (x := ⟨residueLift (a + b), residueLift_mem _⟩)
      (y := ⟨residueLift a, residueLift_mem a⟩ + ⟨residueLift b, residueLift_mem b⟩)
      (by rw [map_add, residue_residueLift, residue_residueLift, residue_residueLift])
    change ψ ((LocalField.uniformizer F)⁻¹ * residueLift (a + b)) =
      ψ ((LocalField.uniformizer F)⁻¹ * residueLift a) *
        ψ ((LocalField.uniformizer F)⁻¹ * residueLift b)
    rw [h, ← AddChar.map_add_eq_mul, ← mul_add]
    rfl

theorem residueAddChar_residue (x : 𝒪[F]) :
    residueAddChar ψ hψ0 (IsLocalRing.residue 𝒪[F] x) = ψ ((LocalField.uniformizer F)⁻¹ * x) :=
  addChar_uniformizer_inv_mul_eq ψ hψ0 (residue_residueLift _)

/-- The residue character is nontrivial when `ψ` is nontrivial on the elements of order `≥ -1`. -/
theorem residueAddChar_ne_one {y : F} (hy : ((-1 : ℤ) : WithTop ℤ) ≤ FML.ord F y)
    (hψy : ψ y ≠ 1) : residueAddChar ψ hψ0 ≠ 1 := by
  intro h1
  have hmem : LocalField.uniformizer F * y ∈ 𝒪[F] := by
    rw [← FML.ord_nonneg_iff_mem_integer]
    have h := le_ord_mul (LocalField.ord_uniformizer F).ge hy
    exact le_trans (WithTop.coe_le_coe.mpr (by omega)) h
  have h := residueAddChar_residue ψ hψ0 ⟨_, hmem⟩
  rw [h1, AddChar.one_apply] at h
  apply hψy
  rw [h]
  congr 1
  change y = (LocalField.uniformizer F)⁻¹ * (LocalField.uniformizer F * y)
  rw [← mul_assoc, inv_mul_cancel₀ (LocalField.uniformizer_ne_zero F), one_mul]

include hψ0 in
/-- On the shell of order one, `t ↦ ψ(t⁻¹)` is invariant under the lattice of order two. -/
theorem addChar_inv_add_of_mem_ordShell_one {t y : F} (ht : t ∈ ordShell 1)
    (hy : y ∈ FML.lattice F 2) : ψ (t + y)⁻¹ = ψ t⁻¹ := by
  have ht' : FML.ord F t = ((1 : ℤ) : WithTop ℤ) := ht
  have hlt : FML.ord F t < FML.ord F y := by
    rw [ht']
    exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega : (1 : ℤ) < 2)) hy
  have hty : FML.ord F (t + y) = ((1 : ℤ) : WithTop ℤ) := by
    rw [(FML.ord F).map_add_eq_of_lt_left hlt, ht']
  have ht0 : t ≠ 0 := ne_zero_of_mem_ordShell ht
  have hty0 : t + y ≠ 0 := ne_zero_of_mem_ordShell (k := 1) hty
  have hid : (t + y)⁻¹ = t⁻¹ + -y * t⁻¹ * (t + y)⁻¹ := by
    field_simp
    ring
  have hmem : -y * t⁻¹ * (t + y)⁻¹ ∈ FML.lattice F 0 := by
    rw [FML.mem_lattice]
    have h := le_ord_mul (le_ord_mul (show ((2 : ℤ) : WithTop ℤ) ≤ FML.ord F (-y) by
      rw [FML.ord_neg]; exact hy) (ord_inv_of_eq ht').ge) (ord_inv_of_eq hty).ge
    exact le_trans (WithTop.coe_le_coe.mpr (by omega)) h
  rw [hid, AddChar.map_add_eq_mul, hψ0 _ hmem, mul_one]

/-- Over a finite field, a sum over all elements of a function vanishing at zero is the sum over
the units. -/
theorem sum_eq_sum_units_of_map_zero {K : Type*} [Field K] [Fintype K] [Fintype Kˣ]
    (f : K → ℂ) (hf : f 0 = 0) : ∑ b : K, f b = ∑ b : Kˣ, f b := by
  symm
  refine Finset.sum_bij_ne_zero (fun a _ _ => (a : K)) (fun _ _ _ => Finset.mem_univ _)
    (fun a _ _ b _ _ h => Units.ext h) (fun b _ hb => ?_) (fun _ _ _ => rfl)
  have hb0 : b ≠ 0 := fun h => hb (h ▸ hf)
  exact ⟨Units.mk0 b hb0, Finset.mem_univ _, by simpa using hb, rfl⟩

variable [MeasurableSpace F] [BorelSpace F]

/-- **The Gauss shell.** If `Φ` is invariant on the shell of order one under the lattice of order
two and transforms on the residue-class representatives by a multiplicative character `χ` of the
residue field, then `∫_{ord t = 1} ψ(t⁻¹) Φ(t) dt = vol(𝔭²) · G(χ⁻¹, ψ₀) · Φ(ϖ)`, where `ψ₀` is
the residue character of `ψ` and `G` the Gauss sum. -/
theorem setIntegral_ordShell_one_eq_gaussSum [Fintype 𝓀[F]] (μF : Measure F)
    [μF.IsAddHaarMeasure] (Φ : F → ℂ)
    (hΦ : ∀ t ∈ ordShell 1, ∀ y ∈ FML.lattice F 2, Φ (t + y) = Φ t)
    (χ : MulChar 𝓀[F] ℂ)
    (hχ : ∀ a : 𝓀[F]ˣ, Φ (LocalField.uniformizer F * residueLift (a : 𝓀[F])) =
      χ a * Φ (LocalField.uniformizer F)) :
    ∫ t in ordShell 1, ψ t⁻¹ * Φ t ∂μF = μF.real (FML.lattice F 2 : Set F) •
      (gaussSum χ⁻¹ (residueAddChar ψ hψ0) * Φ (LocalField.uniformizer F)) := by
  classical
  have h := setIntegral_ordShell_eq_finsum μF 1 (fun t => ψ t⁻¹ * Φ t) fun t ht y hy => by
    rw [addChar_inv_add_of_mem_ordShell_one ψ hψ0 ht hy, hΦ t ht y hy]
  rw [h, finsum_eq_sum_of_fintype]
  congr 1
  have hterm : ∀ a : 𝓀[F]ˣ,
      ψ (LocalField.uniformizer F ^ (1 : ℤ) * residueLift (a : 𝓀[F]))⁻¹ *
        Φ (LocalField.uniformizer F ^ (1 : ℤ) * residueLift (a : 𝓀[F])) =
      (χ⁻¹ ((a⁻¹ : 𝓀[F]ˣ) : 𝓀[F]) * residueAddChar ψ hψ0 ((a⁻¹ : 𝓀[F]ˣ) : 𝓀[F])) *
        Φ (LocalField.uniformizer F) := by
    intro a
    rw [zpow_one, hχ a, MulChar.inv_apply', Units.val_inv_eq_inv_val, inv_inv,
      ← residue_residueLift_inv a.ne_zero, residueAddChar_residue, mul_inv]
    change ψ ((LocalField.uniformizer F)⁻¹ * (residueLift (a : 𝓀[F]))⁻¹) * _ = _
    ring
  rw [Finset.sum_congr rfl fun a _ => hterm a, ← Finset.sum_mul, gaussSum,
    sum_eq_sum_units_of_map_zero (K := 𝓀[F]) (fun b => χ⁻¹ b * residueAddChar ψ hψ0 b)
      (by rw [MulChar.map_nonunit _ not_isUnit_zero, zero_mul])]
  congr 1
  exact Fintype.sum_equiv (Equiv.inv _) _ _ fun a => rfl

include hψ0 in
/-- **Shells of nonpositive order.** For `k ≤ 0`, if `Φ` is invariant on the shell of order `k`
under the lattice of order `k + 1` and transforms on the residue-class representatives by a
multiplicative character `χ` of the residue field, then
`∫_{ord t = k} ψ(t⁻¹) Φ(t) dt = vol(𝔭^{k+1}) · (∑ₐ χ(a)) · Φ(ϖ^k)`. -/
theorem setIntegral_ordShell_of_nonpos [Fintype 𝓀[F]] (μF : Measure F) [μF.IsAddHaarMeasure]
    {k : ℤ} (hk : k ≤ 0) (Φ : F → ℂ)
    (hΦ : ∀ t ∈ ordShell k, ∀ y ∈ FML.lattice F (k + 1), Φ (t + y) = Φ t)
    (χ : MulChar 𝓀[F] ℂ)
    (hχ : ∀ a : 𝓀[F]ˣ, Φ (LocalField.uniformizer F ^ k * residueLift (a : 𝓀[F])) =
      χ a * Φ (LocalField.uniformizer F ^ k)) :
    ∫ t in ordShell k, ψ t⁻¹ * Φ t ∂μF = μF.real (FML.lattice F (k + 1) : Set F) •
      ((∑ a, χ a) * Φ (LocalField.uniformizer F ^ k)) := by
  classical
  have hψS : ∀ t ∈ ordShell k, ψ t⁻¹ = 1 := fun t ht => by
    apply hψ0
    rw [FML.mem_lattice, ord_inv_of_eq ht]
    exact WithTop.coe_le_coe.mpr (by omega)
  have hS : ∀ t ∈ ordShell k, ∀ y ∈ FML.lattice F (k + 1), t + y ∈ ordShell k := by
    intro t ht y hy
    have hlt : FML.ord F t < FML.ord F y := by
      rw [show FML.ord F t = _ from ht]
      exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega : k < k + 1)) hy
    change FML.ord F (t + y) = _
    rw [(FML.ord F).map_add_eq_of_lt_left hlt]
    exact ht
  have h := setIntegral_ordShell_eq_finsum μF k (fun t => ψ t⁻¹ * Φ t) fun t ht y hy => by
    rw [hψS t ht, hψS _ (hS t ht y hy), hΦ t ht y hy]
  rw [h, finsum_eq_sum_of_fintype]
  congr 1
  rw [Finset.sum_congr rfl fun a _ => by
      rw [hψS _ (uniformizer_zpow_mul_residueLift_mem_ordShell k a.ne_zero), one_mul, hχ a],
    ← Finset.sum_mul, sum_eq_sum_units_of_map_zero (K := 𝓀[F]) (fun b => χ b)
      (MulChar.map_nonunit _ not_isUnit_zero)]

end GaussShell

end Langlands.KazhdanPatterson
