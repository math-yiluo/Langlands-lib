import Langlands.BaseChange.Unitary.PrincipalSeriesHeisenbergHaar
import Langlands.BaseChange.Unitary.PrincipalSeriesStepRetraction

/-!
# Simple steps along a multipliable root: the Heisenberg rank-one integral

Let `B` be Borel data with the Iwasawa decomposition and `s` a Weyl representative whose
intertwining radical `U_s` has Heisenberg coordinates `P : E × L ≃ₜ U_s`
(`HeisenbergShell.IsChart`), for nonarchimedean local fields `E`, `L` with `q_E = q_L²`, such
that `P(a, t) ∈ K` exactly when `a` and `t` are integral.

*Coroot.* Let `h : Lˣ → M` be a homomorphism with `h(x) P(a, t) h(x)⁻¹ = P(ι(x) a, x² t)`,
where `|ι(x)|_E = |x|_L²`, and `s⁻¹ h(x) s = h(x)⁻¹`. Then the Haar modulus of `h(x)` on `U_s` is
`|x|⁴` (`radicalModulus_heisenberg`) and `δ_B^{1/2}(h(x)) = |x|²` (`halfModulus_heisenberg`).
If `h` sends units into `K` and `s⁻¹ P(p) ∈ U h(y) K` with `ord y = m` for `p` of least level
`m ≥ 1`, then `φ_χ(s⁻¹ P(p)) = (q_L⁻² z)^m` with `z = χ(h(ϖ))`
(`iwasawaFunction_heisenberg_shell`).

*Integral.* The shell integral of the module `PrincipalSeriesHeisenbergShell` then gives
`∫_{U_s} φ_χ(s⁻¹ x) dx = (1 - q_L⁻² z)(1 + q_L⁻¹ z)/(1 - z²)` (`heisenberg_integral`). With a
retraction `ρ` of `U` onto `U_s` (module `PrincipalSeriesStepRetraction`) this gives
`HasSphericalIntegral s χ ((1 - q_L⁻² z)(1 + q_L⁻¹ z)/(1 - z²))`
(`hasSphericalIntegral_heisenberg`), and the same for `|χ|` with `‖z‖` in place of `z`
(`hasSphericalIntegral_heisenberg_abs`).

This is Casselman's rank-one factor for a root `α` such that `α/2` is a root (Casselman, *The
unramified principal series of p-adic groups I. The spherical function*, Compositio Math. 40
(1980), §3), for the quasi-split unitary group in three variables of an unramified quadratic
extension `E/L`.
-/

noncomputable section

open MeasureTheory
open scoped NNReal ENNReal

namespace Langlands.BaseChange.Unitary

open Langlands.Group.RelativeWeyl
open Langlands.ClosedSemidirect

universe u

namespace HeisenbergShell

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The valuation ring as a compact set with nonempty interior. -/
def integerCompacts : TopologicalSpace.PositiveCompacts F where
  carrier := ((ValuativeRel.valuation F).integer : Set F)
  isCompact' := IsNonarchimedeanLocalField.isCompact_closedBall F 1
  interior_nonempty' := by
    rw [(Valuation.isOpen_integer (v := ValuativeRel.valuation F)).interior_eq]
    exact ⟨0, (ValuativeRel.valuation F).integer.zero_mem⟩

/-- The additive Haar measure of `F` giving the valuation ring volume one. -/
def integerHaar [MeasurableSpace F] [BorelSpace F] : Measure F :=
  Measure.addHaarMeasure (integerCompacts F)

instance isAddHaarMeasure_integerHaar [MeasurableSpace F] [BorelSpace F] :
    (integerHaar F).IsAddHaarMeasure := by
  unfold integerHaar
  infer_instance

theorem integerHaar_integer [MeasurableSpace F] [BorelSpace F] :
    integerHaar F ((ValuativeRel.valuation F).integer : Set F) = 1 :=
  Measure.addHaarMeasure_self

end HeisenbergShell

namespace PrincipalSeries

attribute [local instance] subgroupMeasurableSpace
attribute [local instance] HarmonicAnalysis.GeneralLocalField.secondCountableTopology

namespace BorelData

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {B : BorelData G}

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

open HeisenbergShell in
/-- The normalized Haar measure of `U_s` in Heisenberg coordinates. -/
theorem radicalHaar_eq_map_heisenberg [MeasurableSpace E] [BorelSpace E] [MeasurableSpace L]
    [BorelSpace L] (s : B.WeylRepresentative) {P : E × L ≃ₜ B.intertwiningRadical s}
    {τ : E → E → L} (hP : IsChart P τ)
    (hPK : ∀ p : E × L, ((P p : B.intertwiningRadical s) : G) ∈ B.level.subgroup ↔
      p ∈ HeisenbergShell.level E L 0) :
    radicalHaar s = ((integerHaar E).prod (integerHaar L)).map P :=
  hP.levelHaarOn_eq_map B.level (B.isClosed_intertwiningRadical s) hPK _ _
    (integerHaar_integer E) (integerHaar_integer L)

open HeisenbergShell in
/-- **The Haar modulus of a coroot on a Heisenberg root group.** If
`h(x) P(a, t) h(x)⁻¹ = P(ι(x) a, x² t)` with `|ι(x)|_E = |x|_L²`, then conjugation by `h(x)`
scales the Haar measure of `U_s` by `|x|⁴`. -/
theorem radicalModulus_heisenberg (hMop : B.borel.M ≤ Subgroup.normalizer (B.opposite : Set G))
    (s : B.WeylRepresentative) {P : E × L ≃ₜ B.intertwiningRadical s} {τ : E → E → L}
    (hP : IsChart P τ)
    (hPK : ∀ p : E × L, ((P p : B.intertwiningRadical s) : G) ∈ B.level.subgroup ↔
      p ∈ HeisenbergShell.level E L 0)
    (ι : L → E)
    (hι : ∀ x : L, BaseChange.residueAbsoluteNNReal E (ι x) =
      BaseChange.residueAbsoluteNNReal L x ^ 2)
    (h : Lˣ →* B.borel.M)
    (hconj : ∀ (x : Lˣ) (a : E) (t : L),
      ((h x : B.borel.M) : G) * P (a, t) * ((h x : B.borel.M) : G)⁻¹ =
        P (ι x * a, (x : L) ^ 2 * t))
    (x : Lˣ) :
    (B.radicalModulus hMop s (h x) : ℝ≥0) = BaseChange.residueAbsoluteNNReal L (x : L) ^ 4 := by
  let _ : MeasurableSpace E := _root_.borel E
  have : BorelSpace E := ⟨rfl⟩
  let _ : MeasurableSpace L := _root_.borel L
  have : BorelSpace L := ⟨rfl⟩
  have hHs := B.isClosed_intertwiningRadical s
  have := locallyCompactSpace_of_isClosed hHs
  have hμ := radicalHaar_eq_map_heisenberg s hP hPK
  set g : Subgroup.normalizer ((B.intertwiningRadical s : Set G)) :=
    ⟨((h x : B.borel.M) : G), le_normalizer_intertwiningRadical hMop s (h x).2⟩ with hg
  have hrad : (B.radicalModulus hMop s (h x) : ℝ≥0) =
      (HaarModulus.normalizerCharacter (B.intertwiningRadical s) g : ℝ≥0) := rfl
  have key := HaarModulus.normalizerCharacter_smul_map (B.intertwiningRadical s) g
    (radicalHaar s)
  have hcomp : (HaarModulus.normalizerConj (B.intertwiningRadical s) g ∘ P) =
      P ∘ Prod.map (fun a => ι x * a) (fun t => (x : L) ^ 2 * t) := by
    funext p
    apply Subtype.ext
    change ((h x : B.borel.M) : G) * P p * ((h x : B.borel.M) : G)⁻¹ = _
    exact hconj x p.1 p.2
  have hι0 : ι x ≠ 0 := by
    intro h0
    have h1 := hι x
    rw [h0, map_zero] at h1
    exact pow_ne_zero 2 ((map_ne_zero _).mpr x.ne_zero) h1.symm
  have hx2 : (x : L) ^ 2 ≠ 0 := pow_ne_zero _ x.ne_zero
  set c₁ := BaseChange.residueAbsoluteNNReal E (ι x) with hc₁
  set c₂ := BaseChange.residueAbsoluteNNReal L ((x : L) ^ 2) with hc₂
  have hmD : Measurable (Prod.map (fun a : E => ι x * a) (fun t : L => (x : L) ^ 2 * t)) :=
    (measurable_const_mul _).prodMap (measurable_const_mul _)
  have hD : ((integerHaar E).prod (integerHaar L)).map
      (Prod.map (fun a : E => ι x * a) (fun t : L => (x : L) ^ 2 * t)) =
      (c₁⁻¹ * c₂⁻¹) • ((integerHaar E).prod (integerHaar L)) := by
    rw [← Measure.map_prod_map _ _ (measurable_const_mul _) (measurable_const_mul _),
      BaseChange.map_mul_residueAbsolute E _ _ hι0, BaseChange.map_mul_residueAbsolute L _ _ hx2,
      Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
  have hmap : (radicalHaar s).map (HaarModulus.normalizerConj (B.intertwiningRadical s) g) =
      (c₁⁻¹ * c₂⁻¹) • radicalHaar s := by
    rw [hμ, Measure.map_map
      (map_continuous (HaarModulus.normalizerConj (B.intertwiningRadical s) g)).measurable
      P.measurable, hcomp, ← Measure.map_map P.measurable hmD, hD, Measure.map_smul]
    exact P.measurable.aemeasurable
  rw [hmap, smul_smul] at key
  have key3 := congrArg
    (fun μ : Measure (B.intertwiningRadical s) =>
      μ {y : B.intertwiningRadical s | (y : G) ∈ B.level.subgroup}) key
  simp only [Measure.smul_apply, levelHaarOn_level, ENNReal.smul_def, smul_eq_mul,
    mul_one] at key3
  have hne : c₁ * c₂ ≠ 0 :=
    mul_ne_zero ((map_ne_zero _).mpr hι0) ((map_ne_zero _).mpr hx2)
  have hc : (HaarModulus.normalizerCharacter (B.intertwiningRadical s) g : ℝ≥0) *
      (c₁ * c₂)⁻¹ = 1 := by
    rw [mul_inv]
    exact_mod_cast key3
  rw [hrad, (mul_inv_eq_one₀ hne).mp hc, hc₁, hc₂, hι, map_pow]
  ring

open HeisenbergShell in
/-- **The half modulus of a coroot of a multipliable root.** If `s⁻¹ h(x) s = h(x)⁻¹` and
`δ_B^{1/2}(s⁻¹ m s) δ_{U_s}(m) = δ_B^{1/2}(m)`, then `δ_B^{1/2}(h(x)) = |x|²`. -/
theorem halfModulus_heisenberg (hMop : B.borel.M ≤ Subgroup.normalizer (B.opposite : Set G))
    (s : B.WeylRepresentative) {P : E × L ≃ₜ B.intertwiningRadical s} {τ : E → E → L}
    (hP : IsChart P τ)
    (hPK : ∀ p : E × L, ((P p : B.intertwiningRadical s) : G) ∈ B.level.subgroup ↔
      p ∈ HeisenbergShell.level E L 0)
    (ι : L → E)
    (hι : ∀ x : L, BaseChange.residueAbsoluteNNReal E (ι x) =
      BaseChange.residueAbsoluteNNReal L x ^ 2)
    (h : Lˣ →* B.borel.M)
    (hconj : ∀ (x : Lˣ) (a : E) (t : L),
      ((h x : B.borel.M) : G) * P (a, t) * ((h x : B.borel.M) : G)⁻¹ =
        P (ι x * a, (x : L) ^ 2 * t))
    (hsconj : ∀ x : Lˣ, B.leviConj s.element (h x) = (h x)⁻¹)
    (hδ : ∀ m : B.borel.M, (B.borel.halfModulus (B.leviConj s.element m) : ℂ) *
      (((B.radicalModulus hMop s m : ℝ≥0) : ℝ) : ℂ) = B.borel.halfModulus m)
    (x : Lˣ) :
    (B.borel.halfModulus (h x) : ℂ) =
      (((BaseChange.residueAbsoluteNNReal L (x : L) ^ 2 : ℝ≥0) : ℝ) : ℂ) := by
  have h1 := hδ (h x)
  rw [hsconj, map_inv, Units.val_inv_eq_inv_val,
    radicalModulus_heisenberg hMop s hP hPK ι hι h hconj x,
    show BaseChange.residueAbsoluteNNReal L (x : L) ^ 4 =
      (BaseChange.residueAbsoluteNNReal L (x : L) ^ 2) ^ 2 by ring] at h1
  rw [Triple.halfModulus_apply] at h1 ⊢
  set r := NNReal.sqrt (B.borel.modulus (h x) : ℝ≥0) with hr
  set t := BaseChange.residueAbsoluteNNReal L (x : L) ^ 2 with ht
  have hr0 : ((r : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, NNReal.coe_ne_zero, hr, Ne, NNReal.sqrt_eq_zero]
    exact Units.ne_zero _
  rw [inv_mul_eq_iff_eq_mul₀ hr0] at h1
  have h2 : ((t ^ 2 : ℝ≥0) : ℝ) = (r : ℝ) * r := by exact_mod_cast h1
  have h3 : t ^ 2 = r ^ 2 := by
    rw [sq r]; exact_mod_cast h2
  have h4 : r = t := ((pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp h3).symm
  rw [h4]

namespace IsIwasawa

variable (hB : B.IsIwasawa)
include hB

open HeisenbergShell in
/-- **The Heisenberg rank-one integral.** If `φ_χ(s⁻¹ P(p)) = (q_L⁻² z)^m` for every `p` of
least level `m ≥ 1`, `q_E = q_L²` and `‖z‖ < 1`, then
`∫_{U_s} φ_χ(s⁻¹ x) dx = (1 - q_L⁻² z)(1 + q_L⁻¹ z)/(1 - z²)`, with absolute convergence. -/
theorem heisenberg_integral (s : B.WeylRepresentative) (χ : B.UnramifiedCharacter)
    {P : E × L ≃ₜ B.intertwiningRadical s} {τ : E → E → L} (hP : IsChart P τ)
    (hPK : ∀ p : E × L, ((P p : B.intertwiningRadical s) : G) ∈ B.level.subgroup ↔
      p ∈ HeisenbergShell.level E L 0)
    (hq : LocalField.residueCardinality E = LocalField.residueCardinality L ^ 2)
    {z : ℂ} (hz : ‖z‖ < 1)
    (hval : ∀ (m : ℕ) (p : E × L), p ∈ HeisenbergShell.level E L (m + 1) →
      p ∉ HeisenbergShell.level E L m →
      hB.iwasawaFunction (sphericalCharacter χ) ((s.element : G)⁻¹ * P p) =
        (((LocalField.residueCardinality L : ℂ) ^ 2)⁻¹ * z) ^ (m + 1)) :
    Integrable (hB.sphericalIntegrand s χ 1) (radicalHaar s) ∧
      ∫ x, hB.sphericalIntegrand s χ 1 x ∂(radicalHaar s) =
        (1 - ((LocalField.residueCardinality L : ℂ) ^ 2)⁻¹ * z) *
          (1 + (LocalField.residueCardinality L : ℂ)⁻¹ * z) / (1 - z ^ 2) := by
  let _ : MeasurableSpace E := _root_.borel E
  have : BorelSpace E := ⟨rfl⟩
  let _ : MeasurableSpace L := _root_.borel L
  have : BorelSpace L := ⟨rfl⟩
  have hHs := B.isClosed_intertwiningRadical s
  have := locallyCompactSpace_of_isClosed hHs
  set Ψ : E × L → ℂ := fun p => hB.sphericalIntegrand s χ 1 (P p) with hΨdef
  have hΨ : ∀ (m : ℕ) (p : E × L), p ∈ HeisenbergShell.level E L m →
      (∀ k < m, p ∉ HeisenbergShell.level E L k) →
      Ψ p = (((LocalField.residueCardinality L : ℂ) ^ 2)⁻¹ * z) ^ m := by
    intro m p hp hmin
    simp only [hΨdef, sphericalIntegrand, mul_one]
    cases m with
    | zero =>
      have hk : (s.element : G)⁻¹ * P p ∈ B.level.subgroup :=
        B.level.subgroup.mul_mem (B.level.subgroup.inv_mem s.mem_level) ((hPK p).mpr hp)
      have h := hB.iwasawaFunction_mul_level (sphericalCharacter χ)
        (fun _ hm => sphericalCharacter_eq_one χ hm) 1 hk
      rw [one_mul] at h
      rw [h, hB.iwasawaFunction_one _ (fun _ hm => sphericalCharacter_eq_one χ hm), pow_zero]
    | succ m => exact hval m p hp (hmin m (Nat.lt_succ_self m))
  obtain ⟨hint, hval'⟩ := HeisenbergShell.integral_eq (integerHaar E) (integerHaar L)
    (integerHaar_integer E) (integerHaar_integer L) hq z hz Ψ hΨ
  refine ⟨(hP.integrable_levelHaarOn_iff B.level hHs hPK _ _ (integerHaar_integer E)
    (integerHaar_integer L) _).mpr hint, ?_⟩
  rw [hP.integral_levelHaarOn B.level hHs hPK _ _ (integerHaar_integer E)
    (integerHaar_integer L)]
  exact hval'

open HeisenbergShell in
/-- **The spherical function on the shells of a Heisenberg root group.** If `h` sends units
into `K` and `s⁻¹ P(p) ∈ U h(y) K` with `ord y = m + 1` for `p` of least level `m + 1`, then
`φ_χ(s⁻¹ P(p)) = (q_L⁻² z)^(m+1)` with `z = χ(h(ϖ))`. -/
theorem iwasawaFunction_heisenberg_shell
    (hMop : B.borel.M ≤ Subgroup.normalizer (B.opposite : Set G))
    (s : B.WeylRepresentative) (χ : B.UnramifiedCharacter)
    (hδ : ∀ m : B.borel.M, (B.borel.halfModulus (B.leviConj s.element m) : ℂ) *
      (((B.radicalModulus hMop s m : ℝ≥0) : ℝ) : ℂ) = B.borel.halfModulus m)
    {P : E × L ≃ₜ B.intertwiningRadical s} {τ : E → E → L} (hP : IsChart P τ)
    (hPK : ∀ p : E × L, ((P p : B.intertwiningRadical s) : G) ∈ B.level.subgroup ↔
      p ∈ HeisenbergShell.level E L 0)
    (ι : L → E)
    (hι : ∀ x : L, BaseChange.residueAbsoluteNNReal E (ι x) =
      BaseChange.residueAbsoluteNNReal L x ^ 2)
    (h : Lˣ →* B.borel.M)
    (hconj : ∀ (x : Lˣ) (a : E) (t : L),
      ((h x : B.borel.M) : G) * P (a, t) * ((h x : B.borel.M) : G)⁻¹ =
        P (ι x * a, (x : L) ^ 2 * t))
    (hsconj : ∀ x : Lˣ, B.leviConj s.element (h x) = (h x)⁻¹)
    (hunit : ∀ v : Lˣ, FML.ord L (v : L) = 0 → ((h v : B.borel.M) : G) ∈ B.level.subgroup)
    (hiw : ∀ (m : ℕ) (p : E × L), p ∈ HeisenbergShell.level E L (m + 1) →
      p ∉ HeisenbergShell.level E L m →
      ∃ y : Lˣ, FML.ord L (y : L) = (((m + 1 : ℕ) : ℤ) : WithTop ℤ) ∧
        ∃ u ∈ B.borel.U, ∃ k ∈ B.level.subgroup,
          (s.element : G)⁻¹ * P p = u * ((h y : B.borel.M) : G) * k)
    (m : ℕ) (p : E × L) (hp : p ∈ HeisenbergShell.level E L (m + 1))
    (hp' : p ∉ HeisenbergShell.level E L m) :
    hB.iwasawaFunction (sphericalCharacter χ) ((s.element : G)⁻¹ * P p) =
      (((LocalField.residueCardinality L : ℂ) ^ 2)⁻¹ *
        (χ.toMonoidHom (h (Units.mk0 (LocalField.uniformizer L)
          (LocalField.uniformizer_ne_zero L))) : ℂ)) ^ (m + 1) := by
  obtain ⟨y, hy, u, hu, k', hk', heq⟩ := hiw m p hp hp'
  set ϖ : Lˣ := Units.mk0 (LocalField.uniformizer L) (LocalField.uniformizer_ne_zero L)
    with hϖ
  have hw : FML.ord L ((ϖ ^ (m + 1) * y⁻¹ : Lˣ) : L) = 0 := by
    have h1 := FML.ord_mul L ((ϖ ^ (m + 1) * y⁻¹ : Lˣ) : L) (y : L)
    rw [← Units.val_mul, inv_mul_cancel_right, Units.val_pow_eq_pow_val, (FML.ord L).map_pow,
      hϖ, Units.val_mk0, LocalField.ord_uniformizer, hy] at h1
    obtain ⟨e, he⟩ := WithTop.ne_top_iff_exists.mp
      ((FML.ord_ne_top_iff L).mpr (ϖ ^ (m + 1) * y⁻¹).ne_zero)
    rw [← he] at h1 ⊢
    rw [nsmul_one, ← WithTop.coe_natCast, ← WithTop.coe_add, WithTop.coe_inj] at h1
    rw [← WithTop.coe_zero, WithTop.coe_inj]
    push_cast at h1
    omega
  have hyw : y = ϖ ^ (m + 1) * (ϖ ^ (m + 1) * y⁻¹)⁻¹ := by
    rw [mul_inv, inv_inv, mul_inv_cancel_left]
  have hval := hB.iwasawaFunction_eq (sphericalCharacter χ)
    (fun _ hm => sphericalCharacter_eq_one χ hm)
    (B.borel.combine ⟨u, hu⟩ (h y)) hk'
  rw [B.borel.combine_val, B.borel.projection_combine] at hval
  rw [heq, hval, hyw, map_mul, map_pow, map_inv, map_mul, map_pow, map_inv,
    sphericalCharacter_eq_one χ (hunit _ hw), inv_one, mul_one, Units.val_pow_eq_pow_val]
  have hϖv : (sphericalCharacter χ (h ϖ) : ℂ) =
      ((LocalField.residueCardinality L : ℂ) ^ 2)⁻¹ * (χ.toMonoidHom (h ϖ) : ℂ) := by
    change ((B.borel.halfModulus (h ϖ) * χ.toMonoidHom (h ϖ) : ℂˣ) : ℂ) = _
    rw [Units.val_mul, halfModulus_heisenberg hMop s hP hPK ι hι h hconj hsconj hδ ϖ]
    congr 1
    rw [NNReal.coe_pow]
    change (((LocalField.residueNormalizedAbsoluteValue L (LocalField.uniformizer L) : ℝ) ^ 2 :
      ℝ) : ℂ) = _
    rw [LocalField.residueNormalizedAbsoluteValue_uniformizer, zpow_neg_one]
    push_cast
    rw [inv_pow]
  rw [hϖv]

open HeisenbergShell in
/-- The shell values of `φ_{|χ|}`: if `φ_χ(s⁻¹ P(p)) = (q_L⁻² z)^(m+1)` on the points of least
level `m + 1`, then `φ_{|χ|}(s⁻¹ P(p)) = (q_L⁻² ‖z‖)^(m+1)` there. -/
theorem heisenberg_shell_abs (s : B.WeylRepresentative) (χ : B.UnramifiedCharacter)
    (P : E × L ≃ₜ B.intertwiningRadical s) {z : ℂ}
    (hval : ∀ (m : ℕ) (p : E × L), p ∈ HeisenbergShell.level E L (m + 1) →
      p ∉ HeisenbergShell.level E L m →
      hB.iwasawaFunction (sphericalCharacter χ) ((s.element : G)⁻¹ * P p) =
        (((LocalField.residueCardinality L : ℂ) ^ 2)⁻¹ * z) ^ (m + 1)) :
    ∀ (m : ℕ) (p : E × L), p ∈ HeisenbergShell.level E L (m + 1) →
      p ∉ HeisenbergShell.level E L m →
      hB.iwasawaFunction (sphericalCharacter χ.abs) ((s.element : G)⁻¹ * P p) =
        (((LocalField.residueCardinality L : ℂ) ^ 2)⁻¹ * ((‖z‖ : ℝ) : ℂ)) ^ (m + 1) := by
  intro m p hp hp'
  rw [sphericalCharacter_abs, iwasawaFunction_absHom, hval m p hp hp', norm_pow, norm_mul,
    norm_inv, norm_pow, Complex.norm_natCast]
  push_cast
  rfl

open HeisenbergShell in
/-- **Casselman's rank-one factor for a multipliable root.** Under the chart, coroot and
retraction hypotheses, the spherical intertwining integral along `s` has constant
`(1 - q_L⁻² z)(1 + q_L⁻¹ z)/(1 - z²)` with `z = χ(h(ϖ))`, `‖z‖ < 1`. -/
theorem hasSphericalIntegral_heisenberg
    (hMop : B.borel.M ≤ Subgroup.normalizer (B.opposite : Set G))
    (s : B.WeylRepresentative) (χ : B.UnramifiedCharacter)
    (hδ : ∀ m : B.borel.M, (B.borel.halfModulus (B.leviConj s.element m) : ℂ) *
      (((B.radicalModulus hMop s m : ℝ≥0) : ℝ) : ℂ) = B.borel.halfModulus m)
    (ρ : G → G)
    (hρU : ∀ u ∈ B.borel.U, ρ u ∈ B.intertwiningRadical s)
    (hρid : ∀ x ∈ B.intertwiningRadical s, ρ x = x)
    (hρmul : ∀ u ∈ B.borel.U, ∀ v ∈ B.borel.U, ρ (u * v) = ρ u * ρ v)
    (hρker : ∀ u ∈ B.borel.U, ρ u = 1 ↔ (s.element : G)⁻¹ * u * s.element ∈ B.borel.U)
    {P : E × L ≃ₜ B.intertwiningRadical s} {τ : E → E → L} (hP : IsChart P τ)
    (hPK : ∀ p : E × L, ((P p : B.intertwiningRadical s) : G) ∈ B.level.subgroup ↔
      p ∈ HeisenbergShell.level E L 0)
    (hq : LocalField.residueCardinality E = LocalField.residueCardinality L ^ 2)
    (ι : L → E)
    (hι : ∀ x : L, BaseChange.residueAbsoluteNNReal E (ι x) =
      BaseChange.residueAbsoluteNNReal L x ^ 2)
    (h : Lˣ →* B.borel.M)
    (hconj : ∀ (x : Lˣ) (a : E) (t : L),
      ((h x : B.borel.M) : G) * P (a, t) * ((h x : B.borel.M) : G)⁻¹ =
        P (ι x * a, (x : L) ^ 2 * t))
    (hsconj : ∀ x : Lˣ, B.leviConj s.element (h x) = (h x)⁻¹)
    (hunit : ∀ v : Lˣ, FML.ord L (v : L) = 0 → ((h v : B.borel.M) : G) ∈ B.level.subgroup)
    (hiw : ∀ (m : ℕ) (p : E × L), p ∈ HeisenbergShell.level E L (m + 1) →
      p ∉ HeisenbergShell.level E L m →
      ∃ y : Lˣ, FML.ord L (y : L) = (((m + 1 : ℕ) : ℤ) : WithTop ℤ) ∧
        ∃ u ∈ B.borel.U, ∃ k ∈ B.level.subgroup,
          (s.element : G)⁻¹ * P p = u * ((h y : B.borel.M) : G) * k)
    (hz : ‖(χ.toMonoidHom (h (Units.mk0 (LocalField.uniformizer L)
      (LocalField.uniformizer_ne_zero L))) : ℂ)‖ < 1) :
    hB.HasSphericalIntegral s χ
      ((1 - ((LocalField.residueCardinality L : ℂ) ^ 2)⁻¹ *
          (χ.toMonoidHom (h (Units.mk0 (LocalField.uniformizer L)
            (LocalField.uniformizer_ne_zero L))) : ℂ)) *
        (1 + (LocalField.residueCardinality L : ℂ)⁻¹ *
          (χ.toMonoidHom (h (Units.mk0 (LocalField.uniformizer L)
            (LocalField.uniformizer_ne_zero L))) : ℂ)) /
        (1 - (χ.toMonoidHom (h (Units.mk0 (LocalField.uniformizer L)
            (LocalField.uniformizer_ne_zero L))) : ℂ) ^ 2)) := by
  obtain ⟨h1, hv⟩ := hB.heisenberg_integral s χ hP hPK hq hz
    (hB.iwasawaFunction_heisenberg_shell hMop s χ hδ hP hPK ι hι h hconj hsconj hunit hiw)
  rw [← hv]
  exact hB.hasSphericalIntegral_of_covariant hMop s χ hδ (B.stepComplement s)
    (exists_stepComplement_mul_of_retraction s ρ hρU hρid hρmul hρker)
    (conj_mem_of_stepComplement_of_retraction s ρ hρmul hρker)
    (hP.isUnimodularModulus (B.isClosed_intertwiningRadical s)) h1

open HeisenbergShell in
/-- The `|χ|` companion of `hasSphericalIntegral_heisenberg`, with `‖z‖` in place of `z`. -/
theorem hasSphericalIntegral_heisenberg_abs
    (hMop : B.borel.M ≤ Subgroup.normalizer (B.opposite : Set G))
    (s : B.WeylRepresentative) (χ : B.UnramifiedCharacter)
    (hδ : ∀ m : B.borel.M, (B.borel.halfModulus (B.leviConj s.element m) : ℂ) *
      (((B.radicalModulus hMop s m : ℝ≥0) : ℝ) : ℂ) = B.borel.halfModulus m)
    (ρ : G → G)
    (hρU : ∀ u ∈ B.borel.U, ρ u ∈ B.intertwiningRadical s)
    (hρid : ∀ x ∈ B.intertwiningRadical s, ρ x = x)
    (hρmul : ∀ u ∈ B.borel.U, ∀ v ∈ B.borel.U, ρ (u * v) = ρ u * ρ v)
    (hρker : ∀ u ∈ B.borel.U, ρ u = 1 ↔ (s.element : G)⁻¹ * u * s.element ∈ B.borel.U)
    {P : E × L ≃ₜ B.intertwiningRadical s} {τ : E → E → L} (hP : IsChart P τ)
    (hPK : ∀ p : E × L, ((P p : B.intertwiningRadical s) : G) ∈ B.level.subgroup ↔
      p ∈ HeisenbergShell.level E L 0)
    (hq : LocalField.residueCardinality E = LocalField.residueCardinality L ^ 2)
    (ι : L → E)
    (hι : ∀ x : L, BaseChange.residueAbsoluteNNReal E (ι x) =
      BaseChange.residueAbsoluteNNReal L x ^ 2)
    (h : Lˣ →* B.borel.M)
    (hconj : ∀ (x : Lˣ) (a : E) (t : L),
      ((h x : B.borel.M) : G) * P (a, t) * ((h x : B.borel.M) : G)⁻¹ =
        P (ι x * a, (x : L) ^ 2 * t))
    (hsconj : ∀ x : Lˣ, B.leviConj s.element (h x) = (h x)⁻¹)
    (hunit : ∀ v : Lˣ, FML.ord L (v : L) = 0 → ((h v : B.borel.M) : G) ∈ B.level.subgroup)
    (hiw : ∀ (m : ℕ) (p : E × L), p ∈ HeisenbergShell.level E L (m + 1) →
      p ∉ HeisenbergShell.level E L m →
      ∃ y : Lˣ, FML.ord L (y : L) = (((m + 1 : ℕ) : ℤ) : WithTop ℤ) ∧
        ∃ u ∈ B.borel.U, ∃ k ∈ B.level.subgroup,
          (s.element : G)⁻¹ * P p = u * ((h y : B.borel.M) : G) * k)
    (hz : ‖(χ.toMonoidHom (h (Units.mk0 (LocalField.uniformizer L)
      (LocalField.uniformizer_ne_zero L))) : ℂ)‖ < 1) :
    hB.HasSphericalIntegral s χ.abs
      ((1 - ((LocalField.residueCardinality L : ℂ) ^ 2)⁻¹ *
          ((‖(χ.toMonoidHom (h (Units.mk0 (LocalField.uniformizer L)
            (LocalField.uniformizer_ne_zero L))) : ℂ)‖ : ℝ) : ℂ)) *
        (1 + (LocalField.residueCardinality L : ℂ)⁻¹ *
          ((‖(χ.toMonoidHom (h (Units.mk0 (LocalField.uniformizer L)
            (LocalField.uniformizer_ne_zero L))) : ℂ)‖ : ℝ) : ℂ)) /
        (1 - ((‖(χ.toMonoidHom (h (Units.mk0 (LocalField.uniformizer L)
            (LocalField.uniformizer_ne_zero L))) : ℂ)‖ : ℝ) : ℂ) ^ 2)) := by
  obtain ⟨h1, hv⟩ := hB.heisenberg_integral s χ.abs hP hPK hq
    (by rwa [Complex.norm_real, Real.norm_eq_abs, abs_norm])
    (hB.heisenberg_shell_abs s χ P
      (hB.iwasawaFunction_heisenberg_shell hMop s χ hδ hP hPK ι hι h hconj hsconj hunit hiw))
  rw [← hv]
  exact hB.hasSphericalIntegral_of_covariant hMop s χ.abs hδ (B.stepComplement s)
    (exists_stepComplement_mul_of_retraction s ρ hρU hρid hρmul hρker)
    (conj_mem_of_stepComplement_of_retraction s ρ hρmul hρker)
    (hP.isUnimodularModulus (B.isClosed_intertwiningRadical s)) h1

end IsIwasawa

end BorelData

end PrincipalSeries

end Langlands.BaseChange.Unitary
