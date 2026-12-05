import Langlands.Shimura.Satake.ChartIwasawa
import Langlands.Shimura.Satake.IwasawaSatake
import Langlands.Global.AdelicFunctoriality.LocalDegree

/-! # The Iwasawa valuation of an unramified chart

For an unramified chart `c` of positive rank at a place `p` unramified in `K`, this file
defines the valuation `ν : G(ℚ_p) → Λ` with values in the lattice
`Λ = localCocharacters E K p n` of rational cocharacters of the chart torus: `ν(b k)` is the
cocharacter `λ` with `torusProjection b ∈ λ(p) (T ∩ K_p)`, for `b` in the Borel subgroup and
`k` in the level. It is an `IwasawaValuation` for the level and the Borel subgroup
(`chartValuation`), and `ν(λ(p)) = λ` (`chartValuation_cocharPoint`).
-/

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix
open scoped NumberField TensorProduct Valued WithZero

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

namespace Langlands.Shimura.KottwitzUnramified.Satake

open Langlands.Global.AdelicFunctoriality

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {p : HeightOneSpectrum (𝓞 ℚ)} {n : ℕ}

local notation "Λc" => localCocharacters E K p n

variable (c : UnramifiedChart σ p n)

section Torus

/-- The chart torus is commutative. -/
theorem torus_mul_comm (t t' : c.torus) : t * t' = t' * t := by
  apply Subtype.ext
  apply points_ext c.charts
  · simp only [Subgroup.coe_mul, map_mul, Units.val_mul]
    funext w
    simp only [Pi.mul_apply]
    have h1 := (c.mem_torus_iff t.1).mp t.2 w
    have h2 := (c.mem_torus_iff t'.1).mp t'.2 w
    rw [← h1.diagonal_diag, ← h2.diagonal_diag, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 1
    funext k
    exact mul_comm _ _
  · exact mul_comm t.1.1.2 t'.1.1.2

variable (hp : IsUnramifiedAt p K) (hn : 0 < n)

include hp hn in
/-- The point `λ(p)` lies in the level only for `λ = 0`. -/
theorem cocharPoint_mem_level_eq_zero (m : Λc)
    (h : (c.cocharPoint m : LocalPoints σ p) ∈ c.level) : m = 0 := by
  obtain ⟨hint, hinv⟩ := (c.mem_level _).mp h
  rw [c.pointUnit_cocharPoint] at hint hinv
  have hz : ∀ w k, m.1.1 w k = 0 := by
    intro w k
    have h1 := hint w k k
    have h2 := hinv w k k
    rw [cocharMatrixUnit_val, Matrix.diagonal_apply_eq, mem_adicCompletionIntegers,
      valued_primeUnit_zpow w (hp w), WithZero.exp_le_one_iff] at h1
    change (Matrix.diagonal fun k => ((primeUnit p w ^ (-m.1.1 w k) :
      (w.1.adicCompletion K)ˣ) : w.1.adicCompletion K)) k k ∈
        w.1.adicCompletionIntegers K at h2
    rw [Matrix.diagonal_apply_eq, mem_adicCompletionIntegers,
      valued_primeUnit_zpow w (hp w), WithZero.exp_le_one_iff] at h2
    omega
  obtain ⟨w⟩ : Nonempty (FinitePlacesAbove K p) := inferInstance
  have hc := (mem_localCocharacters _).mp m.2 w ⟨0, hn⟩
  apply Subtype.ext
  rw [ZeroMemClass.coe_zero]
  refine Prod.ext (funext fun w' => funext fun k => hz w' k) ?_
  change m.1.2 = 0
  rw [← hc, hz, hz, add_zero]

include hp hn in
/-- Uniqueness in `T(ℚ_p) = λ(p) · (T ∩ K_p)`. -/
theorem cochar_eq_of_mul_eq {m m' : Λc} {u u' : c.torus}
    (hu : (u : LocalPoints σ p) ∈ c.level) (hu' : (u' : LocalPoints σ p) ∈ c.level)
    (h : c.cocharHom (Multiplicative.ofAdd m) * u = c.cocharHom (Multiplicative.ofAdd m') * u') :
    m = m' := by
  set a := c.cocharHom (Multiplicative.ofAdd m)
  set a' := c.cocharHom (Multiplicative.ofAdd m')
  have ha : a = a' * u' * u⁻¹ := by
    rw [← h]
    group
  have he : c.cocharPoint (m - m') = u' * u⁻¹ := by
    change c.cocharHom (Multiplicative.ofAdd (m - m')) = u' * u⁻¹
    rw [ofAdd_sub, map_div, div_eq_mul_inv]
    calc a * a'⁻¹ = a'⁻¹ * a := torus_mul_comm c _ _
      _ = u' * u⁻¹ := by
        rw [ha]
        group
  have hmem : (c.cocharPoint (m - m') : LocalPoints σ p) ∈ c.level := by
    rw [he]
    exact mul_mem hu' (inv_mem hu)
  exact sub_eq_zero.mp (cocharPoint_mem_level_eq_zero c hp hn _ hmem)

/-- A chosen cocharacter `λ` with `t ∈ λ(p) (T ∩ K_p)`. -/
def torusValAux (t : c.torus) : Λc :=
  (c.exists_cocharHom_mul_level hp t).choose

theorem torusValAux_spec (t : c.torus) :
    ∃ u : c.torus, (u : LocalPoints σ p) ∈ c.level ∧
      t = c.cocharHom (Multiplicative.ofAdd (torusValAux c hp t)) * u :=
  (c.exists_cocharHom_mul_level hp t).choose_spec

include hn in
theorem torusValAux_eq {t u : c.torus} {m : Λc} (hu : (u : LocalPoints σ p) ∈ c.level)
    (h : t = c.cocharHom (Multiplicative.ofAdd m) * u) : torusValAux c hp t = m := by
  obtain ⟨u', hu', h'⟩ := torusValAux_spec c hp t
  exact cochar_eq_of_mul_eq c hp hn hu' hu (h'.symm.trans h)

include hn in
theorem torusValAux_mul (t t' : c.torus) :
    torusValAux c hp (t * t') = torusValAux c hp t + torusValAux c hp t' := by
  obtain ⟨u, hu, ht⟩ := torusValAux_spec c hp t
  obtain ⟨u', hu', ht'⟩ := torusValAux_spec c hp t'
  apply torusValAux_eq c hp hn (u := u * u') (mul_mem hu hu')
  have e1 : t * t' = (c.cocharHom (Multiplicative.ofAdd (torusValAux c hp t)) * u) *
      (c.cocharHom (Multiplicative.ofAdd (torusValAux c hp t')) * u') := by
    rw [← ht, ← ht']
  rw [e1, ofAdd_add, map_mul]
  calc _ = c.cocharHom (Multiplicative.ofAdd (torusValAux c hp t)) *
        (u * c.cocharHom (Multiplicative.ofAdd (torusValAux c hp t'))) * u' := by group
    _ = c.cocharHom (Multiplicative.ofAdd (torusValAux c hp t)) *
        (c.cocharHom (Multiplicative.ofAdd (torusValAux c hp t')) * u) * u' := by
          rw [torus_mul_comm c u]
    _ = _ := by group

include hn in
theorem torusValAux_one : torusValAux c hp 1 = 0 :=
  torusValAux_eq c hp hn (u := 1) (m := 0) (one_mem _) (by rw [ofAdd_zero, map_one, mul_one])

/-- The valuation of the torus: `t ↦ λ` for `t ∈ λ(p) (T ∩ K_p)`. -/
def torusVal : c.torus →* Multiplicative Λc where
  toFun t := Multiplicative.ofAdd (torusValAux c hp t)
  map_one' := by rw [torusValAux_one c hp hn]; rfl
  map_mul' t t' := by rw [torusValAux_mul c hp hn]; rfl

theorem torusVal_cocharHom (m : Λc) :
    torusVal c hp hn (c.cocharHom (Multiplicative.ofAdd m)) = Multiplicative.ofAdd m := by
  change Multiplicative.ofAdd (torusValAux c hp _) = _
  rw [torusValAux_eq c hp hn (u := 1) (m := m) (one_mem _) (mul_one _).symm]

theorem torusVal_of_mem_level {u : c.torus} (hu : (u : LocalPoints σ p) ∈ c.level) :
    torusVal c hp hn u = 1 := by
  change Multiplicative.ofAdd (torusValAux c hp u) = 1
  rw [torusValAux_eq c hp hn (u := u) (m := 0) hu (by rw [ofAdd_zero, map_one, one_mul])]
  rfl

end Torus

section Borel

/-- The torus part of a point of the Borel subgroup in the level is in the level. -/
theorem torusProjection_mem_level (b : c.borel) (hb : (b : LocalPoints σ p) ∈ c.level) :
    ((c.torusProjection b : c.torus) : LocalPoints σ p) ∈ c.level := by
  obtain ⟨hint, hinv⟩ := (c.mem_level _).mp hb
  rw [UnramifiedChart.mem_level]
  constructor
  · change (pointUnit c.charts (c.torusPart b).1 : MatrixProduct K p n) ∈ _
    rw [c.pointUnit_torusPart]
    intro w k l
    rw [diagPart_apply]
    split_ifs with hkl
    · subst hkl
      exact hint w k k
    · exact zero_mem _
  · have e : ((pointUnit c.charts ((c.torusProjection b : c.torus) : LocalPoints σ p))⁻¹ :
        (MatrixProduct K p n)ˣ) =
          pointUnit c.charts ((c.torusProjection b⁻¹ : c.torus) : LocalPoints σ p) := by
      rw [← map_inv, map_inv c.torusProjection]
      rfl
    rw [e]
    change (pointUnit c.charts (c.torusPart b⁻¹).1 : MatrixProduct K p n) ∈ _
    rw [c.pointUnit_torusPart]
    intro w k l
    rw [diagPart_apply]
    split_ifs with hkl
    · subst hkl
      rw [Subgroup.coe_inv, map_inv]
      exact hinv w k k
    · exact zero_mem _

variable (hp : IsUnramifiedAt p K) (hn : 0 < n)

/-- The valuation of the Borel subgroup, through its torus part. -/
def borelVal : c.borel →* Multiplicative Λc :=
  (torusVal c hp hn).comp c.torusProjection

theorem borelVal_of_mem_level (b : c.borel) (hb : (b : LocalPoints σ p) ∈ c.level) :
    borelVal c hp hn b = 1 :=
  torusVal_of_mem_level c hp hn (torusProjection_mem_level c b hb)

theorem borelVal_indep {g k₁ k₂ : LocalPoints σ p} (hk₁ : k₁ ∈ c.level) (hk₂ : k₂ ∈ c.level)
    (h₁ : g * k₁ ∈ c.borel) (h₂ : g * k₂ ∈ c.borel) :
    borelVal c hp hn ⟨g * k₁, h₁⟩ = borelVal c hp hn ⟨g * k₂, h₂⟩ := by
  have hB : k₁⁻¹ * k₂ ∈ c.borel := by
    have e0 : k₁⁻¹ * k₂ = (g * k₁)⁻¹ * (g * k₂) := by group
    rw [e0]
    exact mul_mem (inv_mem h₁) h₂
  have hK : k₁⁻¹ * k₂ ∈ c.level := mul_mem (inv_mem hk₁) hk₂
  have e : (⟨g * k₂, h₂⟩ : c.borel) = ⟨g * k₁, h₁⟩ * ⟨k₁⁻¹ * k₂, hB⟩ :=
    Subtype.ext (by simp only [Subgroup.coe_mul]; group)
  rw [e, map_mul, borelVal_of_mem_level c hp hn ⟨k₁⁻¹ * k₂, hB⟩ hK, mul_one]

/-- The Iwasawa valuation of a point: the valuation of `g k ∈ B` for some `k` in the level. -/
def chartVal (g : LocalPoints σ p) : Λc :=
  Multiplicative.toAdd (borelVal c hp hn ⟨g * (exists_mul_mem_borel c g).choose,
    (exists_mul_mem_borel c g).choose_spec.2⟩)

theorem chartVal_eq {g k : LocalPoints σ p} (hk : k ∈ c.level) (h : g * k ∈ c.borel) :
    chartVal c hp hn g = Multiplicative.toAdd (borelVal c hp hn ⟨g * k, h⟩) := by
  unfold chartVal
  rw [borelVal_indep c hp hn (exists_mul_mem_borel c g).choose_spec.1 hk]

theorem chartVal_of_mem_borel {b : LocalPoints σ p} (hb : b ∈ c.borel) :
    chartVal c hp hn b = Multiplicative.toAdd (borelVal c hp hn ⟨b, hb⟩) := by
  have hb' : b * 1 ∈ c.borel := by rw [mul_one]; exact hb
  rw [chartVal_eq c hp hn (one_mem _) hb']
  congr 2
  exact Subtype.ext (mul_one b)

/-- **The Iwasawa valuation of the chart**, for the level and the Borel subgroup. -/
def chartValuation : SatakeAlgebra.IwasawaValuation c.level c.borel Λc where
  toFun := chartVal c hp hn
  map_mul_mem g k hk := by
    have hk₀ : (exists_mul_mem_borel c (g * k)).choose ∈ c.level :=
      (exists_mul_mem_borel c (g * k)).choose_spec.1
    have h₀ : g * k * (exists_mul_mem_borel c (g * k)).choose ∈ c.borel :=
      (exists_mul_mem_borel c (g * k)).choose_spec.2
    have h₀' : g * (k * (exists_mul_mem_borel c (g * k)).choose) ∈ c.borel := by
      rw [← mul_assoc]
      exact h₀
    rw [chartVal_eq c hp hn hk₀ h₀, chartVal_eq c hp hn (mul_mem hk hk₀) h₀']
    have e : (⟨g * k * (exists_mul_mem_borel c (g * k)).choose, h₀⟩ : c.borel) =
        ⟨g * (k * (exists_mul_mem_borel c (g * k)).choose), h₀'⟩ :=
      Subtype.ext (mul_assoc _ _ _)
    rw [e]
  map_mem_mul b g hb := by
    have hk₁ : (exists_mul_mem_borel c g).choose ∈ c.level :=
      (exists_mul_mem_borel c g).choose_spec.1
    have h₁ : g * (exists_mul_mem_borel c g).choose ∈ c.borel :=
      (exists_mul_mem_borel c g).choose_spec.2
    have h₂ : b * g * (exists_mul_mem_borel c g).choose ∈ c.borel := by
      rw [mul_assoc]
      exact mul_mem hb h₁
    rw [chartVal_eq c hp hn hk₁ h₂, chartVal_eq c hp hn hk₁ h₁, chartVal_of_mem_borel c hp hn hb,
      ← toAdd_mul, ← map_mul]
    congr 2
    exact Subtype.ext (by simp only [Subgroup.coe_mul]; group)
  exists_mul_eq g :=
    ⟨g * (exists_mul_mem_borel c g).choose, (exists_mul_mem_borel c g).choose_spec.2,
      ((exists_mul_mem_borel c g).choose)⁻¹, inv_mem (exists_mul_mem_borel c g).choose_spec.1,
      mul_inv_cancel_right _ _⟩

theorem chartValuation_apply (g : LocalPoints σ p) :
    chartValuation c hp hn g = chartVal c hp hn g := rfl

/-- The valuation of the point `λ(p)` is `λ`. -/
theorem chartValuation_cocharPoint (m : Λc) :
    chartValuation c hp hn (c.cocharPoint m : LocalPoints σ p) = m := by
  have hb : (c.cocharPoint m : LocalPoints σ p) ∈ c.borel := c.torus_le_borel (c.cocharPoint m).2
  rw [chartValuation_apply, chartVal_of_mem_borel c hp hn hb]
  have e : c.torusProjection ⟨(c.cocharPoint m : LocalPoints σ p), hb⟩ =
      c.cocharHom (Multiplicative.ofAdd m) :=
    Subtype.ext (c.torusProjection_of_mem_torus _ (c.cocharPoint m).2)
  change Multiplicative.toAdd (torusVal c hp hn (c.torusProjection _)) = m
  rw [e, torusVal_cocharHom]
  rfl

end Borel

end Langlands.Shimura.KottwitzUnramified.Satake
