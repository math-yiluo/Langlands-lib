import Langlands.BaseChange.EllipticTorusWindowVolume
import Langlands.BaseChange.DeterminantWindow
import Langlands.BaseChange.Norm
import Langlands.TraceFormula.TwistedOrbital
import Langlands.Analysis.Local.QuotientMeasure
import Langlands.BaseChange.OrbitalIntegral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Determinant windows on (twisted) centralizers and windowed orbital integrals

Auxiliary results for cut-off coefficients: the order `ord_F N_{E/F}(det x)` that defines
`determinantWindow`, its behaviour under products, conjugation, twisted conjugation, base change
and scalars; the independence of `∫_T b(t x) dμ(t)` from `x` for a subgroup `T` containing a
scalar of order equal to the length of the window; the Weil formula for windowed
(twisted) orbital integrals; and the finiteness and positivity of the window volume of a
centralizer. See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory _root_.Topology
open Langlands.QuotientIntegration Langlands.TraceFormula

universe u v w

section Order

variable (F : Type u) [Field F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F]

/-- The order `ord_F N_{E/F}(det x)` of `x ∈ GL_n(E)`, which defines `determinantWindow`. -/
def determinantNormOrder {E : Type v} [Field E] [Algebra F E] {n : ℕ}
    (x : GeneralLinear n E) : ℤ :=
  (LocalFieldData.ofInstances F).ord (Algebra.norm F ((GeneralLinear.determinant x : Eˣ) : E))

variable {F}
variable {E : Type v} [Field E] [Algebra F E] {n : ℕ}

theorem determinantWindow_eq_ite (m : ℕ) (x : GeneralLinear n E) :
    determinantWindow F m x = if determinantNormOrder F x ∈ Set.Ico (0 : ℤ) m then 1 else 0 := by
  unfold determinantWindow determinantNormOrder
  by_cases h : (LocalFieldData.ofInstances F).ord
      (Algebra.norm F ((GeneralLinear.determinant x : Eˣ) : E)) ∈ Set.Ico (0 : ℤ) m
  · rw [Set.indicator_of_mem (by exact h)]
    simp only [h, ↓reduceIte]
  · rw [Set.indicator_of_notMem (by exact h)]
    simp only [h, ↓reduceIte]

omit [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F] in
theorem norm_determinant_ne_zero (x : GeneralLinear n E) :
    Algebra.norm F ((GeneralLinear.determinant x : Eˣ) : E) ≠ 0 :=
  (Units.map (Algebra.norm F : E →* F) (GeneralLinear.determinant x)).ne_zero

theorem determinantNormOrder_mul (x y : GeneralLinear n E) :
    determinantNormOrder F (x * y) = determinantNormOrder F x + determinantNormOrder F y := by
  simp only [determinantNormOrder, map_mul, Units.val_mul]
  exact (LocalFieldData.ofInstances F).ord_mul (norm_determinant_ne_zero x)
    (norm_determinant_ne_zero y)

theorem determinantNormOrder_one :
    determinantNormOrder F (1 : GeneralLinear n E) = 0 := by
  simp only [determinantNormOrder, map_one, Units.val_one]
  exact (LocalFieldData.ofInstances F).ord_one

theorem determinantNormOrder_inv (x : GeneralLinear n E) :
    determinantNormOrder F x⁻¹ = -determinantNormOrder F x := by
  have h := determinantNormOrder_mul (F := F) x⁻¹ x
  rw [inv_mul_cancel, determinantNormOrder_one] at h
  omega

theorem determinantNormOrder_conj (x y : GeneralLinear n E) :
    determinantNormOrder F (x⁻¹ * y * x) = determinantNormOrder F y := by
  rw [determinantNormOrder_mul, determinantNormOrder_mul, determinantNormOrder_inv]
  ring

theorem determinantNormOrder_entrywiseAut (σ : E ≃ₐ[F] E) (x : GeneralLinear n E) :
    determinantNormOrder F (entrywiseAut σ n x) = determinantNormOrder F x := by
  simp only [determinantNormOrder]
  congr 1
  have hdet : ((GeneralLinear.determinant (entrywiseAut σ n x) : Eˣ) : E) =
      σ ((GeneralLinear.determinant x : Eˣ) : E) := by
    change (Matrix.map (x : Matrix (Fin n) (Fin n) E) (σ : E →+* E)).det = _
    exact ((σ : E →+* E).map_det (x : Matrix (Fin n) (Fin n) E)).symm
  rw [hdet, Algebra.norm_eq_of_algEquiv]

theorem determinantNormOrder_twistedConj (σ : E ≃ₐ[F] E) (x y : GeneralLinear n E) :
    determinantNormOrder F (x⁻¹ * y * entrywiseAut σ n x) = determinantNormOrder F y := by
  rw [determinantNormOrder_mul, determinantNormOrder_mul, determinantNormOrder_inv,
    determinantNormOrder_entrywiseAut]
  ring

theorem determinantWindow_conj (m : ℕ) (x y : GeneralLinear n E) :
    determinantWindow F m (x⁻¹ * y * x) = determinantWindow F m y := by
  rw [determinantWindow_eq_ite, determinantWindow_eq_ite, determinantNormOrder_conj]

theorem determinantWindow_twistedConj (σ : E ≃ₐ[F] E) (m : ℕ) (x y : GeneralLinear n E) :
    determinantWindow F m (x⁻¹ * y * entrywiseAut σ n x) = determinantWindow F m y := by
  rw [determinantWindow_eq_ite, determinantWindow_eq_ite, determinantNormOrder_twistedConj]

/-- On `GL_n(F)`, viewed with `E = F`, the order is the order of the determinant. -/
theorem determinantNormOrder_self (t : GeneralLinear n F) :
    determinantNormOrder F t =
      (LocalFieldData.ofInstances F).ord ((GeneralLinear.determinant t : Fˣ) : F) := by
  simp only [determinantNormOrder, Algebra.norm_self, MonoidHom.id_apply]

/-- Base change multiplies the order by the degree. -/
theorem determinantNormOrder_baseChange (t : GeneralLinear n F) :
    determinantNormOrder F (baseChange F E n t) =
      (Module.finrank F E : ℤ) * determinantNormOrder F t := by
  rw [determinantNormOrder_self]
  simp only [determinantNormOrder]
  have hdet : ((GeneralLinear.determinant (baseChange F E n t) : Eˣ) : E) =
      algebraMap F E ((GeneralLinear.determinant t : Fˣ) : F) := by
    change (Matrix.map (t : Matrix (Fin n) (Fin n) F) (algebraMap F E)).det = _
    exact ((algebraMap F E).map_det (t : Matrix (Fin n) (Fin n) F)).symm
  rw [hdet, Algebra.norm_algebraMap]
  have h := (LocalFieldData.ofInstances F).ord_zpow ((GeneralLinear.determinant t : Fˣ) : F)
    (Module.finrank F E : ℤ)
  rw [zpow_natCast] at h
  exact h

/-- The order of a scalar matrix of `GL_n(F)`. -/
theorem determinantNormOrder_scalar (z : Fˣ) :
    determinantNormOrder F (GeneralLinear.scalar z : GeneralLinear n F) =
      (n : ℤ) * (LocalFieldData.ofInstances F).ord (z : F) := by
  rw [determinantNormOrder_self]
  have hdet : GeneralLinear.determinant (GeneralLinear.scalar z : GeneralLinear n F) = z ^ n := by
    change Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.scalar (Fin n) z) = _
    rw [Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin]
  rw [hdet, Units.val_pow_eq_pow_val]
  have h := (LocalFieldData.ofInstances F).ord_zpow (z : F) (n : ℤ)
  rw [zpow_natCast] at h
  exact h

end Order

section LocallyConstant

variable {F : Type u} [Field F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F]
variable {E : Type v} [Field E] [Algebra F E] [Module.Finite F E] [TopologicalSpace E]
  [IsTopologicalRing E] [IsModuleTopology F E] {n : ℕ}

/-- The order `ord_F N_{E/F}(det x)` is locally constant on `GL_n(E)`. -/
theorem isLocallyConstant_determinantNormOrder :
    IsLocallyConstant (determinantNormOrder F (E := E) (n := n)) := by
  set T := LocalFieldData.ofInstances F
  let g : GeneralLinear n E →* Fˣ :=
    (Units.map (Algebra.norm F : E →* F)).comp GeneralLinear.determinant
  have hg : Continuous g :=
    (continuous_algebraNorm_of_isModuleTopology (F := F) (E := E)).units_map
      (Algebra.norm F : E →* F) |>.comp Matrix.GeneralLinearGroup.continuous_det
  have hU : IsOpen (g ⁻¹' (T.normalizedAbsUnits.ker : Set Fˣ)) :=
    T.isOpen_ker_normalizedAbsUnits.preimage hg
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hmem : ∀ᶠ y in 𝓝 x, g (x⁻¹ * y) ∈ T.normalizedAbsUnits.ker := by
    have hc : Continuous fun y : GeneralLinear n E => x⁻¹ * y :=
      continuous_const.mul continuous_id
    have hx : x⁻¹ * x ∈ g ⁻¹' (T.normalizedAbsUnits.ker : Set Fˣ) := by
      simp only [inv_mul_cancel, Set.mem_preimage, map_one, SetLike.mem_coe, one_mem]
    exact hc.continuousAt.preimage_mem_nhds (hU.mem_nhds hx)
  filter_upwards [hmem] with y hy
  have h0 : determinantNormOrder F (x⁻¹ * y) = 0 :=
    (ord_eq_zero_iff_mem_ker_normalizedAbsUnits _).mpr hy
  have hy' : y = x * (x⁻¹ * y) := by group
  rw [hy', determinantNormOrder_mul, h0, add_zero]

end LocallyConstant

section Shift

variable {H : Type w} [Group H] [MeasurableSpace H] [MeasurableMul H]

/-- For a left-invariant measure on a group `H`, an additive order `o : H → ℤ` with measurable
level sets and an element `z` of order `m`, the measure of `{o ∈ [j, j + m)}` does not depend
on `j`. -/
theorem measure_order_window_eq (μ : Measure H) [μ.IsMulLeftInvariant] (o : H → ℤ)
    (ho : ∀ a b, o (a * b) = o a + o b) (hmeas : ∀ k : ℤ, MeasurableSet {h | o h = k})
    (z : H) (m : ℕ) (hz : o z = m) (j : ℤ) :
    μ {h | o h ∈ Set.Ico j (j + m)} = μ {h | o h ∈ Set.Ico (0 : ℤ) m} := by
  have hstep : ∀ j : ℤ, μ {h | o h ∈ Set.Ico (j + 1) (j + 1 + m)} =
      μ {h | o h ∈ Set.Ico j (j + m)} := by
    intro j
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      simp
    have hinv : ∀ a, o a⁻¹ = -o a := by
      intro a
      have h1 : o 1 = 0 := by have := ho 1 1; simp at this; omega
      have := ho a⁻¹ a
      rw [inv_mul_cancel, h1] at this
      omega
    -- the middle part, common to both windows
    set I : Set H := {h | o h ∈ Set.Ico (j + 1) (j + m)} with hI
    have hA : {h | o h ∈ Set.Ico (j + 1) (j + 1 + m)} = I ∪ {h | o h = j + m} := by
      ext h
      simp only [I, Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_union]
      omega
    have hB : {h | o h ∈ Set.Ico j (j + m)} = I ∪ {h | o h = j} := by
      ext h
      simp only [I, Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_union]
      omega
    have hdA : Disjoint I {h | o h = j + m} := by
      rw [Set.disjoint_left]
      intro h h1 h2
      simp only [I, Set.mem_ofPred_eq, Set.mem_Ico] at h1 h2
      omega
    have hdB : Disjoint I {h | o h = j} := by
      rw [Set.disjoint_left]
      intro h h1 h2
      simp only [I, Set.mem_ofPred_eq, Set.mem_Ico] at h1 h2
      omega
    have htrans : μ {h | o h = j + m} = μ {h | o h = j} := by
      have hpre : {h | o h = j + m} = (fun h => z⁻¹ * h) ⁻¹' {h | o h = j} := by
        ext h
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, ho, hinv, hz]
        omega
      rw [hpre, measure_preimage_mul]
    rw [hA, hB, measure_union hdA (hmeas _), measure_union hdB (hmeas _), htrans]
  induction j using Int.induction_on with
  | zero => simp
  | succ k ih => rw [hstep k, ih]
  | pred k ih =>
    have := hstep (-(k : ℤ) - 1)
    rw [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring] at this
    rw [← this, ih]

end Shift

section WindowIntegral

variable {F : Type u} [Field F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F]
variable {E : Type v} [Field E] [Algebra F E] [Module.Finite F E] [TopologicalSpace E]
  [IsTopologicalRing E] [IsModuleTopology F E] {n : ℕ}
variable [MeasurableSpace (GeneralLinear n E)] [BorelSpace (GeneralLinear n E)]

omit [MeasurableSpace (GeneralLinear n E)] [BorelSpace (GeneralLinear n E)] in
/-- Level sets of the order on a subgroup are measurable. -/
theorem measurableSet_determinantNormOrder_subgroup (T : Subgroup (GeneralLinear n E))
    [MeasurableSpace T] [BorelSpace T] (S : Set ℤ) :
    MeasurableSet {t : T | determinantNormOrder F (t : GeneralLinear n E) ∈ S} :=
  ((isLocallyConstant_determinantNormOrder (F := F) (E := E) (n := n)).comp_continuous
    continuous_subtype_val S).measurableSet

omit [Module.Finite F E] [TopologicalSpace E] [IsTopologicalRing E] [IsModuleTopology F E]
  [MeasurableSpace (GeneralLinear n E)] [BorelSpace (GeneralLinear n E)] in
/-- The window restricted to a subgroup is the indicator of a level set of the order. -/
theorem determinantWindow_mul_eq_indicator (T : Subgroup (GeneralLinear n E)) (m : ℕ)
    (x : GeneralLinear n E) :
    (fun t : T => determinantWindow F m ((t : GeneralLinear n E) * x)) =
      Set.indicator {t : T | determinantNormOrder F (t : GeneralLinear n E) ∈
        Set.Ico (-determinantNormOrder F x) (-determinantNormOrder F x + m)}
        (fun _ => (1 : ℂ)) := by
  funext t
  rw [determinantWindow_eq_ite, determinantNormOrder_mul]
  by_cases h : determinantNormOrder F (t : GeneralLinear n E) + determinantNormOrder F x ∈
      Set.Ico (0 : ℤ) m
  · have h' : t ∈ {t : T | determinantNormOrder F (t : GeneralLinear n E) ∈
        Set.Ico (-determinantNormOrder F x) (-determinantNormOrder F x + m)} := by
      simp only [Set.mem_ofPred_eq, Set.mem_Ico] at h ⊢
      omega
    rw [Set.indicator_of_mem h']
    simp only [h, ↓reduceIte]
  · have h' : t ∉ {t : T | determinantNormOrder F (t : GeneralLinear n E) ∈
        Set.Ico (-determinantNormOrder F x) (-determinantNormOrder F x + m)} := by
      simp only [Set.mem_ofPred_eq, Set.mem_Ico] at h ⊢
      omega
    rw [Set.indicator_of_notMem h']
    simp only [h, ↓reduceIte]

omit [MeasurableSpace (GeneralLinear n E)] [BorelSpace (GeneralLinear n E)] in
/-- For a subgroup `T` containing an element `z` of order `m` (for instance a scalar), the
window volume `∫_T b(t x) dμ(t)` does not depend on `x`. -/
theorem integral_determinantWindow_mul_right (T : Subgroup (GeneralLinear n E))
    [MeasurableSpace T] [BorelSpace T] (μ : Measure T) [μ.IsMulLeftInvariant] (m : ℕ)
    (z : T) (hz : determinantNormOrder F (z : GeneralLinear n E) = m) (x : GeneralLinear n E) :
    ∫ t : T, determinantWindow F m ((t : GeneralLinear n E) * x) ∂μ =
      ∫ t : T, determinantWindow F m (t : GeneralLinear n E) ∂μ := by
  have h1 := determinantWindow_mul_eq_indicator (F := F) T m x
  have h2 := determinantWindow_mul_eq_indicator (F := F) T m 1
  simp only [mul_one, determinantNormOrder_one, neg_zero, zero_add] at h2
  rw [h1, h2, integral_indicator_const _ (measurableSet_determinantNormOrder_subgroup T _),
    integral_indicator_const _ (measurableSet_determinantNormOrder_subgroup T _),
    measureReal_def, measureReal_def]
  have hw := measure_order_window_eq μ
    (fun t : T => determinantNormOrder F (t : GeneralLinear n E))
    (fun a b => determinantNormOrder_mul (a : GeneralLinear n E) b)
    (fun k => by simpa using measurableSet_determinantNormOrder_subgroup (F := F) T {k}) z m hz
    (-determinantNormOrder F x)
  rw [hw]

/-- A twisted centralizer for a continuous twist is closed. -/
theorem isClosed_twistedCentralizer {G : Type w} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] {Θ : Type*} [FunLike Θ G G] [MonoidHomClass Θ G G]
    (θ : Θ) (hθ : Continuous θ) (δ : G) :
    IsClosed (twistedCentralizer θ δ : Set G) :=
  isClosed_eq ((continuous_inv.mul continuous_const).mul hθ) continuous_const

omit [BorelSpace (GeneralLinear n E)] in
/-- **Weil formula for windowed orbital integrals.** If `T = twistedCentralizer θ δ` contains an
element of order `m`, `ν` is a quotient measure compatible with `μG / μT`, and
`x ↦ b(x) c(x⁻¹ δ θ(x))` has compact support, then its `μG`-integral is the window volume of
`T` times the twisted orbital integral of `c`. -/
theorem integral_determinantWindow_orbit_eq {Θ : Type*} [FunLike Θ (GeneralLinear n E)
      (GeneralLinear n E)] [MonoidHomClass Θ (GeneralLinear n E) (GeneralLinear n E)]
    (θ : Θ) (hθ : Continuous θ) (δ : GeneralLinear n E)
    [MeasurableSpace (twistedCentralizer θ δ)] [BorelSpace (twistedCentralizer θ δ)]
    [MeasurableMul (twistedCentralizer θ δ)]
    (μT : Measure (twistedCentralizer θ δ)) [μT.IsMulLeftInvariant] [μT.IsMulRightInvariant]
    [MeasurableSpace (LeftQuotient (twistedCentralizer θ δ))]
    [BorelSpace (LeftQuotient (twistedCentralizer θ δ))]
    (μG : Measure (GeneralLinear n E)) (ν : Measure (LeftQuotient (twistedCentralizer θ δ)))
    (hν : IsCompatible (twistedCentralizer θ δ) μG μT ν) (m : ℕ) (z : twistedCentralizer θ δ)
    (hz : determinantNormOrder F (z : GeneralLinear n E) = m) (c : GeneralLinear n E → ℂ)
    (hc : Continuous c)
    (hcs : HasCompactSupport fun x => determinantWindow F m x * c (x⁻¹ * δ * θ x)) :
    ∫ x, determinantWindow F m x * c (x⁻¹ * δ * θ x) ∂μG =
      (∫ t : twistedCentralizer θ δ, determinantWindow F m (t : GeneralLinear n E) ∂μT) *
        ∫ q, twistedOrbitFunction θ δ c q ∂ν := by
  have hcont : Continuous fun x => determinantWindow F m x * c (x⁻¹ * δ * θ x) :=
    (isLocallyConstant_determinantWindow (F := F) (E := E) (n := n) m).continuous.mul
      (hc.comp ((continuous_inv.mul continuous_const).mul hθ))
  rw [← hν.integral_formula _ hcont hcs]
  have havg : quotientAverage (twistedCentralizer θ δ) μT
      (fun x => determinantWindow F m x * c (x⁻¹ * δ * θ x)) =
      fun q => (∫ t : twistedCentralizer θ δ, determinantWindow F m (t : GeneralLinear n E) ∂μT) *
        twistedOrbitFunction θ δ c q := by
    funext q
    induction q using Quotient.inductionOn with
    | h x =>
      rw [quotientAverage_mk, twistedOrbitFunction_mk]
      have hfun : (fun h : twistedCentralizer θ δ =>
          determinantWindow F m ((h : GeneralLinear n E) * x) *
            c (((h : GeneralLinear n E) * x)⁻¹ * δ * θ ((h : GeneralLinear n E) * x))) =
          fun h : twistedCentralizer θ δ =>
            determinantWindow F m ((h : GeneralLinear n E) * x) * c (x⁻¹ * δ * θ x) := by
        funext h
        have hh : (h : GeneralLinear n E)⁻¹ * δ * θ (h : GeneralLinear n E) = δ := h.property
        congr 2
        calc ((h : GeneralLinear n E) * x)⁻¹ * δ * θ ((h : GeneralLinear n E) * x)
            = x⁻¹ * ((h : GeneralLinear n E)⁻¹ * δ * θ (h : GeneralLinear n E)) * θ x := by
              rw [map_mul]; group
          _ = x⁻¹ * δ * θ x := by rw [hh]
      rw [hfun, integral_mul_const, integral_determinantWindow_mul_right _ μT m z hz x, mul_comm]
  rw [havg, integral_const_mul]


omit [BorelSpace (GeneralLinear n E)] in
/-- **Windowed orbital integrals and cut-off functions.** Under the hypotheses of
`integral_determinantWindow_orbit_eq`, for a function `φ = β · c` whose cut-off `β` is constant
on the twisted conjugacy class of `δ`, the window volume of `T` times the twisted orbital
integral of `φ` is `β(δ)` times the `μG`-integral of `x ↦ b(x) c(x⁻¹ δ θ(x))`. -/
theorem mul_twistedOrbitalIntegral_eq {Θ : Type*} [FunLike Θ (GeneralLinear n E)
      (GeneralLinear n E)] [MonoidHomClass Θ (GeneralLinear n E) (GeneralLinear n E)]
    (θ : Θ) (hθ : Continuous θ) (δ : GeneralLinear n E)
    [MeasurableSpace (twistedCentralizer θ δ)] [BorelSpace (twistedCentralizer θ δ)]
    [MeasurableMul (twistedCentralizer θ δ)]
    (μT : Measure (twistedCentralizer θ δ)) [μT.IsMulLeftInvariant] [μT.IsMulRightInvariant]
    [MeasurableSpace (LeftQuotient (twistedCentralizer θ δ))]
    [BorelSpace (LeftQuotient (twistedCentralizer θ δ))]
    (μG : Measure (GeneralLinear n E)) (ν : Measure (LeftQuotient (twistedCentralizer θ δ)))
    (hν : IsCompatible (twistedCentralizer θ δ) μG μT ν) (m : ℕ) (z : twistedCentralizer θ δ)
    (hz : determinantNormOrder F (z : GeneralLinear n E) = m) (c : GeneralLinear n E → ℂ)
    (hc : Continuous c)
    (hcs : HasCompactSupport fun x => determinantWindow F m x * c (x⁻¹ * δ * θ x))
    (β : GeneralLinear n E → ℂ) (hβ : ∀ x, β (x⁻¹ * δ * θ x) = β δ)
    (φ : GeneralLinear n E → ℂ) (hφ : ∀ y, φ y = β y * c y) :
    (∫ t : twistedCentralizer θ δ, determinantWindow F m (t : GeneralLinear n E) ∂μT) *
        twistedOrbitalIntegral θ δ ν φ =
      β δ * ∫ x, determinantWindow F m x * c (x⁻¹ * δ * θ x) ∂μG := by
  rw [integral_determinantWindow_orbit_eq θ hθ δ μT μG ν hν m z hz c hc hcs]
  have horb : twistedOrbitFunction θ δ φ = fun q => β δ * twistedOrbitFunction θ δ c q := by
    funext q
    induction q using Quotient.inductionOn with
    | h x => rw [twistedOrbitFunction_mk, twistedOrbitFunction_mk, hφ, hβ]
  simp only [twistedOrbitalIntegral, horb, integral_const_mul]
  ring

omit [MeasurableSpace (GeneralLinear n E)] [BorelSpace (GeneralLinear n E)] in
/-- The window volume of a closed subgroup is nonzero when the window restricted to the
subgroup is dominated by the support of a compactly supported function. -/
theorem integral_determinantWindow_subgroup_ne_zero [IsTopologicalGroup (GeneralLinear n E)]
    [T2Space (GeneralLinear n E)] (T : Subgroup (GeneralLinear n E))
    (hT : IsClosed (T : Set (GeneralLinear n E))) [MeasurableSpace T] [BorelSpace T]
    (μ : Measure T) [μ.IsHaarMeasure] (m : ℕ) (hm : 0 < m) (g : GeneralLinear n E → ℂ)
    (hg : HasCompactSupport g)
    (hsupp : ∀ t : T, determinantWindow F m (t : GeneralLinear n E) ≠ 0 →
      g (t : GeneralLinear n E) ≠ 0) :
    ∫ t : T, determinantWindow F m (t : GeneralLinear n E) ∂μ ≠ 0 := by
  have h2 := determinantWindow_mul_eq_indicator (F := F) T m 1
  simp only [mul_one, determinantNormOrder_one, neg_zero, zero_add] at h2
  rw [h2, integral_indicator_const _ (measurableSet_determinantNormOrder_subgroup T _)]
  set S : Set T := {t : T | determinantNormOrder F (t : GeneralLinear n E) ∈ Set.Ico (0 : ℤ) m}
  have hSsub : S ⊆ Subtype.val ⁻¹' tsupport g := by
    intro t ht
    apply subset_tsupport
    apply hsupp t
    rw [determinantWindow_eq_ite]
    simp only [S, Set.mem_ofPred_eq] at ht
    simp [ht]
  have hcpt : IsCompact (Subtype.val ⁻¹' tsupport g : Set T) :=
    hT.isClosedEmbedding_subtypeVal.isCompact_preimage hg
  have hfin : μ S ≠ ⊤ := ne_top_of_le_ne_top hcpt.measure_lt_top.ne (measure_mono hSsub)
  have hopen : IsOpen S :=
    (isLocallyConstant_determinantNormOrder (F := F) (E := E) (n := n)).comp_continuous
      continuous_subtype_val _
  have hone : (1 : T) ∈ S := by
    simp only [S, Set.mem_ofPred_eq, OneMemClass.coe_one, determinantNormOrder_one, Set.mem_Ico,
      le_refl, true_and]
    exact_mod_cast hm
  have hpos : 0 < μ S := hopen.measure_pos μ ⟨1, hone⟩
  rw [Complex.real_smul, mul_one, ne_eq, Complex.ofReal_eq_zero, measureReal_def]
  exact (ENNReal.toReal_pos hpos.ne' hfin).ne'

end WindowIntegral

section Centralizers

variable {F : Type u} [Field F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F]
variable {E : Type v} [Field E] [Algebra F E] {n : ℕ}

omit [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F] in
/-- Base change of a scalar matrix is a scalar matrix. -/
theorem baseChange_scalar (z : Fˣ) :
    baseChange F E n (GeneralLinear.scalar z) =
      GeneralLinear.scalar (Units.map (algebraMap F E : F →* E) z) := by
  ext i j
  simp only [baseChange_apply_apply, GeneralLinear.scalar, Matrix.GeneralLinearGroup.coe_scalar,
    Matrix.scalar_apply, Matrix.diagonal_apply, Units.coe_map, MonoidHom.coe_ofClass]
  split_ifs <;> simp

omit [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F] in
/-- The base change of a scalar of `F` lies in every σ-centralizer. -/
theorem baseChange_scalar_mem_sigmaCentralizer (σ : E ≃ₐ[F] E) (δ : GeneralLinear n E)
    (z : Fˣ) : baseChange F E n (GeneralLinear.scalar z) ∈ sigmaCentralizer σ n δ := by
  rw [mem_sigmaCentralizer, entrywiseAut_baseChange, baseChange_scalar]
  have hc := Matrix.GeneralLinearGroup.scalar_commute (Units.map (algebraMap F E : F →* E) z) δ
  change (GeneralLinear.scalar _)⁻¹ * δ * GeneralLinear.scalar _ = δ
  change GeneralLinear.scalar _ * δ = δ * GeneralLinear.scalar _ at hc
  rw [mul_assoc, ← hc, inv_mul_cancel_left]

variable (F) in
/-- The uniformizer of `F` as a unit. -/
def uniformizerUnit : Fˣ :=
  Units.mk0 (LocalFieldData.ofInstances F).uniformizer (by
    intro h
    have h1 := (LocalFieldData.ofInstances F).ord_uniformizer
    rw [h, (LocalFieldData.ofInstances F).ord_zero] at h1
    exact zero_ne_one h1)

theorem ord_uniformizerUnit :
    (LocalFieldData.ofInstances F).ord ((uniformizerUnit F : Fˣ) : F) = 1 :=
  (LocalFieldData.ofInstances F).ord_uniformizer

/-- The order of the base change of the scalar uniformizer is `n [E : F]`. -/
theorem determinantNormOrder_baseChange_scalar_uniformizer :
    determinantNormOrder F (baseChange F E n (GeneralLinear.scalar (uniformizerUnit F))) =
      ((n * Module.finrank F E : ℕ) : ℤ) := by
  rw [determinantNormOrder_baseChange, determinantNormOrder_scalar, ord_uniformizerUnit]
  push_cast
  ring

/-- The order of the scalar uniformizer of `GL_n(F)` is `n`. -/
theorem determinantNormOrder_scalar_uniformizer :
    determinantNormOrder F (GeneralLinear.scalar (uniformizerUnit F) : GeneralLinear n F) =
      ((n * 1 : ℕ) : ℤ) := by
  rw [determinantNormOrder_scalar, ord_uniformizerUnit]
  push_cast
  ring

/-- The window of length `n l` on `GL_n(E)` restricted to `GL_n(F)` is the window of length `n`
on `GL_n(F)`, for `l = [E : F] > 0`. -/
theorem determinantWindow_baseChange (l : ℕ) (hl : Module.finrank F E = l) (hl0 : 0 < l)
    (t : GeneralLinear n F) :
    determinantWindow F (n * l) (baseChange F E n t) = determinantWindow F (n * 1) t := by
  rw [determinantWindow_eq_ite, determinantWindow_eq_ite, determinantNormOrder_baseChange, hl]
  have hiff : (l : ℤ) * determinantNormOrder F t ∈ Set.Ico (0 : ℤ) ((n * l : ℕ) : ℤ) ↔
      determinantNormOrder F t ∈ Set.Ico (0 : ℤ) ((n * 1 : ℕ) : ℤ) := by
    have hl' : (0 : ℤ) < l := by exact_mod_cast hl0
    simp only [Set.mem_Ico]
    push_cast
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · by_contra h
        push Not at h
        nlinarith
      · by_contra h
        push Not at h
        nlinarith
    · rintro ⟨h1, h2⟩
      exact ⟨by positivity, by nlinarith⟩
  by_cases hk : determinantNormOrder F t ∈ Set.Ico (0 : ℤ) ((n * 1 : ℕ) : ℤ)
  · simp only [hiff.mpr hk, hk, ↓reduceIte]
  · simp only [mt hiff.mp hk, hk, ↓reduceIte]

variable [TopologicalSpace E] [IsTopologicalRing E] [Module.Finite F E] [IsModuleTopology F E]

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [IsTopologicalRing E] [Module.Finite F E] in
/-- Base change `GL_n(F) → GL_n(E)` is continuous for the module topology of `E`. -/
theorem continuous_baseChange_of_isModuleTopology [IsTopologicalRing F] :
    Continuous (baseChange F E n) := by
  have : ContinuousSMul F E := IsModuleTopology.toContinuousSMul F E
  have hf : Continuous (algebraMap F E) := by
    have h : (algebraMap F E : F → E) = fun a => a • (1 : E) :=
      funext (Algebra.algebraMap_eq_smul_one)
    rw [h]
    exact continuous_id.smul continuous_const
  let f : Matrix (Fin n) (Fin n) F →+* Matrix (Fin n) (Fin n) E := (algebraMap F E).mapMatrix
  have hfm : Continuous f := continuous_matrix fun i j => hf.comp (continuous_apply_apply i j)
  exact hfm.units_map f.toMonoidHom

variable [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
  [MeasurableSpace (GeneralLinear n E)] [BorelSpace (GeneralLinear n E)]

/-- **Window volumes of associated centralizers agree.** If `μδ` on the σ-centralizer of `δ`
and `μγ` on the centralizer of `γ` are associated measures, the window of length `n l` has the
same volume for `μδ` as the window of length `n` for `μγ`. -/
theorem integral_determinantWindow_associated (σ : E ≃ₐ[F] E) (l : ℕ)
    (hl : Module.finrank F E = l) (hl0 : 0 < l) (δ : GeneralLinear n E) (γ : GeneralLinear n F)
    (μδ : Measure (sigmaCentralizer σ n δ)) (μγ : Measure (glCentralizer γ))
    (h : IsAssociatedMeasure σ l δ γ μδ μγ) :
    ∫ t : sigmaCentralizer σ n δ, determinantWindow F (n * l) (t : GeneralLinear n E) ∂μδ =
      ∫ t : glCentralizer γ, determinantWindow F (n * 1) (t : GeneralLinear n F) ∂μγ := by
  obtain ⟨x, -, hmap⟩ := h
  have hbE : Continuous (determinantWindow F (E := E) (n := n) (n * l)) :=
    (isLocallyConstant_determinantWindow (F := F) (E := E) (n := n) (n * l)).continuous
  have hconj : Continuous fun c : sigmaCentralizer σ n δ => x⁻¹ * (c : GeneralLinear n E) * x :=
    (continuous_const.mul continuous_subtype_val).mul continuous_const
  have hbc : Continuous fun t : glCentralizer γ => baseChange F E n (t : GeneralLinear n F) :=
    continuous_baseChange_of_isModuleTopology.comp continuous_subtype_val
  have h1 : ∫ t : sigmaCentralizer σ n δ, determinantWindow F (n * l) (t : GeneralLinear n E) ∂μδ =
      ∫ y, determinantWindow F (n * l) y
        ∂(Measure.map (fun c : sigmaCentralizer σ n δ => x⁻¹ * (c : GeneralLinear n E) * x) μδ) := by
    rw [integral_map hconj.measurable.aemeasurable hbE.aestronglyMeasurable]
    simp only [determinantWindow_conj]
  rw [h1, hmap, integral_map hbc.measurable.aemeasurable hbE.aestronglyMeasurable]
  simp only [determinantWindow_baseChange l hl hl0]

end Centralizers

end Langlands.BaseChange
