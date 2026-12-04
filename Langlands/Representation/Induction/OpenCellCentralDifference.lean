import Langlands.Representation.Induction.Definitions
import Langlands.Representation.LevelZero.Indicator
import Langlands.Representation.Jacquet.ExactProof
import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Langlands.Representation.Smooth.Transfer.PullbackProof
import Mathlib.LinearAlgebra.Trace

/-! # An open-cell functional detecting non-semisimple torus actions on Jacquet modules

Let `P` be a subgroup of a topological group `G` and `ψ` a representation of `P`. In the smooth
induced representation, the functions vanishing on `P` form a subrepresentation of `P`. Along an
open cell `x ↦ w · u(x)`, parametrized by a homomorphism `u` from the additive group of a field `F`
onto a subgroup `U ≤ P`, integration against a Haar measure is a `U`-invariant functional on these
functions. Let `z ∈ P` act on `W` by a scalar `c` and conjugate `u(F)` by a dilation `lam ≠ 0`.
For `a c = b` the difference `a · (z·f) − b · f` vanishes on `P`. If moreover `b ≠ 0` and the
trace of `ψ` along the cell, integrated over the difference of a compact set and its rescaling,
is nonzero, then for some test function `f` this difference is not in the kernel of the
`U`-coinvariants. -/

noncomputable section

open MeasureTheory

namespace Langlands.Induction.OpenCell

universe uG uW uF

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {W : Type uW} [AddCommGroup W] [Module ℂ W]
variable (P : Subgroup G) (ψ : Representation ℂ P W)

theorem eval_smoothInduced_apply (g : G) (f : SmoothFunctions P ψ) (x : G) :
    eval P ψ (smoothInduced P ψ g f) x = eval P ψ f (x * g) := rfl

/-- The smooth induced functions vanishing on `P`, as a subrepresentation of `P`. -/
def vanishing : Subrepresentation ((smoothInduced P ψ).comp P.subtype) where
  toSubmodule :=
    { carrier := {f | ∀ p : P, eval P ψ f p = 0}
      add_mem' := fun {f g} hf hg p => by
        rw [Langlands.LevelZero.eval_add, hf p, hg p, add_zero]
      zero_mem' := fun p => Langlands.LevelZero.eval_zero P ψ p
      smul_mem' := fun c f hf p => by
        rw [Langlands.LevelZero.eval_smul, hf p, smul_zero] }
  apply_mem_toSubmodule p f hf q := by
    change eval P ψ f ((q : G) * (p : G)) = 0
    exact hf (q * p)

theorem mem_vanishing_iff (f : SmoothFunctions P ψ) :
    f ∈ (vanishing P ψ).toSubmodule ↔ ∀ p : P, eval P ψ f p = 0 := Iff.rfl

omit [IsTopologicalGroup G] in
/-- A smooth induced function is invariant under right translation by its stabilizer. -/
theorem eval_mul_of_mem_stabilizer (f : SmoothFunctions P ψ) (K : OpenSubgroup G)
    (hK : (f : EquivariantFunctions P ψ) ∈
      fixedVectors (equivariantAction P ψ) (K : Subgroup G))
    (x : G) {k : G} (hk : k ∈ K) : eval P ψ f (x * k) = eval P ψ f x := by
  have h := congrArg (fun φ : EquivariantFunctions P ψ => (φ : G → W) x) (hK ⟨k, hk⟩)
  exact h

omit [IsTopologicalGroup G] in
/-- A right-invariant function vanishing on `P` vanishes on `P K`. -/
theorem eval_eq_zero_of_mem_mul (f : SmoothFunctions P ψ) (hf : ∀ p : P, eval P ψ f p = 0)
    (K : OpenSubgroup G)
    (hK : (f : EquivariantFunctions P ψ) ∈
      fixedVectors (equivariantAction P ψ) (K : Subgroup G))
    (p : P) {k : G} (hk : k ∈ K) : eval P ψ f ((p : G) * k) = 0 := by
  rw [eval_mul_of_mem_stabilizer P ψ f K hK _ hk, hf p]

section Functional

variable {F : Type uF} [AddCommGroup F] [TopologicalSpace F] [T2Space F] [MeasurableSpace F]
  [OpensMeasurableSpace F]
variable (μ : Measure F) [IsFiniteMeasureOnCompacts μ]
variable (w : G) (u : Multiplicative F →* G)

/-- The values of an induced function along the cell `x ↦ w u(x)`, read through `ℓ`. -/
def cellValue (ℓ : W →ₗ[ℂ] ℂ) (f : SmoothFunctions P ψ) (x : F) : ℂ :=
  ℓ (eval P ψ f (w * u (Multiplicative.ofAdd x)))

omit [IsTopologicalGroup G] [TopologicalSpace F] [T2Space F] [MeasurableSpace F]
  [OpensMeasurableSpace F] in
theorem cellValue_add (ℓ : W →ₗ[ℂ] ℂ) (f g : SmoothFunctions P ψ) (x : F) :
    cellValue P ψ w u ℓ (f + g) x = cellValue P ψ w u ℓ f x + cellValue P ψ w u ℓ g x := by
  simp only [cellValue, Langlands.LevelZero.eval_add, map_add]

omit [IsTopologicalGroup G] [TopologicalSpace F] [T2Space F] [MeasurableSpace F]
  [OpensMeasurableSpace F] in
theorem cellValue_smul (ℓ : W →ₗ[ℂ] ℂ) (c : ℂ) (f : SmoothFunctions P ψ) (x : F) :
    cellValue P ψ w u ℓ (c • f) x = c * cellValue P ψ w u ℓ f x := by
  simp only [cellValue, Langlands.LevelZero.eval_smul, map_smul, smul_eq_mul]

omit [T2Space F] [MeasurableSpace F] [OpensMeasurableSpace F] in
theorem continuous_cellValue (hu : Continuous fun x : F => u (Multiplicative.ofAdd x))
    (ℓ : W →ₗ[ℂ] ℂ) (f : SmoothFunctions P ψ) : Continuous (cellValue P ψ w u ℓ f) := by
  obtain ⟨K, hK⟩ := f.property
  have hloc : IsLocallyConstant (eval P ψ f) := by
    refine (IsLocallyConstant.iff_exists_open _).mpr fun x => ?_
    refine ⟨(fun y => x⁻¹ * y) ⁻¹' (K : Set G),
      (K.isOpen.preimage (continuous_const.mul continuous_id)), by simp, ?_⟩
    intro y hy
    have hk : x⁻¹ * y ∈ K := hy
    have h := eval_mul_of_mem_stabilizer P ψ f K hK x hk
    rw [mul_inv_cancel_left] at h
    exact h
  have h2 : IsLocallyConstant (fun x : F => eval P ψ f (w * u (Multiplicative.ofAdd x))) :=
    hloc.comp_continuous (continuous_const.mul hu)
  exact (h2.comp ℓ).continuous

omit [IsTopologicalGroup G] [MeasurableSpace F] [OpensMeasurableSpace F] in
/-- On functions vanishing on `P`, the cell values have compact support if for each open
subgroup `K` of `G` there is a compact subset of `F` outside which `w u(x)` lies in `P K`. -/
theorem hasCompactSupport_cellValue
    (hcell : ∀ K : OpenSubgroup G, ∃ C : Set F, IsCompact C ∧
      ∀ x ∉ C, ∃ p : P, ∃ k ∈ K, w * u (Multiplicative.ofAdd x) = (p : G) * k)
    (ℓ : W →ₗ[ℂ] ℂ) (f : SmoothFunctions P ψ) (hf : ∀ p : P, eval P ψ f p = 0) :
    HasCompactSupport (cellValue P ψ w u ℓ f) := by
  obtain ⟨K, hK⟩ := f.property
  obtain ⟨C, hC, hCK⟩ := hcell K
  refine HasCompactSupport.intro hC fun x hx => ?_
  obtain ⟨p, k, hk, hpk⟩ := hCK x hx
  simp only [cellValue, hpk, eval_eq_zero_of_mem_mul P ψ f hf K hK p hk, map_zero]

/-- Integration of the cell values. -/
def cellIntegral (ℓ : W →ₗ[ℂ] ℂ) (f : SmoothFunctions P ψ) : ℂ :=
  ∫ x, cellValue P ψ w u ℓ f x ∂μ

end Functional


section Detection

variable {F : Type uF} [AddCommGroup F] [TopologicalSpace F] [T2Space F] [MeasurableSpace F]
  [OpensMeasurableSpace F] [MeasurableAdd F]
variable (μ : Measure F) [IsFiniteMeasureOnCompacts μ] [μ.IsAddRightInvariant]
variable (w : G) (u : Multiplicative F →* G)
variable (hu : Continuous fun x : F => u (Multiplicative.ofAdd x))
variable (hcell : ∀ K : OpenSubgroup G, ∃ C : Set F, IsCompact C ∧
      ∀ x ∉ C, ∃ p : P, ∃ k ∈ K, w * u (Multiplicative.ofAdd x) = (p : G) * k)

omit [MeasurableAdd F] [μ.IsAddRightInvariant] in
include hu hcell in
theorem integrable_cellValue (ℓ : W →ₗ[ℂ] ℂ) (f : SmoothFunctions P ψ)
    (hf : ∀ p : P, eval P ψ f p = 0) : Integrable (cellValue P ψ w u ℓ f) μ :=
  (continuous_cellValue P ψ w u hu ℓ f).integrable_of_hasCompactSupport
    (hasCompactSupport_cellValue P ψ w u hcell ℓ f hf)

/-- The cell integral as a linear functional on the functions vanishing on `P`. -/
def vanishingFunctional (ℓ : W →ₗ[ℂ] ℂ) : (vanishing P ψ).toSubmodule →ₗ[ℂ] ℂ where
  toFun f := cellIntegral P ψ μ w u ℓ f.1
  map_add' f g := by
    simp only [cellIntegral, Submodule.coe_add]
    rw [← integral_add (integrable_cellValue P ψ μ w u hu hcell ℓ f.1 f.2)
      (integrable_cellValue P ψ μ w u hu hcell ℓ g.1 g.2)]
    congr 1
    funext x
    exact cellValue_add P ψ w u ℓ f.1 g.1 x
  map_smul' c f := by
    simp only [cellIntegral, SetLike.val_smul, RingHom.id_apply, smul_eq_mul]
    rw [← integral_const_mul]
    congr 1
    funext x
    exact cellValue_smul P ψ w u ℓ c f.1 x

variable (huP : u.range ≤ P)

/-- The representation of `u.range` on the functions vanishing on `P`. -/
abbrev vanishingRestriction :
    Representation ℂ u.range (vanishing P ψ).toSubmodule :=
  (vanishing P ψ).toRepresentation.comp (Subgroup.inclusion huP)

/-- The inclusion of the vanishing functions, as an intertwiner for `u.range`. -/
def vanishingInclusion :
    (vanishingRestriction P ψ u huP).IntertwiningMap
      ((smoothInduced P ψ).comp u.range.subtype) where
  toLinearMap := (vanishing P ψ).toSubmodule.subtype
  isIntertwining' y := by
    ext f
    rfl

include hu hcell in
theorem vanishingFunctional_invariant (ℓ : W →ₗ[ℂ] ℂ) (y : u.range) :
    vanishingFunctional P ψ μ w u hu hcell ℓ ∘ₗ vanishingRestriction P ψ u huP y =
      vanishingFunctional P ψ μ w u hu hcell ℓ := by
  obtain ⟨_, t, rfl⟩ := y
  ext f
  change ∫ x, cellValue P ψ w u ℓ (smoothInduced P ψ (u t) f.1) x ∂μ =
    ∫ x, cellValue P ψ w u ℓ f.1 x ∂μ
  have h (x : F) : cellValue P ψ w u ℓ (smoothInduced P ψ (u t) f.1) x =
      cellValue P ψ w u ℓ f.1 (x + Multiplicative.toAdd t) := by
    simp only [cellValue, eval_smoothInduced_apply, mul_assoc, ← map_mul]
    rfl
  simp only [h]
  exact integral_add_right_eq_self (fun x => cellValue P ψ w u ℓ f.1 x) _

include hu hcell huP in
/-- **Detection.** A function vanishing on `P` whose cell integral is nonzero is not in the
kernel of the `u.range`-coinvariants of the induced representation. -/
theorem not_mem_ker_of_cellIntegral_ne_zero
    (hG : ∀ s : Finset u.range, ∃ K : OpenSubgroup u.range,
      IsCompact (K : Set u.range) ∧ ∀ g ∈ s, g ∈ K)
    (ℓ : W →ₗ[ℂ] ℂ) (g : SmoothFunctions P ψ) (hg : ∀ p : P, eval P ψ g p = 0)
    (hne : cellIntegral P ψ μ w u ℓ g ≠ 0) :
    g ∉ Representation.Coinvariants.ker ((smoothInduced P ψ).comp u.range.subtype) := by
  intro hker
  have hσ : IsSmooth ((smoothInduced P ψ).comp u.range.subtype) :=
    isSmooth_comp u.range.subtype continuous_subtype_val (smoothInduced_smooth P ψ)
  have hinj := coinvariants_map_injective_of_smooth hG (vanishingInclusion P ψ u huP)
    Subtype.val_injective hσ
  have hmk : Representation.Coinvariants.mk (vanishingRestriction P ψ u huP) ⟨g, hg⟩ = 0 := by
    apply hinj
    rw [map_zero, Representation.Coinvariants.map_mk]
    exact (Representation.Coinvariants.mk_eq_zero _).mpr hker
  have h := congrArg (Representation.Coinvariants.lift (vanishingRestriction P ψ u huP)
    (vanishingFunctional P ψ μ w u hu hcell ℓ)
    (vanishingFunctional_invariant P ψ μ w u hu hcell huP ℓ)) hmk
  rw [Representation.Coinvariants.lift_mk, map_zero] at h
  exact hne h

end Detection

section Computation

variable {F : Type uF} [Field F] [TopologicalSpace F] [T2Space F] [ContinuousMul F]
  [MeasurableSpace F] [OpensMeasurableSpace F] [MeasurableAdd F]
variable (μ : Measure F) [IsFiniteMeasureOnCompacts μ] [μ.IsAddRightInvariant]
variable (w : G) (u : Multiplicative F →* G)
variable (hu : Continuous fun x : F => u (Multiplicative.ofAdd x))
variable (hcell : ∀ K : OpenSubgroup G, ∃ C : Set F, IsCompact C ∧
      ∀ x ∉ C, ∃ p : P, ∃ k ∈ K, w * u (Multiplicative.ofAdd x) = (p : G) * k)
variable (huP : u.range ≤ P)

/-- The central difference vanishes on `P` when `z ∈ P` acts on `ψ` by the scalar `c` and
`a c = b`. -/
theorem centralDifference_vanishing (z : P) (c : ℂ) (hz : ψ z = c • LinearMap.id)
    (a b : ℂ) (hab : a * c = b) (f : SmoothFunctions P ψ) (p : P) :
    eval P ψ (a • smoothInduced P ψ z f - b • f) p = 0 := by
  have h1 : eval P ψ f ((p : G) * z) = c • eval P ψ f p := by
    have e1 : eval P ψ f ((p : G) * z) = ψ (p * z) (eval P ψ f 1) := by
      have := Langlands.LevelZero.eval_cov P ψ f (p * z) 1
      simpa only [Subgroup.coe_mul, mul_one] using this
    have e2 : eval P ψ f p = ψ p (eval P ψ f 1) := by
      have := Langlands.LevelZero.eval_cov P ψ f p 1
      simpa only [mul_one] using this
    rw [e1, e2, map_mul, Module.End.mul_apply, hz, LinearMap.smul_apply, LinearMap.id_apply,
      map_smul]
  change a • eval P ψ (smoothInduced P ψ z f) p - b • eval P ψ f p = 0
  rw [eval_smoothInduced_apply, h1, smul_smul, hab, sub_self]

omit [TopologicalSpace F] [T2Space F] [ContinuousMul F] [MeasurableSpace F]
  [OpensMeasurableSpace F] [MeasurableAdd F] in
/-- Along the cell, translation by `z` rescales the cell coordinate. -/
theorem eval_cell_smoothInduced (z : P) (lam : F)
    (hzu : ∀ x : F, u (Multiplicative.ofAdd x) * z = z * u (Multiplicative.ofAdd (x * lam⁻¹)))
    (z' : P) (c' : ℂ) (hz' : ψ z' = c' • LinearMap.id) (hwz : w * z = z' * w)
    (f : SmoothFunctions P ψ) (x : F) :
    eval P ψ (smoothInduced P ψ z f) (w * u (Multiplicative.ofAdd x)) =
      c' • eval P ψ f (w * u (Multiplicative.ofAdd (x * lam⁻¹))) := by
  rw [eval_smoothInduced_apply, mul_assoc, hzu, ← mul_assoc, hwz, mul_assoc,
    Langlands.LevelZero.eval_cov, hz', LinearMap.smul_apply, LinearMap.id_apply]

omit [μ.IsAddRightInvariant] [MeasurableAdd F] in
include hu in
/-- The cell integral of a central difference, as an integral over the difference of a compact
set and its rescaling. -/
theorem cellIntegral_centralDifference (ℓ : W →ₗ[ℂ] ℂ) (z : P) (lam : F) (hlam : lam ≠ 0)
    (hzu : ∀ x : F, u (Multiplicative.ofAdd x) * z = z * u (Multiplicative.ofAdd (x * lam⁻¹)))
    (z' : P) (c' : ℂ) (hz' : ψ z' = c' • LinearMap.id) (hwz : w * z = z' * w)
    (m : ℂ) (hscale : ∀ φ : F → ℂ, ∫ x, φ (x * lam⁻¹) ∂μ = m * ∫ x, φ x ∂μ)
    (a b : ℂ) (hmass : a * c' * m = b) (f : SmoothFunctions P ψ)
    (B : Set F) (hB : IsCompact B) (hBm : MeasurableSet B)
    (hB' : IsCompact {y | y * lam ∈ B}) (hB'm : MeasurableSet {y | y * lam ∈ B})
    (hsupp : ∀ x ∉ B, cellValue P ψ w u ℓ (a • smoothInduced P ψ z f - b • f) x = 0) :
    cellIntegral P ψ μ w u ℓ (a • smoothInduced P ψ z f - b • f) =
      b * ∫ y, ({y | y * lam ∈ B}.indicator 1 y - B.indicator 1 y) *
        cellValue P ψ w u ℓ f y ∂μ := by
  set Φ := cellValue P ψ w u ℓ f with hΦ
  have hΦc : Continuous Φ := continuous_cellValue P ψ w u hu ℓ f
  have hval (x : F) : cellValue P ψ w u ℓ (a • smoothInduced P ψ z f - b • f) x =
      a * c' * Φ (x * lam⁻¹) - b * Φ x := by
    simp only [hΦ, cellValue, sub_eq_add_neg, Langlands.LevelZero.eval_add, ← neg_smul, Langlands.LevelZero.eval_smul, map_add, map_smul,
      smul_eq_mul, eval_cell_smoothInduced P ψ w u z lam hzu z' c' hz' hwz]
    ring
  set B' : Set F := {y | y * lam ∈ B} with hB'def
  have hint1 : Integrable (B.indicator fun x => Φ (x * lam⁻¹)) μ :=
    (integrable_indicator_iff hBm).mpr
      ((hΦc.comp (continuous_id.mul continuous_const)).continuousOn.integrableOn_compact hB)
  have hint2 : Integrable (B.indicator Φ) μ :=
    (integrable_indicator_iff hBm).mpr (hΦc.continuousOn.integrableOn_compact hB)
  have hint3 : Integrable (B'.indicator Φ) μ :=
    (integrable_indicator_iff hB'm).mpr (hΦc.continuousOn.integrableOn_compact hB')
  have hstep1 : cellIntegral P ψ μ w u ℓ (a • smoothInduced P ψ z f - b • f) =
      ∫ x, (a * c') * B.indicator (fun x => Φ (x * lam⁻¹)) x - b * B.indicator Φ x ∂μ := by
    unfold cellIntegral
    congr 1
    funext x
    by_cases hx : x ∈ B
    · simp only [Set.indicator_of_mem hx, hval]
    · simp only [Set.indicator_of_notMem hx, hsupp x hx, mul_zero, sub_zero]
  have hrescale : ∫ x, B.indicator (fun x => Φ (x * lam⁻¹)) x ∂μ =
      m * ∫ y, B'.indicator Φ y ∂μ := by
    rw [← hscale]
    congr 1
    funext x
    by_cases hx : x ∈ B
    · have hx' : x * lam⁻¹ ∈ B' := by
        change x * lam⁻¹ * lam ∈ B
        rwa [inv_mul_cancel_right₀ hlam]
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
    · have hx' : x * lam⁻¹ ∉ B' := by
        change ¬ (x * lam⁻¹ * lam ∈ B)
        rwa [inv_mul_cancel_right₀ hlam]
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
  rw [hstep1, integral_sub (hint1.const_mul _) (hint2.const_mul _), integral_const_mul,
    integral_const_mul, hrescale, ← mul_assoc, hmass, ← mul_sub,
    ← integral_sub hint3 hint2]
  congr 1
  congr 1
  funext y
  by_cases h1 : y ∈ B' <;> by_cases h2 : y ∈ B <;>
    simp [Set.indicator_of_mem, Set.indicator_of_notMem, h1, h2]

theorem trace_eq_sum_coord [Module.Finite ℂ W] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Module.Basis ι ℂ W) (φ : W →ₗ[ℂ] W) :
    LinearMap.trace ℂ W φ = ∑ i, e.coord i (φ (e i)) := by
  rw [LinearMap.trace_eq_matrix_trace ℂ e, Matrix.trace]
  simp only [Matrix.diag, LinearMap.toMatrix_apply, Module.Basis.coord_apply]

include hu hcell huP in
/-- **Non-semisimplicity criterion.** Suppose an element `z ∈ P` acts on `W` by a scalar `c`,
conjugates `u(F)` by the dilation `x ↦ x lam⁻¹` with `lam ≠ 0`, and is moved by `w` to an
element `z' ∈ P` acting by a scalar `c'`. Let `a c = b`, `a c' m = b` and `b ≠ 0`. Suppose the
test functions along the cell eventually equal `ψ (bOf x) v`. If the trace of `ψ (bOf x)`,
integrated over the difference of a large compact set and its rescaling, is nonzero, then for
some test function `f` the difference `a · (z·f) − b · f` is not in the kernel of the
`u.range`-coinvariants. -/
theorem exists_centralDifference_not_mem_ker [Module.Finite ℂ W]
    (hG : ∀ s : Finset u.range, ∃ K : OpenSubgroup u.range,
      IsCompact (K : Set u.range) ∧ ∀ g ∈ s, g ∈ K)
    (z : P) (c : ℂ) (hz : ψ z = c • LinearMap.id) (lam : F) (hlam : lam ≠ 0)
    (hzu : ∀ x : F, u (Multiplicative.ofAdd x) * z = z * u (Multiplicative.ofAdd (x * lam⁻¹)))
    (z' : P) (c' : ℂ) (hz' : ψ z' = c' • LinearMap.id) (hwz : w * z = z' * w)
    (m : ℂ) (hscale : ∀ φ : F → ℂ, ∫ x, φ (x * lam⁻¹) ∂μ = m * ∫ x, φ x ∂μ)
    (a b : ℂ) (hab : a * c = b) (hmass : a * c' * m = b) (hb : b ≠ 0)
    (bOf : F → P) (C₀ : Set F)
    (hf : ∀ v : W, ∃ f : SmoothFunctions P ψ,
      ∀ x ∉ C₀, eval P ψ f (w * u (Multiplicative.ofAdd x)) = ψ (bOf x) v)
    (hB : ∀ C : Set F, IsCompact C → ∃ B : Set F, IsCompact B ∧ MeasurableSet B ∧
      IsCompact {y | y * lam ∈ B} ∧ MeasurableSet {y | y * lam ∈ B} ∧ C ⊆ B ∧
      (∀ y, {y | y * lam ∈ B}.indicator (1 : F → ℂ) y - B.indicator 1 y ≠ 0 → y ∉ C₀) ∧
      ∫ y, ({y | y * lam ∈ B}.indicator 1 y - B.indicator 1 y) *
        LinearMap.trace ℂ W (ψ (bOf y)) ∂μ ≠ 0) :
    ∃ f : SmoothFunctions P ψ, a • smoothInduced P ψ z f - b • f ∉
      Representation.Coinvariants.ker ((smoothInduced P ψ).comp u.range.subtype) := by
  classical
  let e := Module.finBasis ℂ W
  choose f hfv using fun i => hf (e i)
  let g : Fin (Module.finrank ℂ W) → SmoothFunctions P ψ :=
    fun i => a • smoothInduced P ψ z (f i) - b • f i
  have hgv (i : Fin (Module.finrank ℂ W)) (p : P) : eval P ψ (g i) p = 0 :=
    centralDifference_vanishing P ψ z c hz a b hab (f i) p
  have hcs (i : Fin (Module.finrank ℂ W)) :=
    hasCompactSupport_cellValue P ψ w u hcell (e.coord i) (g i) (hgv i)
  let C : Set F := ⋃ i, tsupport (cellValue P ψ w u (e.coord i) (g i))
  have hC : IsCompact C := isCompact_iUnion fun i => hcs i
  obtain ⟨B, hBc, hBm, hB'c, hB'm, hCB, hann, htr⟩ := hB C hC
  set ind : F → ℂ := fun y => {y | y * lam ∈ B}.indicator 1 y - B.indicator 1 y with hind
  have hcomp (i : Fin (Module.finrank ℂ W)) :
      cellIntegral P ψ μ w u (e.coord i) (g i) =
        b * ∫ y, ind y * e.coord i (ψ (bOf y) (e i)) ∂μ := by
    rw [cellIntegral_centralDifference P ψ μ w u hu (e.coord i) z lam hlam hzu z' c' hz' hwz m
      hscale a b hmass (f i) B hBc hBm hB'c hB'm (fun x hx =>
        image_eq_zero_of_notMem_tsupport fun hx' => hx (hCB (Set.mem_iUnion.mpr ⟨i, hx'⟩)))]
    congr 1
    congr 1
    funext y
    by_cases hy : ind y = 0
    · change ind y * _ = ind y * _
      rw [hy, zero_mul, zero_mul]
    · change ind y * e.coord i (eval P ψ (f i) (w * u (Multiplicative.ofAdd y))) = _
      rw [hfv i y (hann y hy)]
  have hint (i : Fin (Module.finrank ℂ W)) :
      Integrable (fun y => ind y * e.coord i (ψ (bOf y) (e i))) μ := by
    have hΦc := continuous_cellValue P ψ w u hu (e.coord i) (f i)
    have h1 : Integrable ({y | y * lam ∈ B}.indicator
        (cellValue P ψ w u (e.coord i) (f i))) μ :=
      (integrable_indicator_iff hB'm).mpr (hΦc.continuousOn.integrableOn_compact hB'c)
    have h2 : Integrable (B.indicator (cellValue P ψ w u (e.coord i) (f i))) μ :=
      (integrable_indicator_iff hBm).mpr (hΦc.continuousOn.integrableOn_compact hBc)
    refine (h1.sub h2).congr (Filter.Eventually.of_forall fun y => ?_)
    by_cases hy : ind y = 0
    · have h' : {y | y * lam ∈ B}.indicator (cellValue P ψ w u (e.coord i) (f i)) y =
          B.indicator (cellValue P ψ w u (e.coord i) (f i)) y := by
        by_cases h1 : y ∈ {y | y * lam ∈ B} <;> by_cases h2 : y ∈ B <;>
          simp_all [ind, Set.indicator_of_mem, Set.indicator_of_notMem]
      change _ - _ = ind y * _
      rw [h', sub_self, hy, zero_mul]
    · have hval : cellValue P ψ w u (e.coord i) (f i) y = e.coord i (ψ (bOf y) (e i)) := by
        change e.coord i (eval P ψ (f i) (w * u (Multiplicative.ofAdd y))) = _
        rw [hfv i y (hann y hy)]
      change _ - _ = ind y * _
      rw [← hval]
      by_cases h1 : y ∈ {y | y * lam ∈ B} <;> by_cases h2 : y ∈ B <;>
        simp [ind, Set.indicator_of_mem, Set.indicator_of_notMem, h1, h2]
  have hsum : ∑ i, cellIntegral P ψ μ w u (e.coord i) (g i) =
      b * ∫ y, ind y * LinearMap.trace ℂ W (ψ (bOf y)) ∂μ := by
    simp only [hcomp, ← Finset.mul_sum]
    congr 1
    rw [← integral_finsetSum _ fun i _ => hint i]
    congr 1
    funext y
    rw [trace_eq_sum_coord e, Finset.mul_sum]
  have hne : ∃ i, cellIntegral P ψ μ w u (e.coord i) (g i) ≠ 0 := by
    by_contra hall
    have h0 : ∑ i, cellIntegral P ψ μ w u (e.coord i) (g i) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        by_contra hi
        exact hall ⟨i, hi⟩
    rw [hsum] at h0
    exact (mul_ne_zero hb htr) h0
  obtain ⟨i, hi⟩ := hne
  exact ⟨f i, not_mem_ker_of_cellIntegral_ne_zero P ψ μ w u hu hcell huP hG (e.coord i) (g i)
    (hgv i) hi⟩

end Computation

end Langlands.Induction.OpenCell
