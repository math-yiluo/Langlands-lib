import Langlands.Shimura.Unitary.Adelic
import Langlands.Shimura.Unitary.SimilitudeScalarProduct
import Langlands.BaseChange.OrbitalIntegral
import Mathlib.RingTheory.SimpleRing.Defs
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.RingTheory.Trace.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Invariance of the covolume of unitary similitude groups under hermitian twisting

Let `B` be a finite-dimensional simple `ℚ`-algebra and `σ` an involution of `B` that is not
the identity on the centre `K` of `B` (an involution of the second kind). The `ℚ`-group
`I = GU(B, σ)` has the points `I(R) = {g ∈ (R ⊗ B)ˣ : g σ(g) ∈ Rˣ}`. For a `σ`-symmetric
unit `h` of `B`, the involution `σ_h(x) = h⁻¹ σ(x) h` gives a second group `I' = GU(B, σ_h)`,
an inner twist of `I`.

The quotient `A(ℝ)⁰ \ I(𝔸)` by the positive real scalars is realized as the product
`I₁ × I(𝔸_f)` of the real slice `I₁ = {g ∈ I(ℝ) : ν(g) = ±1}` and the finite adelic points,
with `I(ℚ)` embedded by `γ ↦ (|ν(γ)|^{-1/2} γ, γ)`. Haar measures on `I₁ × I(𝔸_f)` and on
`I'₁ × I'(𝔸_f)` are compatible (`AreTraceCompatible`) when

* at the real place, both slice measures have the same density at the identity with respect
  to the trace form `(X, Y) ↦ Tr_{ℝ ⊗ B/ℝ}(XY)` on the skew elements, read on exponential
  boxes;
* at the finite places, for a `σ`-stable order `Λ` of `B`, the principal congruence subgroups
  `K_N`, `K'_N` of level `N` and the lattices `L_N = 𝔤 ∩ NΛ`, `L'_N = 𝔤' ∩ NΛ` of the Lie
  algebras satisfy `μ_f(K_N)² |disc L_N| = μ'_f(K'_N)² |disc L'_N|` for every multiple `N`
  of some `N₀`, the discriminants being taken for the trace form `Tr_{B/ℚ}(XY)`.

`UnitarySimilitudeInnerTwistCovolumeStatement` asserts that the covolumes of `I(ℚ)` and
`I'(ℚ)` are then equal. It is the case of these groups of the invariance of Tamagawa numbers
under inner twisting (Kottwitz, *Tamagawa numbers*, Ann. of Math. 127 (1988)). This file states
the proposition and does not prove it. See `UnitarySimilitudeInnerTwistCovolumeStatement.md`.
-/

noncomputable section

open MeasureTheory Filter Topology Langlands.QuotientIntegration
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

section HermitianTwist

variable {R B : Type*} [CommRing R] [Ring B] [Algebra R B]

/-- The involution `x ↦ h⁻¹ σ(x) h` attached to a `σ`-symmetric unit `h`. -/
def hermitianTwist (σ : AlgebraInvolution R B) (h : Bˣ) (hh : σ (h : B) = h) :
    AlgebraInvolution R B where
  linear :=
    { toFun a := (↑h⁻¹ : B) * σ a * (h : B)
      map_add' a b := by simp [mul_add, add_mul]
      map_smul' r a := by simp }
  map_one := by simp
  map_mul a b := by
    change (↑h⁻¹ : B) * σ (a * b) * (h : B) =
      ((↑h⁻¹ : B) * σ b * (h : B)) * ((↑h⁻¹ : B) * σ a * (h : B))
    simp [mul_assoc]
  involutive a := by
    have hu : σ.units h = h := Units.ext hh
    have hi : σ (↑h⁻¹ : B) = (↑h⁻¹ : B) := by
      change (σ.units h⁻¹ : B) = _
      rw [σ.units_inv, hu]
    change (↑h⁻¹ : B) * σ ((↑h⁻¹ : B) * σ a * (h : B)) * (h : B) = a
    simp only [σ.apply_mul, σ.apply_apply, hi, hh]
    simp [mul_assoc]

@[simp] theorem hermitianTwist_apply (σ : AlgebraInvolution R B) (h : Bˣ)
    (hh : σ (h : B) = h) (a : B) :
    σ.hermitianTwist h hh a = (↑h⁻¹ : B) * σ a * (h : B) := rfl

end HermitianTwist

variable {B : Type} [Ring B] [Algebra ℚ B] (σ : AlgebraInvolution ℚ B)

/-- An involution of a `ℚ`-algebra is of the second kind when it moves some central
element. -/
def IsSecondKind : Prop := ∃ z ∈ Subring.center B, σ z ≠ z

section Slice

/-- The real slice `I₁ = {g ∈ I(ℝ) : ν(g) = ±1}`. Every real point is uniquely a positive
real scalar times a point of `I₁`. -/
def realSlice : Subgroup (σ.Points ℝ) :=
  ((powMonoidHom 2).comp (Points.multiplier σ ℝ)).ker

/-- The Borel σ-algebra of the real slice. -/
instance realSliceMeasurableSpace : MeasurableSpace σ.realSlice := borel _

instance realSliceBorelSpace : BorelSpace σ.realSlice := ⟨rfl⟩

/-- The real scalar `r`, a real point of multiplier `r²`. -/
def realScalarPoint : ℝˣ →* σ.Points ℝ := (σ.baseChange ℝ).scalarSimilitude

theorem multiplier_realScalarPoint (r : ℝˣ) :
    Points.multiplier σ ℝ (σ.realScalarPoint r) = r ^ 2 := rfl

theorem realScalarPoint_commute (r : ℝˣ) (g : σ.Points ℝ) :
    σ.realScalarPoint r * g = g * σ.realScalarPoint r :=
  ((σ.baseChange ℝ).scalarSimilitude_commute r g).eq

/-- The positive scalar `√|ν(g)|` of a real point. -/
def sliceScale (g : σ.Points ℝ) : ℝˣ :=
  Units.mk0 (Real.sqrt |((Points.multiplier σ ℝ g : ℝˣ) : ℝ)|)
    (Real.sqrt_ne_zero'.2 (abs_pos.2 (Points.multiplier σ ℝ g).ne_zero))

theorem sliceScale_mul (g g' : σ.Points ℝ) :
    σ.sliceScale (g * g') = σ.sliceScale g * σ.sliceScale g' := by
  apply Units.ext
  simp only [sliceScale, Units.val_mk0, Units.val_mul, _root_.map_mul, abs_mul]
  exact Real.sqrt_mul (abs_nonneg _) _

theorem sliceScale_one : σ.sliceScale 1 = 1 := by
  apply Units.ext
  simp [sliceScale]

theorem mem_realSlice_scale_inv_mul (g : σ.Points ℝ) :
    (σ.realScalarPoint (σ.sliceScale g))⁻¹ * g ∈ σ.realSlice := by
  change (Points.multiplier σ ℝ ((σ.realScalarPoint (σ.sliceScale g))⁻¹ * g)) ^ 2 = 1
  have key : Points.multiplier σ ℝ ((σ.realScalarPoint (σ.sliceScale g))⁻¹ * g) =
      ((σ.sliceScale g) ^ 2)⁻¹ * Points.multiplier σ ℝ g := by
    rw [_root_.map_mul, map_inv, multiplier_realScalarPoint]
  have hs : ((σ.sliceScale g : ℝˣ) : ℝ) ^ 2 = |((Points.multiplier σ ℝ g : ℝˣ) : ℝ)| := by
    simp only [sliceScale, Units.val_mk0]
    exact Real.sq_sqrt (abs_nonneg _)
  rw [key]
  apply Units.ext
  simp only [Units.val_pow_eq_pow_val, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_one]
  rw [hs, mul_pow, inv_pow, sq_abs, inv_mul_cancel₀]
  exact pow_ne_zero _ (Points.multiplier σ ℝ g).ne_zero

/-- The projection `g ↦ √|ν(g)|⁻¹ g` of the real points onto the real slice, along the
positive real scalars. -/
def sliceProjection : σ.Points ℝ →* σ.realSlice where
  toFun g := ⟨(σ.realScalarPoint (σ.sliceScale g))⁻¹ * g, σ.mem_realSlice_scale_inv_mul g⟩
  map_one' := by
    apply Subtype.ext
    change (σ.realScalarPoint (σ.sliceScale 1))⁻¹ * 1 = 1
    rw [sliceScale_one, _root_.map_one, inv_one, mul_one]
  map_mul' g g' := by
    apply Subtype.ext
    change (σ.realScalarPoint (σ.sliceScale (g * g')))⁻¹ * (g * g') =
      ((σ.realScalarPoint (σ.sliceScale g))⁻¹ * g) *
        ((σ.realScalarPoint (σ.sliceScale g'))⁻¹ * g')
    have hc : ∀ (t : ℝˣ) (x : σ.Points ℝ),
        (σ.realScalarPoint t)⁻¹ * x = x * (σ.realScalarPoint t)⁻¹ := by
      intro t x
      rw [← map_inv]
      exact σ.realScalarPoint_commute t⁻¹ x
    rw [sliceScale_mul, _root_.map_mul, mul_inv_rev, hc (σ.sliceScale g')]
    simp only [mul_assoc]
    rw [← mul_assoc _ g g', hc (σ.sliceScale g') g]
    simp only [mul_assoc]

/-- The quotient `A(ℝ)⁰ \ I(𝔸)` by the positive real scalars, realized as `I₁ × I(𝔸_f)`. -/
def SlicePoints : Type := σ.realSlice × σ.FiniteAdelicPoints

instance : Group σ.SlicePoints := inferInstanceAs (Group (σ.realSlice × σ.FiniteAdelicPoints))

instance : TopologicalSpace σ.SlicePoints :=
  inferInstanceAs (TopologicalSpace (σ.realSlice × σ.FiniteAdelicPoints))

instance [Module.Finite ℚ B] : IsTopologicalGroup σ.SlicePoints :=
  inferInstanceAs (IsTopologicalGroup (σ.realSlice × σ.FiniteAdelicPoints))

/-- The Borel σ-algebra of `I₁ × I(𝔸_f)`. -/
instance slicePointsMeasurableSpace : MeasurableSpace σ.SlicePoints := borel _

instance slicePointsBorelSpace : BorelSpace σ.SlicePoints := ⟨rfl⟩

/-- The rational points in `I₁ × I(𝔸_f)`: `γ ↦ (√|ν(γ)|⁻¹ γ, γ)`. -/
def rationalSlicePoint : σ.similitudes →* σ.SlicePoints :=
  ((σ.sliceProjection).comp (σ.diagonalPoints ℝ)).prod σ.finiteAdelicDiagonal

/-- The image of `I(ℚ)` in `I₁ × I(𝔸_f)`. -/
def rationalSliceSubgroup : Subgroup σ.SlicePoints := σ.rationalSlicePoint.range

/-- The Borel σ-algebra of the image of `I(ℚ)`. -/
instance rationalSliceSubgroupMeasurableSpace : MeasurableSpace σ.rationalSliceSubgroup :=
  borel _

instance rationalSliceSubgroupBorelSpace : BorelSpace σ.rationalSliceSubgroup := ⟨rfl⟩

end Slice

section Compatibility

/-- The Borel σ-algebra of the finite adelic points, installed as a local instance where it
is used. -/
abbrev finiteAdelicBorel : MeasurableSpace σ.FiniteAdelicPoints := borel _

attribute [local instance] finiteAdelicBorel

/-- A measure `m` on `I₁ × I(𝔸_f)` is the product of Haar measures `μ₁` on `I₁` and `μ_f` on
`I(𝔸_f)`. -/
structure IsSliceProductHaar (μ₁ : Measure σ.realSlice) (μf : Measure σ.FiniteAdelicPoints)
    (m : Measure σ.SlicePoints) : Prop where
  slice_haar : μ₁.IsHaarMeasure
  finite_haar : μf.IsHaarMeasure
  haar : m.IsHaarMeasure
  rectangle : ∀ (S : Set σ.realSlice) (T : Set σ.FiniteAdelicPoints), MeasurableSet S →
    MeasurableSet T → m (S ×ˢ T) = μ₁ S * μf T

/-- The real skew elements `{X ∈ ℝ ⊗ B : σ X = -X}`, the Lie algebra of the real slice. -/
def realSkew : Submodule ℝ (ℝ ⊗[ℚ] B) where
  carrier := {X | σ.baseChange ℝ X = -X}
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    change σ.baseChange ℝ X = -X at hX
    change σ.baseChange ℝ Y = -Y at hY
    change σ.baseChange ℝ (X + Y) = -(X + Y)
    rw [(σ.baseChange ℝ).apply_add, hX, hY, neg_add]
  smul_mem' r X hX := by
    change σ.baseChange ℝ X = -X at hX
    change σ.baseChange ℝ (r • X) = -(r • X)
    rw [(σ.baseChange ℝ).apply_smul, hX, smul_neg]

/-- The Haar density of a measure `μ` on the real slice at the identity, relative to the
trace form `(X, Y) ↦ Tr_{ℝ ⊗ B/ℝ}(XY)` on the skew elements, is `c`: for every real basis of
the skew elements, the measure of the image under the exponential map of the box of
half-width `ε`, divided by the coordinate volume `(2ε)^d` of the box, tends to `c` times the
square root of the absolute value of the Gram determinant of the trace form. -/
def HasSliceTraceDensity [Module.Finite ℚ B] (μ : Measure σ.realSlice) (c : ℝ) : Prop :=
  letI : TopologicalSpace (ℝ ⊗[ℚ] B) := moduleTopology ℝ (ℝ ⊗[ℚ] B)
  letI : IsTopologicalRing (ℝ ⊗[ℚ] B) := IsModuleTopology.isTopologicalRing ℝ _
  ∀ b : Module.Basis (Fin (Module.finrank ℝ σ.realSkew)) ℝ σ.realSkew,
    Tendsto (fun ε : ℝ =>
      (μ {g | (((σ.baseChange ℝ).underlyingUnit (g : σ.Points ℝ) : (ℝ ⊗[ℚ] B)ˣ) :
          ℝ ⊗[ℚ] B) ∈ (fun X : σ.realSkew => NormedSpace.exp (X : ℝ ⊗[ℚ] B)) ''
            {X | ∀ i, |b.repr X i| < ε}}).toReal / (2 * ε) ^ Module.finrank ℝ σ.realSkew)
      (𝓝[>] 0)
      (𝓝 (c * Real.sqrt |(Matrix.of fun i j =>
        LinearMap.trace ℝ (ℝ ⊗[ℚ] B)
          (LinearMap.mulLeft ℝ ((b i : ℝ ⊗[ℚ] B) * (b j : ℝ ⊗[ℚ] B)))).det|))

/-- The Lie algebra `𝔤 = {X ∈ B : X + σ X ∈ ℚ}` of `GU(B, σ)`. -/
def lieAlgebra : Submodule ℚ B where
  carrier := {X | ∃ q : ℚ, X + σ X = algebraMap ℚ B q}
  zero_mem' := ⟨0, by simp⟩
  add_mem' {X Y} hX hY := by
    obtain ⟨p, hp⟩ := hX
    obtain ⟨q, hq⟩ := hY
    refine ⟨p + q, ?_⟩
    rw [σ.apply_add, map_add, ← hp, ← hq]
    abel
  smul_mem' r X hX := by
    obtain ⟨q, hq⟩ := hX
    refine ⟨r * q, ?_⟩
    rw [σ.apply_smul, ← smul_add, hq, _root_.map_mul, Algebra.smul_def]

/-- The lattice `NΛ` of an order `Λ`. -/
def scaledLattice (Λ : Subring B) (N : ℕ) : Submodule ℤ B :=
  (AddSubgroup.toIntSubmodule Λ.toAddSubgroup).map (LinearMap.lsmul ℤ B (N : ℤ))

/-- The lattice `L_N = 𝔤 ∩ NΛ` of the Lie algebra. -/
def congruenceLieLattice (Λ : Subring B) (N : ℕ) : Submodule ℤ B :=
  scaledLattice Λ N ⊓ σ.lieAlgebra.restrictScalars ℤ

/-- The closure in `𝔸_f ⊗ B` of the image of a subset of `B`. For a lattice `L` of `B` it is
the completion `L̂ = Ẑ ⊗ L`. -/
def finiteAdelicClosure (S : Set B) : Set (Langlands.Global.FiniteAdeles ℚ ⊗[ℚ] B) :=
  letI : TopologicalSpace (Langlands.Global.FiniteAdeles ℚ ⊗[ℚ] B) :=
    moduleTopology (Langlands.Global.FiniteAdeles ℚ) _
  closure ((fun x : B => (1 : Langlands.Global.FiniteAdeles ℚ) ⊗ₜ[ℚ] x) '' S)

/-- The principal congruence subgroup `K_N` of `I(𝔸_f)` attached to an order `Λ`: the
similitudes `g` with `g - 1` and `g⁻¹ - 1` in `NΛ̂`. -/
def congruencePoints (Λ : Subring B) (N : ℕ) : Set σ.FiniteAdelicPoints :=
  {g | (((σ.baseChange (Langlands.Global.FiniteAdeles ℚ)).underlyingUnit g :
        (Langlands.Global.FiniteAdeles ℚ ⊗[ℚ] B)ˣ) : Langlands.Global.FiniteAdeles ℚ ⊗[ℚ] B) - 1 ∈
        finiteAdelicClosure (scaledLattice Λ N : Set B) ∧
      ((((σ.baseChange (Langlands.Global.FiniteAdeles ℚ)).underlyingUnit g)⁻¹ :
        (Langlands.Global.FiniteAdeles ℚ ⊗[ℚ] B)ˣ) : Langlands.Global.FiniteAdeles ℚ ⊗[ℚ] B) - 1 ∈
        finiteAdelicClosure (scaledLattice Λ N : Set B)}

/-- The Gram determinant `det (Tr_{B/ℚ}(v_i v_j))` of a finite family in `B`. -/
def traceGramDet {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → B) : ℚ :=
  (Matrix.of fun i j => LinearMap.trace ℚ B (LinearMap.mulLeft ℚ (v i * v j))).det

/-- `Λ` is a `σ`-stable order of `B`: a subring, finitely generated as an abelian group,
spanning `B` over `ℚ` and stable under `σ`. -/
structure IsStableOrder (Λ : Subring B) : Prop where
  stable : ∀ x ∈ Λ, σ x ∈ Λ
  fg : Λ.toAddSubgroup.FG
  span : Submodule.span ℚ (Λ : Set B) = ⊤

end Compatibility

end Langlands.Shimura.AlgebraInvolution

namespace Langlands.Global

open Langlands.Shimura Langlands.Shimura.AlgebraInvolution

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

attribute [local instance] AlgebraInvolution.finiteAdelicBorel

variable {B : Type} [Ring B] [Algebra ℚ B]

/-- Haar measures `m` on `I₁ × I(𝔸_f)` for `I = GU(B, σ)` and `m'` on `I'₁ × I'(𝔸_f)` for
`I' = GU(B, σ')` are compatible: they are products of Haar measures on the real slices and the
finite adelic points such that

* the two slice measures have the same density `c` at the identity with respect to the trace
  form on the real skew elements (`HasSliceTraceDensity`);
* for some order `Λ` of `B` stable under `σ` and some `N₀ > 0`, at every level `N > 0`
  divisible by `N₀` the finite measures of the principal congruence subgroups and the trace
  discriminants of the lattices `L_N = 𝔤 ∩ NΛ`, `L'_N = 𝔤' ∩ NΛ` satisfy
  `μ_f(K_N)² |disc L_N| = μ'_f(K'_N)² |disc L'_N|`.

When the restricted trace pairings are nondegenerate, the equality compares the Haar
volumes divided by the self-dual volumes of the corresponding completed Lie lattices.
For a lattice `L` in this case, its self-dual volume for the standard finite adelic
character is `vol(L̂) = |disc L|^{-1/2}`. -/
def AreTraceCompatible [Module.Finite ℚ B] (σ σ' : AlgebraInvolution ℚ B)
    (m : Measure σ.SlicePoints) (m' : Measure σ'.SlicePoints) : Prop :=
  ∃ (μ₁ : Measure σ.realSlice) (μf : Measure σ.FiniteAdelicPoints)
    (μ₁' : Measure σ'.realSlice) (μf' : Measure σ'.FiniteAdelicPoints) (c : ℝ),
    σ.IsSliceProductHaar μ₁ μf m ∧ σ'.IsSliceProductHaar μ₁' μf' m' ∧
    σ.HasSliceTraceDensity μ₁ c ∧ σ'.HasSliceTraceDensity μ₁' c ∧
    ∃ Λ : Subring B, σ.IsStableOrder Λ ∧ ∃ N₀ : ℕ, 0 < N₀ ∧
      ∀ N : ℕ, 0 < N → N₀ ∣ N →
        ∀ (b : Module.Basis (Fin (Module.finrank ℤ (σ.congruenceLieLattice Λ N))) ℤ
            (σ.congruenceLieLattice Λ N))
          (b' : Module.Basis (Fin (Module.finrank ℤ (σ'.congruenceLieLattice Λ N))) ℤ
            (σ'.congruenceLieLattice Λ N)),
          μf (σ.congruencePoints Λ N) ^ 2 *
              ENNReal.ofReal |((traceGramDet (fun i => (b i : B)) : ℚ) : ℝ)| =
            μf' (σ'.congruencePoints Λ N) ^ 2 *
              ENNReal.ofReal |((traceGramDet (fun i => (b' i : B)) : ℚ) : ℝ)|

/-- **Invariance of covolumes of unitary similitude groups under hermitian twisting.** Let `B`
be a finite-dimensional simple `ℚ`-algebra, `σ` an involution of `B` of the second kind and `h`
a `σ`-symmetric unit of `B`, with `σ_h(x) = h⁻¹ σ(x) h`. For compatible Haar measures `m` on
`I₁ × I(𝔸_f)` and `m'` on `I'₁ × I'(𝔸_f)`, where `I = GU(B, σ)` and `I' = GU(B, σ_h)`, the
quotient measures on `I(ℚ) \ (I₁ × I(𝔸_f))` and `I'(ℚ) \ (I'₁ × I'(𝔸_f))` compatible with them
and with the counting measures have the same total mass: the covolumes
`vol(A(ℝ)⁰ I(ℚ) \ I(𝔸))` and `vol(A(ℝ)⁰ I'(ℚ) \ I'(𝔸))` agree. -/
def UnitarySimilitudeInnerTwistCovolumeStatement : Prop :=
  ∀ (B : Type) [Ring B] [Algebra ℚ B] [FiniteDimensional ℚ B] [IsSimpleRing B]
    (σ : AlgebraInvolution ℚ B), σ.IsSecondKind →
    ∀ (h : Bˣ) (hh : σ (h : B) = h)
      (m : Measure σ.SlicePoints) (m' : Measure (σ.hermitianTwist h hh).SlicePoints)
      (ν : Measure (LeftQuotient σ.rationalSliceSubgroup))
      (ν' : Measure (LeftQuotient (σ.hermitianTwist h hh).rationalSliceSubgroup)),
      AreTraceCompatible σ (σ.hermitianTwist h hh) m m' →
      IsCompatible σ.rationalSliceSubgroup m Measure.count ν →
      IsCompatible (σ.hermitianTwist h hh).rationalSliceSubgroup m' Measure.count ν' →
      ν Set.univ = ν' Set.univ

end Langlands.Global
