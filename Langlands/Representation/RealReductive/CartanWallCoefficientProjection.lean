import Langlands.Representation.RealReductive.TranslatedCartanNumerator
import Langlands.Representation.RealReductive.CartanChamberExpansion

/-! # Exact coefficients of a Cartan expansion translated onto a wall -/
noncomputable section

open MeasureTheory Filter Set Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Archimedean
  Langlands.Geometry.Manifold Langlands.Analysis Langlands.Analysis.SmoothCartesianGerm
open scoped BigOperators Classical ContDiff Manifold TensorProduct Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w i j
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G) {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

private local instance : NormedRing A := moduleNormedRing A
private local instance : NormedAlgebra ℝ A := moduleNormedAlgebra A
private local instance : CompleteSpace A := moduleNormedRing_completeSpace A
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "H" => R.cartanSliceSubalgebra 𝔱
local notation "W" => rootReflectionGroup H

variable {F : HilbertRepresentation.{v, w} G} [FiniteDimensional ℂ F.Space]
  {K : Type j} [Fintype K]

open private cartanSliceRestrictForm_shift coord_action_mul_cartanSlice from
  Langlands.Representation.RealReductive.RegularCartanNumeratorProjection

variable {X : R.cartanSliceSubalgebra 𝔱} (B : SortedWeightBasis (R.cartanSliceSubalgebra 𝔱) X) (C : WeightBasis (R.cartanSliceSubalgebra 𝔱))
  (b : R.cartanSubgroup 𝔱) {x : 𝔱} {θ : R.zeroGroup → ℂ} {Θ : G → ℂ} {z : R.envelopingCenter}
  (e : Module.Basis K ℂ F.Space) (wt : K → 𝔱 →ₗ[ℝ] ℂ)
local notation "g" => ((b : G) * R.cartanSlice 𝔱 x)

set_option maxHeartbeats 2300000 in
/-- Central projection on an expansion based at `b` uses the tensor matrix
at `b`, even if the regular germ is taken at a nonzero displacement. -/
theorem basedCartanExpansion_of_tensorProjection
    {J : Type i} [Fintype J] (h₀ : R.zeroGroup = ⊤) (ht : R.IsCartanSubalgebra 𝔱)
    (hX : IsRealRegular H X) (hg : R.IsRegular g)
    (hderiv : IsLocalTensorCharacterDerivative F θ z Θ)
    (hclass : IsConjugationInvariantNear (θ ∘ (R.fullSliceEquiv h₀).symm) g)
    (Λ : J → H →ₗ[ℂ] ℂ) (c : J → ℂ)
    (hexp : R.HasBasedCartanExpansion B C b (θ ∘ (R.fullSliceEquiv h₀).symm) Λ x c)
    (hwt : ∀ (y : 𝔱) i, F.action (R.cartanSlice 𝔱 y) (e i) = Complex.exp (wt i y) • e i)
    (Λ₀ : H →ₗ[ℂ] ℂ) (hz : R.cartanSliceParameterCharacter ht Λ₀ z = 1)
    (hselect : ∀ j i, R.cartanSliceParameterCharacter ht (Λ j + R.cartanSliceForm 𝔱 (wt i)) ≠
      R.cartanSliceParameterCharacter ht Λ₀ →
      R.cartanSliceParameterCharacter ht (Λ j + R.cartanSliceForm 𝔱 (wt i)) z = 0) :
    R.HasBasedCartanExpansion B C b Θ
      (fun p : J × K => Λ p.1 + R.cartanSliceForm 𝔱 (wt p.2)) x
      (R.projectedCartanCoefficient (F := F) (b : G) Λ c e wt Λ₀) := by
  have hfix := R.adjoint_mul_cartanSlice_fixes ht (R.mem_cartanSubgroup.mp b.property) x
  let d : R.cartanSubgroup 𝔱 := ⟨⟨g, h₀.ge trivial⟩, R.mem_cartanSubgroup.mpr hfix⟩
  let c' := R.cartanForwardCoefficients Λ (C.rho X) x c
  have hnum : R.HasCartanSliceNumerator B (C.rho X) g (θ ∘ (R.fullSliceEquiv h₀).symm) Λ c' := by
    have he : (d : G) = g := rfl
    have hbase := HasBasedCartanExpansion.forward (b := d) (k := b) (B := B) (C := C) (x := x) (y := 0)
      (θ := θ ∘ (R.fullSliceEquiv h₀).symm) (Λ := Λ) (c := c) ht he (by rw [add_zero]; exact hexp)
    exact hbase
  have hp := R.cartanSliceNumerator_of_isLocalTensorCharacterDerivative h₀ ht hX B C hg hfix
    hderiv hclass Λ c' hnum e wt hwt Λ₀ hz hselect
  let L (p : J × K) := Λ p.1 + R.cartanSliceForm 𝔱 (wt p.2)
  have heq : R.cartanRebase L (C.rho X) x
      (R.projectedCartanCoefficient (F := F) g Λ c' e wt Λ₀) =
      R.projectedCartanCoefficient (F := F) (b : G) Λ c e wt Λ₀ := by
    funext p
    simp only [cartanRebase, projectedCartanCoefficient, c', cartanForwardCoefficients, L,
      cartanSliceRestrictForm_shift, Complex.exp_add, coord_action_mul_cartanSlice R e wt hwt]
    split_ifs
    · field_simp
    · simp
  rw [← heq]
  exact HasCartanSliceNumerator.based (b := b) (x := x) (C := C) ht hp

variable {Λ₀ Λ₁ : (R.cartanSliceSubalgebra 𝔱) →ₗ[ℂ] ℂ}

/-- The diagonal entry on the unique tensor basis line selected by inverse
Weyl index `w`, at the fixed Cartan base point. -/
def wallShiftFactor (hs : IsUniqueWallShift W Λ₀ Λ₁ (fun i => R.cartanSliceForm 𝔱 (wt i)))
    (w : W) : ℂ :=
  let i := (hs w⁻¹).choose
  e.coord i (F.action (b : G) (e i))

set_option maxHeartbeats 2300000 in
/-- Under unique weight selection, translation multiplies each seed
coefficient by its selected diagonal entry, even for coincident target rates. -/
theorem basedCartanExpansion_of_uniqueWallShift [Fintype W]
    (h₀ : R.zeroGroup = ⊤) (ht : R.IsCartanSubalgebra 𝔱)
    (hX : IsRealRegular H X) (hg : R.IsRegular g)
    (hderiv : IsLocalTensorCharacterDerivative F θ z Θ)
    (hclass : IsConjugationInvariantNear (θ ∘ (R.fullSliceEquiv h₀).symm) g)
    (c : W → ℂ)
    (hexp : R.HasBasedCartanExpansion B C b (θ ∘ (R.fullSliceEquiv h₀).symm)
      (fun w : W => w.val.symm Λ₁) x c)
    (hwt : ∀ (y : 𝔱) i, F.action (R.cartanSlice 𝔱 y) (e i) = Complex.exp (wt i y) • e i)
    (hs : IsUniqueWallShift W Λ₀ Λ₁ (fun i => R.cartanSliceForm 𝔱 (wt i)))
    (hz : R.cartanSliceParameterCharacter ht Λ₀ z = 1)
    (hselect : ∀ (w : W) i,
      R.cartanSliceParameterCharacter ht (w.val.symm Λ₁ + R.cartanSliceForm 𝔱 (wt i)) ≠
        R.cartanSliceParameterCharacter ht Λ₀ →
      R.cartanSliceParameterCharacter ht (w.val.symm Λ₁ + R.cartanSliceForm 𝔱 (wt i)) z = 0) :
    R.HasBasedCartanExpansion B C b Θ (fun w : W => w.val.symm Λ₀) x
      (fun w => c w * R.wallShiftFactor (F := F) b e wt hs w) := by
  have hp := R.basedCartanExpansion_of_tensorProjection B C b e wt h₀ ht hX hg hderiv hclass
    _ c hexp hwt Λ₀ hz hselect
  unfold HasBasedCartanExpansion at hp ⊢
  filter_upwards [hp] with y hy
  refine hy.trans ?_
  rw [schmidCartanWallExpansion, Fintype.sum_prod_type, schmidCartanWallExpansion]
  refine Finset.sum_congr rfl fun w _ => ?_
  let i := (hs w⁻¹).choose
  have hi : w.val.symm Λ₁ + R.cartanSliceForm 𝔱 (wt i) = w.val.symm Λ₀ := (hs w⁻¹).choose_spec.1
  rw [Finset.sum_eq_single i]
  · have horbit : ∃ t : W, t.val (w.val.symm Λ₁ + R.cartanSliceForm 𝔱 (wt i)) = Λ₀ :=
      ⟨w, by rw [hi, LinearEquiv.apply_symm_apply]⟩
    rw [hi] at horbit
    simp only [projectedCartanCoefficient, hi, ite_eq_left horbit, wallShiftFactor, i]
  · intro j _ hj
    have hn : ¬∃ t : W, t.val (w.val.symm Λ₁ + R.cartanSliceForm 𝔱 (wt j)) = Λ₀ :=
      fun he => hj ((hs w⁻¹).choose_spec.2 j he)
    simp only [projectedCartanCoefficient, ite_eq_right hn, zero_mul]
  · simp

end Langlands.RealReductive.RealReductiveGroup
