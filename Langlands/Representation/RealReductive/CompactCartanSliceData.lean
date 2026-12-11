import Langlands.Algebra.HarishChandra.SplitCartanOfReductive
import Langlands.Representation.Archimedean.CartanVermaRadial
import Langlands.Representation.RealReductive.CartanRootAction
import Langlands.Representation.RealReductive.CompactCartanInfinitesimalCharacter
import Langlands.Representation.RealReductive.HarishChandraManifoldEnvelopingAction
import Langlands.Representation.RealReductive.ParabolicInductionParameters

/-! # Cartan data in the exponential chart -/

noncomputable section

open LieModule Langlands.Algebra Langlands.Algebra.HarishChandra
  Langlands.Archimedean Langlands.Geometry.Manifold Langlands.LinearLieGroup
open scoped ContDiff Manifold TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G)

private local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
private local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
private local instance : CompleteSpace 𝔸 := moduleNormedRing_completeSpace 𝔸
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "𝔤ₘ" => ComplexGroupLieAlgebra I G
local notation "e𝔤" => LieEnvelopingEquiv.complex R.expChartLieEquiv

variable (𝔱 : LieSubalgebra ℝ R.lieAlgebra)

/-- The complexified Cartan as a subalgebra of the exponential-chart tangent Lie algebra. -/
abbrev cartanSliceSubalgebra : LieSubalgebra ℂ 𝔤ₘ :=
  (R.complexCartanSubalgebra 𝔱).map (e𝔤).toLieHom

local notation "H" => R.cartanSliceSubalgebra 𝔱
local notation "eH" => LieEquiv.lieSubalgebraMap (R.complexCartanSubalgebra 𝔱) e𝔤

/-- Complexification identifies the Cartan directions with the subalgebra in the chart. -/
def cartanSliceEquiv : ℂ ⊗[ℝ] 𝔱 ≃ₗ⁅ℂ⁆ H :=
  (complexifiedLieSubalgebraEquiv 𝔱).trans eH

/-- The complexification of a linear form on the real Cartan, in chart coordinates. -/
def cartanSliceForm (α : 𝔱 →ₗ[ℝ] ℂ) : H →ₗ[ℂ] ℂ :=
  (α.liftBaseChange ℂ).comp (R.cartanSliceEquiv 𝔱).symm.toLinearEquiv.toLinearMap

@[simp]
theorem cartanSliceForm_apply_equiv (α : 𝔱 →ₗ[ℝ] ℂ) (x : ℂ ⊗[ℝ] 𝔱) :
    R.cartanSliceForm 𝔱 α (R.cartanSliceEquiv 𝔱 x) = α.liftBaseChange ℂ x := by
  simp [cartanSliceForm]

@[simp]
theorem cartanSliceForm_apply_transport (α : 𝔱 →ₗ[ℝ] ℂ) (x : R.complexCartanSubalgebra 𝔱) :
    R.cartanSliceForm 𝔱 α (eH x) = R.complexCartanForm α x := by
  have h : (R.cartanSliceForm 𝔱 α).comp (eH).toLinearEquiv.toLinearMap =
      R.complexCartanForm α := by
    apply R.complexCartan_ext
    intro y
    rw [R.complexCartanForm_one]
    change R.cartanSliceForm 𝔱 α (R.cartanSliceEquiv 𝔱 ((1 : ℂ) ⊗ₜ[ℝ] y)) = α y
    simp
  exact LinearMap.congr_fun h x

/-- The image of the complexified Cartan in the chart is split Cartan. -/
theorem isSplitCartan_cartanSliceSubalgebra (h𝔱 : R.IsCartanSubalgebra 𝔱) : IsSplitCartan H :=
  (R.isSplitCartan_complexified splitCartanOfReductive 𝔱 h𝔱).map e𝔤

/-- A real Cartan element, multiplied by `-i` to order roots by imaginary part. -/
def cartanSliceChamber (X₀ : 𝔱) : H := -Complex.I • eH (R.complexCartanOne X₀)

/-- An ordered weight basis in the chart with its real Cartan labels. -/
structure CompactCartanSliceBasis (X₀ : 𝔱) where
  basis : SortedWeightBasis H (R.cartanSliceChamber 𝔱 X₀)
  label : Fin basis.n → 𝔱 →ₗ[ℝ] ℂ
  weight_eq : ∀ i, basis.w i = R.cartanSliceForm 𝔱 (label i)
  mem_rootSpace : ∀ i, (e𝔤).symm (basis.b i) ∈ R.cartanRootSpace 𝔱 (label i)
  exists_label : ∀ α, R.IsRoot 𝔱 α → ∃ i, label i = α

/-- The weighted basis in the ambient complexification transports to the tangent Lie algebra. -/
theorem nonempty_compactCartanSliceBasis (h𝔱 : R.IsCompactCartan 𝔱)
    (X₀ : 𝔱) (hX₀ : R.IsRegularElement 𝔱 X₀) : Nonempty (R.CompactCartanSliceBasis 𝔱 X₀) := by
  obtain ⟨B, α, hw, hmem, hlabel⟩ := R.exists_sortedWeightBasis h𝔱 X₀ hX₀
  let w (i : Fin B.n) : H → ℂ := B.w i ∘ (eH).symm
  have hwcomp (i : Fin B.n) : w i ∘ eH = B.w i := by ext x; simp [w]
  have hval (i : Fin B.n) :
      realWeight w (R.cartanSliceChamber 𝔱 X₀) i =
        realWeight B.w (-Complex.I • R.complexCartanOne X₀) i := by
    change (B.w i ((eH).symm (-Complex.I • eH (R.complexCartanOne X₀)))).re = _
    simp [realWeight]
  let C : SortedWeightBasis H (R.cartanSliceChamber 𝔱 X₀) :=
    { n := B.n
      b := B.b.map (e𝔤).toLinearEquiv
      w := w
      mem := fun i => ((e𝔤).mem_weightSpace_apply_iff rfl (w i) (B.b i)).mpr
        ((hwcomp i).symm ▸ B.mem i)
      antitone := fun i j hij => by simpa only [hval] using B.antitone hij
      zero := fun i hi => by
        obtain ⟨hb, hw₀⟩ := B.zero i ((hval i).symm.trans hi)
        exact ⟨⟨B.b i, hb, rfl⟩, by simp [w, hw₀]⟩
      line := fun i j hi hij => B.line i j (fun h => hi (by simp [w, h]))
        ((hwcomp i).symm.trans ((congrArg (· ∘ eH) hij).trans (hwcomp j))) }
  refine ⟨⟨C, α, ?_, ?_, hlabel⟩⟩
  · intro i
    funext x
    obtain ⟨y, rfl⟩ := (eH).surjective x
    change w i (eH y) = _
    rw [show w i (eH y) = B.w i y from congrFun (hwcomp i) y, hw i]
    exact (R.cartanSliceForm_apply_transport 𝔱 (α i) y).symm
  · intro i
    change (e𝔤).symm (e𝔤 (B.b i)) ∈ _
    simpa only [LieEquiv.symm_apply_apply] using hmem i

variable {R 𝔱}

namespace CompactCartanSliceBasis

variable {X₀ : 𝔱} (B : R.CompactCartanSliceBasis 𝔱 X₀)

theorem realWeight_eq (i : Fin B.basis.n) :
    realWeight B.basis.w (R.cartanSliceChamber 𝔱 X₀) i = (B.label i X₀).im := by
  simp [realWeight, B.weight_eq, cartanSliceChamber, R.complexCartanForm_one, Complex.mul_re]

/-- Each nonzero adjoint weight occurs among the basis weights, so the order is regular. -/
theorem isRealRegular (B : R.CompactCartanSliceBasis 𝔱 X₀) :
    IsRealRegular H (R.cartanSliceChamber 𝔱 X₀) := by
  intro ψ hψ hspace hz
  obtain ⟨x, hx, hx₀⟩ := exists_ne_zero_of_weightSpace_ne_bot hspace
  have hre : B.basis.b.repr x ≠ 0 := by simpa using hx₀
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hre
  have hw := weight_eq_of_basis_repr_ne_zero B.basis.b B.basis.w B.basis.mem hx
    (Finsupp.mem_support_iff.mp hi)
  exact hψ (hw.symm.trans (B.basis.zero i (by simpa only [realWeight, hw] using hz)).2)

/-- A nonzero label is a root, since the basis vector in its root space is nonzero. -/
theorem isRoot_label (i : Fin B.basis.n) (hi : B.label i ≠ 0) : R.IsRoot 𝔱 (B.label i) := by
  refine ⟨hi, fun h => ?_⟩
  have hm := B.mem_rootSpace i
  change R.rootSpace 𝔱 (B.label i) = ⊥ at h
  change (e𝔤).symm (B.basis.b i) ∈ R.rootSpace 𝔱 (B.label i) at hm
  rw [h, Submodule.mem_bot] at hm
  exact B.basis.b.ne_zero i (by simpa using hm)

end CompactCartanSliceBasis

variable (R 𝔱)

/-- Exponentiation of vectors in the Cartan, viewed in the ambient group. -/
def cartanSlice (x : 𝔱) : G := R.exp (x : R.lieAlgebra)

@[simp]
theorem cartanSlice_zero : R.cartanSlice 𝔱 0 = 1 := R.exp_zero

/-- The Cartan slice is a smooth parametrization. -/
theorem contMDiff_cartanSlice : ContMDiff 𝓘(ℝ, 𝔱) I ∞ (R.cartanSlice 𝔱) := by
  let : ChartedSpace R.lieAlgebra R.toUnits.range := R.rangeChartedSpace
  have hs : ContDiff ℝ ∞ (𝔱.toSubmodule.subtypeL : 𝔱 → R.lieAlgebra) :=
    𝔱.toSubmodule.subtypeL.contDiff
  exact (R.contMDiff_rangeEquiv_and_symm ∞).2.comp (R.isExpLieAlgebra.contMDiff_expG_comp hs)

/-- Addition in the Cartan gives multiplication in the group. -/
theorem cartanSlice_add (h𝔱 : R.IsCartanSubalgebra 𝔱) (x y : 𝔱) :
    R.cartanSlice 𝔱 (x + y) = R.cartanSlice 𝔱 x * R.cartanSlice 𝔱 y :=
  R.exp_add_of_commute (R.commute_of_mem_cartan h𝔱 x.property y.property)

/-- The Cartan exponential lies in the centralizer of the Cartan in the identity component. -/
theorem cartanSlice_mem_compactCartanSubgroup (h𝔱 : R.IsCartanSubalgebra 𝔱) (x : 𝔱) :
    R.cartanSlice 𝔱 x ∈ R.compactCartanSubgroup 𝔱 := by
  refine R.mem_compactCartanSubgroup.mpr ⟨R.exp_mem_connectedComponentOfOne _, ?_⟩
  intro y hy
  apply (R.adjoint_eq_self_iff_commute _ _).mpr
  rw [cartanSlice, R.coe_toUnits_exp]
  exact (R.commute_of_mem_cartan h𝔱 x.property hy).exp_left

/-- The tangent of the Cartan slice is the ambient inclusion in the exponential chart. -/
theorem sliceTangent_cartanSlice (x : 𝔱) :
    sliceTangent (R.cartanSlice 𝔱) x = R.expChartLieEquiv (x : R.lieAlgebra) := by
  let L : ℝ →L[ℝ] 𝔱 := (1 : ℝ →L[ℝ] ℝ).smulRight x
  have hL : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝔱) L 0 L := L.hasFDerivAt.hasMFDerivAt
  have hχ : MDifferentiableAt 𝓘(ℝ, 𝔱) I (R.cartanSlice 𝔱) (L 0) :=
    (R.contMDiff_cartanSlice 𝔱).mdifferentiableAt (by simp)
  have h := hχ.hasMFDerivAt.comp 0 hL
  rw [show L 0 = 0 from map_zero L] at h
  have hfun : R.cartanSlice 𝔱 ∘ L = fun t : ℝ => R.exp (t • (x : R.lieAlgebra)) := by
    funext t
    rfl
  rw [hfun] at h
  have he := R.hasMFDerivAt_of_hasDerivAt_toUnits (X := (x : R.lieAlgebra))
    (by simp) (R.hasDerivAt_toUnits_exp_smul x)
  have hh := congrArg (fun A : ℝ →L[ℝ] R.lieAlgebra => A 1) (h.mfderiv.symm.trans he.mfderiv)
  change sliceTangent (R.cartanSlice 𝔱) ((1 : ℝ) • x) =
    (1 : ℝ) • R.expChartLieEquiv (x : R.lieAlgebra) at hh
  simpa only [one_smul] using hh

/-- The complexified tangent matches the Cartan embedding used for weight forms. -/
theorem baseChange_sliceTangent_cartanSlice (x : ℂ ⊗[ℝ] 𝔱) :
    (sliceTangent (R.cartanSlice 𝔱)).toLinearMap.baseChange ℂ x =
      (R.cartanSliceEquiv 𝔱 x : 𝔤ₘ) := by
  have he : (sliceTangent (R.cartanSlice 𝔱)).toLinearMap.baseChange ℂ =
      (H).toSubmodule.subtype.comp (R.cartanSliceEquiv 𝔱).toLinearEquiv.toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro c y
    rw [LinearMap.baseChange_tmul, ContinuousLinearMap.coe_coe, R.sliceTangent_cartanSlice]
    rfl
  exact LinearMap.congr_fun he x

/-- Ambient and tangent complex adjoint actions agree under the chart equivalence. -/
theorem complexGroupAdjoint_apply_transport (g : G) (x : R.complexLieAlgebra) :
    complexGroupAdjoint I g (e𝔤 x) = e𝔤 (R.complexAdjoint g x) := by
  let e := (e𝔤).toLinearEquiv.toLinearMap
  have he : (complexGroupAdjoint I g).comp e =
      e.comp (R.complexAdjoint g).toLinearEquiv.toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro c y
    change complexGroupAdjoint I g (e𝔤 (c ⊗ₜ[ℝ] y)) =
      e𝔤 (R.complexAdjoint g (c ⊗ₜ[ℝ] y))
    rw [LieEnvelopingEquiv.complex_tmul, R.complexAdjoint_tmul, LieEnvelopingEquiv.complex_tmul,
      complexGroupAdjoint, LinearMap.baseChange_tmul, ContinuousLinearMap.coe_coe]
    exact congrArg (fun z : R.lieAlgebra => c ⊗ₜ[ℝ] z)
      (R.groupTangentConjugation_eq_adjoint g y)
  exact LinearMap.congr_fun he x

end Langlands.RealReductive.RealReductiveGroup
