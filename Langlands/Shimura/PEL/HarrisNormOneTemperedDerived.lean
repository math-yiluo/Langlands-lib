import Langlands.Shimura.PEL.HarrisNormOneTemperedComplexification
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.RingTheory.RootsOfUnity.Basic

/-! # The centre of the norm-one derived group -/

noncomputable section

open NumberField Algebra NormedSpace Langlands.LinearLieGroup
open scoped Classical Matrix.Norms.Operator TensorProduct commutatorElement

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.KottwitzReal

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → F →+* ℂ} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "G₁" => ↥(normOne D.rationalInvolution)
local notation "I" => E →+* ℝ
local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "𝔧" => normOneMatrixLie D C
local notation "r" => normOneMatrixRealization D C
private local instance : TopologicalSpace M :=
  (inferInstance : PseudoMetricSpace M).toUniformSpace.toTopologicalSpace

omit [IsScalarTower E F A] in
private theorem isTopologicalGroup_normOne : IsTopologicalGroup G₁ := by
  let := D.finite_rat
  infer_instance

local notation "P" => @Subgroup.connectedComponentOfOne G₁ _ _ (isTopologicalGroup_normOne D)
local notation "H" => (⁅P, P⁆ : Subgroup G₁)

attribute [local instance 100] LieRing.ofAssociativeRing

private def normOneExpCurve (X : 𝔧) (t : ℝ) : G₁ :=
  (normOneMatrixEquiv D C).symm ((normOneMatrixExp D C).expG (t • X))

private theorem normOneExpCurve_zero (X : 𝔧) : normOneExpCurve D C X 0 = 1 := by
  simp [normOneExpCurve, IsExpLieAlgebra.expG_zero]

private theorem normOneExpCurve_mem (X : 𝔧) (t : ℝ) : normOneExpCurve D C X t ∈ P := by
  have hc : Continuous (normOneExpCurve D C X) :=
    (normOneMatrixEquiv D C).symm.continuous.comp
      ((normOneMatrixExp D C).continuous_expG.comp (continuous_id.smul continuous_const))
  exact (isPreconnected_range hc).subset_connectedComponent
    ⟨0, normOneExpCurve_zero D C X⟩ ⟨t, rfl⟩

private theorem normOneExpCurve_matrix (X : 𝔧) (t : ℝ) :
    r (normOneExpCurve D C X t) = exp (t • (X : M)) := by
  change (((normOneMatrixEquiv D C) ((normOneMatrixEquiv D C).symm
    ((normOneMatrixExp D C).expG (t • X))) : Mˣ) : M) = _
  rw [ContinuousMulEquiv.apply_symm_apply, IsExpLieAlgebra.coe_expG]
  rfl

private theorem normOneExpCurve_inv (X : 𝔧) (t : ℝ) :
    (normOneExpCurve D C X t)⁻¹ = normOneExpCurve D C (-X) t := by
  rw [normOneExpCurve, normOneExpCurve, smul_neg, IsExpLieAlgebra.expG_neg, map_inv]

private theorem hasDerivAt_normOneExpCurve_matrix (X : 𝔧) :
    HasDerivAt (fun t => r (normOneExpCurve D C X t)) (X : M) 0 := by
  simpa only [normOneExpCurve_matrix, zero_smul, exp_zero, one_mul] using
    hasDerivAt_exp_smul_const (𝕂 := ℝ) (X : M) 0

private theorem hasDerivAt_normOneExpCurve_matrix_inv (X : 𝔧) :
    HasDerivAt (fun t => r ((normOneExpCurve D C X t)⁻¹)) (-(X : M)) 0 := by
  simpa only [normOneExpCurve_inv, Submodule.coe_neg] using
    hasDerivAt_normOneExpCurve_matrix D C (-X)

private theorem commute_of_hasDerivAt_commute {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    {f : ℝ → B} {f' z : B}
    (hd : HasDerivAt f f' 0) (hc : ∀ t, Commute z (f t)) :
    Commute z f' :=
  (hd.const_mul z).unique ((funext fun t => (hc t).eq) ▸ hd.mul_const z)

private theorem commute_matrix_lie_of_commute_derived (z : G₁)
    (hz : ∀ g ∈ H, Commute z g) (X Y : 𝔧) :
    Commute (r z) ⁅(X : M), (Y : M)⁆ := by
  have hdiff (g : G₁) (hg : g ∈ P) :
      Commute (r z) (r g * (Y : M) * r g⁻¹ - (Y : M)) := by
    let c := normOneExpCurve D C Y
    have hgg : r g * r g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have hd := (((hasDerivAt_normOneExpCurve_matrix D C Y).const_mul (r g)).mul_const
      (r g⁻¹)).mul (hasDerivAt_normOneExpCurve_matrix_inv D C Y)
    simp only [normOneExpCurve_zero, inv_one, map_one, mul_one, hgg, one_mul,
      ← sub_eq_add_neg] at hd
    apply commute_of_hasDerivAt_commute hd
    intro t
    change Commute (r z) (r g * r (c t) * r g⁻¹ * r (c t)⁻¹)
    have ht := (hz ⁅g, c t⁆ (Subgroup.commutator_mem_commutator hg
      (normOneExpCurve_mem D C Y t))).map r
    simpa only [commutatorElement_def, map_mul, c] using ht
  let c := normOneExpCurve D C X
  have hd := (((hasDerivAt_normOneExpCurve_matrix D C X).mul_const (Y : M)).mul
    (hasDerivAt_normOneExpCurve_matrix_inv D C X)).sub_const (Y : M)
  simp only [normOneExpCurve_zero, inv_one, map_one, one_mul, mul_one,
    mul_neg, ← sub_eq_add_neg] at hd
  exact commute_of_hasDerivAt_commute hd
    (fun t => hdiff (c t) (normOneExpCurve_mem D C X t))

private theorem normOneDerived_commute_complex_bracket (z : G₁)
    (hz : ∀ g ∈ H, Commute z g) (X Y : M) :
    Commute (r z) ⁅X, Y⁆ := by
  let f := normOneMatrixComplexification D C
  obtain ⟨U, rfl⟩ := f.surjective X
  obtain ⟨V, rfl⟩ := f.surjective Y
  have htmul (a : ℂ) (V : 𝔧) : f (a ⊗ₜ[ℝ] V) = a • (V : M) :=
    normOneMatrixComplexification_tmul D C a V
  induction U using TensorProduct.inductionOn with
  | add X X' hX hX' => simpa only [map_add, add_lie] using hX.add_right hX'
  | tmul a X =>
    induction V using TensorProduct.inductionOn with
    | add Y Y' hY hY' => simpa only [map_add, lie_add] using hY.add_right hY'
    | tmul b Y =>
      rw [htmul, htmul, smul_lie, lie_smul, smul_smul]
      exact (commute_matrix_lie_of_commute_derived D C z hz X Y).smul_right _

private theorem normOneDerived_scalar (z : G₁) (hz : ∀ g ∈ H, Commute z g) (v : I) :
    r z v ∈ Set.range (Matrix.scalar (Fin n)) := by
  apply Matrix.mem_range_scalar_of_commute_single
  intro i j hij
  let X : M := fun _ => Matrix.single i i 1
  let Y : M := fun _ => Matrix.single i j 1
  have hc := congrFun (normOneDerived_commute_complex_bracket D C z hz X Y).eq v
  have hXY : ⁅X, Y⁆ v = Matrix.single i j 1 := by
    change Matrix.single i i (1 : ℂ) * Matrix.single i j 1 -
      Matrix.single i j 1 * Matrix.single i i 1 = _
    rw [Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ hij.symm _,
      sub_zero, one_mul]
  change r z v * (⁅X, Y⁆ v) = (⁅X, Y⁆ v) * r z v at hc
  rw [hXY] at hc
  exact hc.symm

private theorem normOneDerived_det (z : H) (v : I) : (r z v).det = 1 := by
  have hz : (z : G₁) ∈ (commutator ↥P).map (P).subtype := by
    rw [Subgroup.map_subtype_commutator]
    exact z.property
  obtain ⟨x, hx, he⟩ := hz
  let det : G₁ →* ℂˣ :=
    (Units.map (Matrix.detMonoidHom.comp
      (Pi.evalMonoidHom (fun _ : I => Matrix (Fin n) (Fin n) ℂ) v))).comp (normOneMatrixUnit D C)
  have hdet : det (x : G₁) = 1 := Abelianization.commutator_subset_ker (det.comp (P).subtype) hx
  rw [← he]
  exact congrArg Units.val hdet

include C in
/-- The centre of the commutator subgroup of the identity component is finite. -/
theorem finite_center_normOneDerived : Finite ↥(Subgroup.center ↥H) := by
  have hr : Function.Injective (r : G₁ → M) := fun g h e =>
    (isClosedEmbedding_normOneMatrixUnit D C).injective (Units.ext e)
  let Z := ↥(Subgroup.center ↥H)
  let g (z : Z) : G₁ := z.val.val
  by_cases hn : n = 0
  · have : IsEmpty (Fin n) := hn ▸ inferInstanceAs (IsEmpty (Fin 0))
    have : Subsingleton M := inferInstance
    exact Finite.of_injective (fun z : Z => r (g z))
      (fun z w e => Subtype.ext (Subtype.ext (hr e)))
  have : NeZero n := ⟨hn⟩
  have hscalar (z : Z) (v : I) : r (g z) v ∈ Set.range (Matrix.scalar (Fin n)) := by
    apply normOneDerived_scalar D C
    intro x hx
    exact congrArg Subtype.val ((Subgroup.mem_center_iff.mp z.property ⟨x, hx⟩).symm)
  let a (z : Z) (v : I) : ℂ := Classical.choose (hscalar z v)
  have ha (z : Z) (v : I) : Matrix.scalar (Fin n) (a z v) = r (g z) v :=
    Classical.choose_spec (hscalar z v)
  have hp (z : Z) (v : I) : a z v ^ n = 1 := by
    have h := normOneDerived_det D C z.val v
    change (r (g z) v).det = 1 at h
    simpa only [← ha z v, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal,
      Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] using h
  apply Finite.of_injective (fun (z : Z) (v : I) => rootsOfUnity.mkOfPowEq (a z v) (hp z v))
  intro z w e
  apply Subtype.ext
  apply Subtype.ext
  apply hr
  funext v
  have h := congrArg (fun (u : rootsOfUnity n ℂ) => (u.val : ℂ)) (congrFun e v)
  change a z v = a w v at h
  rw [← ha z v, ← ha w v, h]

end Langlands.Shimura.KottwitzReal
