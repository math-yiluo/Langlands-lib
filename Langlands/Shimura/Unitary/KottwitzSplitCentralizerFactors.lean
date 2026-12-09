import Langlands.Shimura.Unitary.KottwitzSplitCentralizerHaarComparison
import Langlands.HarmonicAnalysis.UnitConjugation.SelfDualPiStatement
import Langlands.HarmonicAnalysis.UnitConjugation.UnitHaarTransport
import Langlands.HarmonicAnalysis.UnitConjugation.ReducedTraceUnitHaar

/-! # The centralizer algebra of a split chart as a product over the upper places -/

noncomputable section

open NumberField IsDedekindDomain Topology
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.BaseChange
open TraceFormula

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]

section OrthogonalSum

open Langlands.HarmonicAnalysis.UnitConjugation

variable {F : Type*} [Field F]

/-- The factors of a nondegenerate orthogonal sum over a finite product are nondegenerate. -/
theorem nondegenerate_of_piBilinForm {ι : Type*} [Fintype ι] [DecidableEq ι] {C : ι → Type*}
    [∀ i, AddCommGroup (C i)] [∀ i, Module F (C i)] {B : ∀ i, LinearMap.BilinForm F (C i)}
    (hB : ∀ i, (B i).IsSymm) (h : (piBilinForm B).Nondegenerate) (i : ι) :
    (B i).Nondegenerate := by
  refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft (hB i).isRefl).2 fun a ha => ?_
  have h0 := h.1 (Pi.single i a) fun v => by
    rw [piBilinForm_apply, Finset.sum_eq_single i (fun j _ hj => by
      rw [Pi.single_eq_of_ne hj, LinearMap.map_zero₂]) (fun hi => absurd (Finset.mem_univ i) hi),
      Pi.single_eq_same]
    exact ha (v i)
  simpa using congrFun h0 i

/-- The factors of a nondegenerate orthogonal sum over a binary product are nondegenerate. -/
theorem nondegenerate_of_prodBilinForm {V W : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] {B₁ : LinearMap.BilinForm F V} {B₂ : LinearMap.BilinForm F W}
    (hB₁ : B₁.IsSymm) (hB₂ : B₂.IsSymm) (h : (prodBilinForm B₁ B₂).Nondegenerate) :
    B₁.Nondegenerate ∧ B₂.Nondegenerate := by
  refine ⟨(LinearMap.IsRefl.nondegenerate_iff_separatingLeft hB₁.isRefl).2 fun a ha => ?_,
    (LinearMap.IsRefl.nondegenerate_iff_separatingLeft hB₂.isRefl).2 fun b hb => ?_⟩
  · have h0 := h.1 (a, 0) fun v => by
      rw [prodBilinForm_apply, LinearMap.map_zero₂, add_zero]
      exact ha v.1
    exact congrArg Prod.fst h0
  · have h0 := h.1 (0, b) fun v => by
      rw [prodBilinForm_apply, LinearMap.map_zero₂, zero_add]
      exact hb v.2
    exact congrArg Prod.snd h0

/-- An orthogonal sum of symmetric forms is symmetric. -/
theorem piBilinForm_isSymm {ι : Type*} [Fintype ι] {C : ι → Type*}
    [∀ i, AddCommGroup (C i)] [∀ i, Module F (C i)] {B : ∀ i, LinearMap.BilinForm F (C i)}
    (hB : ∀ i, (B i).IsSymm) : (piBilinForm B).IsSymm :=
  ⟨fun v v' => by
    rw [piBilinForm_apply, piBilinForm_apply]
    exact Finset.sum_congr rfl fun i _ => (hB i).eq (v i) (v' i)⟩

/-- An orthogonal sum of two symmetric forms is symmetric. -/
theorem prodBilinForm_isSymm {V W : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] {B₁ : LinearMap.BilinForm F V} {B₂ : LinearMap.BilinForm F W}
    (hB₁ : B₁.IsSymm) (hB₂ : B₂.IsSymm) : (prodBilinForm B₁ B₂).IsSymm :=
  ⟨fun v v' => by rw [prodBilinForm_apply, prodBilinForm_apply, hB₁.eq, hB₂.eq]⟩

/-- A form isometric to a nondegenerate form is nondegenerate. -/
theorem nondegenerate_of_isometry {V W : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] {B : LinearMap.BilinForm F V} {B' : LinearMap.BilinForm F W}
    (hB : B.IsSymm) (hB' : B'.IsSymm) (hnd : B.Nondegenerate) (e : V ≃ₗ[F] W)
    (he : ∀ x y, B' (e x) (e y) = B x y) : B'.Nondegenerate := by
  refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft hB'.isRefl).2 fun x hx => ?_
  obtain ⟨x, rfl⟩ := e.surjective x
  have : x = 0 := ((LinearMap.IsRefl.nondegenerate_iff_separatingLeft hB.isRefl).1 hnd) x
    fun y => by rw [← he]; exact hx (e y)
  rw [this, map_zero]

end OrthogonalSum

section UnitHaar

open MeasureTheory Langlands.HarmonicAnalysis Langlands.HarmonicAnalysis.UnitConjugation

/-- **Unit Haar measures are Haar.** For a finite-dimensional algebra over a nonarchimedean
local field with its module topology, `unitHaarOfAdditive` of an additive Haar measure is a
Haar measure on the unit group (`unitHaarDensity`). -/
theorem isHaarMeasure_unitHaarOfAdditive {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {C : Type*} [Ring C] [Algebra F C]
    [FiniteDimensional F C] [TopologicalSpace C] [IsModuleTopology F C] [MeasurableSpace C]
    [BorelSpace C] [MeasurableSpace Cˣ] [BorelSpace Cˣ] (μ : Measure C) [μ.IsAddHaarMeasure] :
    letI := IsModuleTopology.isTopologicalRing F C
    letI := locallyCompactSpace_of_finiteDimensional F C
    (unitHaarOfAdditive C μ).IsHaarMeasure := by
  let := IsModuleTopology.isTopologicalRing F C
  let := locallyCompactSpace_of_finiteDimensional F C
  let : IsFiniteDimensionalOverLocalField F C := ⟨inferInstance, inferInstance⟩
  let := LocalFieldTopology.totallyDisconnectedSpace F
  let : TotallyDisconnectedSpace C :=
    (finiteDimensionalCoordinates F C).toHomeomorph.symm.totallyDisconnectedSpace
  let hval := Langlands.BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := C)
  let : TotallyDisconnectedSpace Cˣ := hval.isEmbedding.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  obtain ⟨w, _, hw, hwHaar⟩ := unitHaarDensity hval μ
  unfold unitHaarOfAdditive
  rw [show (fun g : Cˣ => (w g : ENNReal)) =
    (fun g : Cˣ => ((distribHaarChar C g : NNReal) : ENNReal)⁻¹) from funext hw] at hwHaar
  exact hwHaar

end UnitHaar

section Ordinary

variable (c : UnramifiedChart σ (rationalPrimePlace p) n) (h : IsSplitAbovePrime E K p)

/-- The matrix coordinate of a point at an upper place. -/
abbrev upperCoordinate (x : LocalPoints σ (rationalPrimePlace p)) (w : UpperPlace E K p) :
    Matrix (Fin n) (Fin n) (w.1.1.adicCompletion K) :=
  (chartSplitting c h).projection (x.1.1 : BaseField p ⊗[ℚ] A) w

theorem chartUnitsEquiv_val_fst (x : LocalPoints σ (rationalPrimePlace p)) (w : UpperPlace E K p) :
    ((chartUnitsEquiv c h x : (UpperMatrices E K n p × BaseField p)ˣ) :
      UpperMatrices E K n p × BaseField p).1 w = upperCoordinate c h x w := by
  rw [chartUnitsEquiv_val]

/-- Membership in the centralizer algebra is commutation with every upper coordinate. -/
theorem mem_chartCentralizerAlgebra_iff (x : LocalPoints σ (rationalPrimePlace p))
    (y : UpperMatrices E K n p × BaseField p) :
    y ∈ chartCentralizerAlgebra c h x ↔ ∀ w, Commute (upperCoordinate c h x w) (y.1 w) := by
  rw [Subalgebra.mem_centralizer_iff]
  constructor
  · intro hy w
    have h1 := congrFun (congrArg Prod.fst (hy _ (Set.mem_singleton _))) w
    rw [Prod.fst_mul, Prod.fst_mul, Pi.mul_apply, Pi.mul_apply, chartUnitsEquiv_val_fst] at h1
    exact h1
  · intro hy z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    refine Prod.ext (funext fun w => ?_) (mul_comm _ _)
    rw [Prod.fst_mul, Prod.fst_mul, Pi.mul_apply, Pi.mul_apply, chartUnitsEquiv_val_fst]
    exact (hy w).eq

/-- The commutant of the matrix coordinate of `x` at an upper place, as a `ℚ_p`-algebra. -/
abbrev upperCommutant (x : LocalPoints σ (rationalPrimePlace p)) (w : UpperPlace E K p) :
    Subalgebra (BaseField p) (Matrix (Fin n) (Fin n) (w.1.1.adicCompletion K)) :=
  Subalgebra.centralizer (BaseField p) {upperCoordinate c h x w}

theorem mem_upperCommutant_iff (x : LocalPoints σ (rationalPrimePlace p)) (w : UpperPlace E K p)
    (Y : Matrix (Fin n) (Fin n) (w.1.1.adicCompletion K)) :
    Y ∈ upperCommutant c h x w ↔ Commute (upperCoordinate c h x w) Y := by
  rw [Subalgebra.mem_centralizer_iff]
  constructor
  · intro hY
    exact hY _ (Set.mem_singleton _)
  · intro hY z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    exact hY.eq

/-- **The centralizer algebra as a product.** `C_x` is the product of the commutants of the
upper coordinates of `x` and of `ℚ_p`. -/
def chartCentralizerProdEquiv (x : LocalPoints σ (rationalPrimePlace p)) :
    chartCentralizerAlgebra c h x ≃ₐ[BaseField p]
      (∀ w : UpperPlace E K p, upperCommutant c h x w) × BaseField p where
  toFun v := (fun w => ⟨(v : UpperMatrices E K n p × BaseField p).1 w,
      (mem_upperCommutant_iff c h x w _).2 ((mem_chartCentralizerAlgebra_iff c h x _).1 v.2 w)⟩,
    (v : UpperMatrices E K n p × BaseField p).2)
  invFun y := ⟨(fun w => (y.1 w : Matrix (Fin n) (Fin n) (w.1.1.adicCompletion K)), y.2),
    (mem_chartCentralizerAlgebra_iff c h x _).2 fun w =>
      (mem_upperCommutant_iff c h x w _).1 (y.1 w).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem chartCentralizerProdEquiv_apply_fst (x : LocalPoints σ (rationalPrimePlace p))
    (v : chartCentralizerAlgebra c h x) (w : UpperPlace E K p) :
    ((chartCentralizerProdEquiv c h x v).1 w : Matrix (Fin n) (Fin n) (w.1.1.adicCompletion K)) =
      (v : UpperMatrices E K n p × BaseField p).1 w :=
  rfl

theorem chartCentralizerProdEquiv_apply_snd (x : LocalPoints σ (rationalPrimePlace p))
    (v : chartCentralizerAlgebra c h x) :
    (chartCentralizerProdEquiv c h x v).2 = (v : UpperMatrices E K n p × BaseField p).2 :=
  rfl

variable (E K n p) in
/-- The `ℚ_p`-valued trace form `(X, Y) ↦ Tr_{K_w/ℚ_p}(tr(X Y))` on `M_n(K_w)`. -/
def upperTraceForm (w : UpperPlace E K p) :
    LinearMap.BilinForm (BaseField p) (Matrix (Fin n) (Fin n) (w.1.1.adicCompletion K)) :=
  LinearMap.mk₂ (BaseField p)
    (fun X Y => Algebra.trace (BaseField p) (w.1.1.adicCompletion K) (Matrix.trace (X * Y)))
    (fun X₁ X₂ Y => by rw [add_mul, Matrix.trace_add, map_add])
    (fun s X Y => by rw [smul_mul_assoc, Matrix.trace_smul, map_smul])
    (fun X Y₁ Y₂ => by rw [mul_add, Matrix.trace_add, map_add])
    (fun s X Y => by rw [mul_smul_comm, Matrix.trace_smul, map_smul])

theorem upperTraceForm_apply (w : UpperPlace E K p)
    (X Y : Matrix (Fin n) (Fin n) (w.1.1.adicCompletion K)) :
    upperTraceForm E K n p w X Y =
      Algebra.trace (BaseField p) (w.1.1.adicCompletion K) (Matrix.trace (X * Y)) :=
  rfl

/-- The trace form restricted to the commutant of the upper coordinate. -/
def upperCommutantTraceForm (x : LocalPoints σ (rationalPrimePlace p)) (w : UpperPlace E K p) :
    LinearMap.BilinForm (BaseField p) (upperCommutant c h x w) :=
  (upperTraceForm E K n p w).compl₁₂ (upperCommutant c h x w).val.toLinearMap
    (upperCommutant c h x w).val.toLinearMap

variable (p) in
/-- The product form `(t, t') ↦ t t'` on `ℚ_p`. -/
def baseFieldMulForm : LinearMap.BilinForm (BaseField p) (BaseField p) :=
  LinearMap.mul (BaseField p) (BaseField p)

theorem upperCommutantTraceForm_isSymm (x : LocalPoints σ (rationalPrimePlace p))
    (w : UpperPlace E K p) : (upperCommutantTraceForm c h x w).IsSymm :=
  ⟨fun X Y => by
    change upperTraceForm E K n p w X Y = upperTraceForm E K n p w Y X
    rw [upperTraceForm_apply, upperTraceForm_apply, Matrix.trace_mul_comm]⟩

theorem baseFieldMulForm_isSymm : (baseFieldMulForm p).IsSymm :=
  ⟨fun s t => mul_comm s t⟩

/-- **The trace form on `C_x` is the orthogonal sum of the factor forms.** -/
theorem chartCentralizerTraceForm_eq_sum (x : LocalPoints σ (rationalPrimePlace p))
    (v v' : chartCentralizerAlgebra c h x) :
    chartCentralizerTraceForm c h x v v' =
      ∑ w, upperCommutantTraceForm c h x w ((chartCentralizerProdEquiv c h x v).1 w)
          ((chartCentralizerProdEquiv c h x v').1 w) +
        baseFieldMulForm p (chartCentralizerProdEquiv c h x v).2
          (chartCentralizerProdEquiv c h x v').2 :=
  chartBaseTraceForm_apply _ _

end Ordinary

section OrdinaryMeasures

open MeasureTheory Langlands.HarmonicAnalysis Langlands.HarmonicAnalysis.UnitConjugation

variable (c : UnramifiedChart σ (rationalPrimePlace p) n) (h : IsSplitAbovePrime E K p)

/-- The unit group of `C_x` as the product of the unit groups of the factors. -/
def chartCentralizerUnitsProdEquiv (x : LocalPoints σ (rationalPrimePlace p)) :
    (chartCentralizerAlgebra c h x)ˣ ≃*
      (∀ w : UpperPlace E K p, (upperCommutant c h x w)ˣ) × (BaseField p)ˣ :=
  (Units.mapEquiv (chartCentralizerProdEquiv c h x).toMulEquiv).trans
    (MulEquiv.prodUnits.trans (MulEquiv.prodCongr MulEquiv.piUnits (MulEquiv.refl _)))

/-- The commutant of an upper coordinate has the `ℚ_p`-module topology. -/
theorem isModuleTopology_upperCommutant (x : LocalPoints σ (rationalPrimePlace p))
    (w : UpperPlace E K p) : IsModuleTopology (BaseField p) (upperCommutant c h x w) := by
  have : IsModuleTopology (BaseField p) (w.1.1.adicCompletion K) :=
    Langlands.BaseChange.isModuleTopology_adicCompletion w.1
  have : IsModuleTopology (BaseField p) (Matrix (Fin n) (Fin n) (w.1.1.adicCompletion K)) :=
    inferInstanceAs (IsModuleTopology (BaseField p) (Fin n → Fin n → w.1.1.adicCompletion K))
  exact Langlands.HarmonicAnalysis.UnitConjugation.isModuleTopology_submodule
    (Subalgebra.toSubmodule (upperCommutant c h x w))

variable [Module.Finite ℚ A]

attribute [local instance] baseField_properSpace

set_option maxHeartbeats 1000000 in
/-- **The self-dual unit measure of `C_x` as a product.** Assuming the product formulas
`SelfDualPiStatement`, the unit Haar measure of the self-dual measure of the trace form on
`C_x` is carried by `chartCentralizerUnitsProdEquiv` to the product of the unit Haar measures
of the self-dual measures of the factor forms. -/
theorem map_unitHaar_chartCentralizerUnitsProdEquiv (hPi : SelfDualPiStatement.{0, v, v, 0})
    (ψ : UnitaryAdditiveCharacter (BaseField p)) (x : LocalPoints σ (rationalPrimePlace p))
    (hnd : (chartCentralizerTraceForm c h x).Nondegenerate)
    [MeasurableSpace (chartCentralizerAlgebra c h x)] [BorelSpace (chartCentralizerAlgebra c h x)]
    [MeasurableSpace (chartCentralizerAlgebra c h x)ˣ]
    [BorelSpace (chartCentralizerAlgebra c h x)ˣ]
    [∀ w, MeasurableSpace (upperCommutant c h x w)] [∀ w, BorelSpace (upperCommutant c h x w)]
    [∀ w, MeasurableSpace (upperCommutant c h x w)ˣ]
    [∀ w, BorelSpace (upperCommutant c h x w)ˣ]
    [MeasurableSpace (BaseField p)] [BorelSpace (BaseField p)]
    [MeasurableSpace (BaseField p)ˣ] [BorelSpace (BaseField p)ˣ] :
    letI : ∀ w, IsTopologicalRing (upperCommutant c h x w) := fun w =>
      inferInstanceAs (IsTopologicalRing (upperCommutant c h x w).toSubring)
    letI : ∀ w, LocallyCompactSpace (upperCommutant c h x w) := fun w =>
      have := isModuleTopology_upperCommutant c h x w
      have := baseField_locallyCompactSpace p
      (locallyCompact_t2_of_isModuleTopology (BaseField p) (upperCommutant c h x w)).1
    letI : LocallyCompactSpace (BaseField p) := baseField_locallyCompactSpace p
    (unitHaarOfAdditive (chartCentralizerAlgebra c h x)
        (pairingSelfDualMeasure ψ (chartCentralizerTraceForm c h x))).map
          (chartCentralizerUnitsProdEquiv c h x) =
      (Measure.pi fun w => unitHaarOfAdditive (upperCommutant c h x w)
          (pairingSelfDualMeasure ψ (upperCommutantTraceForm c h x w))).prod
        (unitHaarOfAdditive (BaseField p) (pairingSelfDualMeasure ψ (baseFieldMulForm p))) := by
  classical
  let := Global.FiniteCompletion.valuativeRel (rationalPrimePlace p)
  have := Global.FiniteCompletion.isNonarchimedeanLocalField (rationalPrimePlace p)
  have := isModuleTopology_chartCentralizerAlgebra c h x
  have := isModuleTopology_upperCommutant c h x
  have : ∀ w, FiniteDimensional (BaseField p) (upperCommutant c h x w) := fun w =>
    FiniteDimensional.finiteDimensional_submodule (Subalgebra.toSubmodule (upperCommutant c h x w))
  have : FiniteDimensional (BaseField p) (chartCentralizerAlgebra c h x) :=
    FiniteDimensional.finiteDimensional_submodule
      (Subalgebra.toSubmodule (chartCentralizerAlgebra c h x))
  let P := (∀ w : UpperPlace E K p, upperCommutant c h x w) × BaseField p
  let : MeasurableSpace (∀ w : UpperPlace E K p, upperCommutant c h x w)ˣ := borel _
  have : BorelSpace (∀ w : UpperPlace E K p, upperCommutant c h x w)ˣ := ⟨rfl⟩
  let : MeasurableSpace Pˣ := borel _
  have : BorelSpace Pˣ := ⟨rfl⟩
  have : ∀ w, IsFiniteDimensionalOverLocalField (BaseField p) (upperCommutant c h x w) :=
    fun w => ⟨inferInstance, inferInstance⟩
  have : IsFiniteDimensionalOverLocalField (BaseField p) (BaseField p) :=
    ⟨inferInstance, inferInstance⟩
  have : ∀ w, SecondCountableTopology (upperCommutant c h x w) := fun w =>
    IsFiniteDimensionalOverLocalField.secondCountableTopology
  have : SecondCountableTopology (BaseField p) :=
    IsFiniteDimensionalOverLocalField.secondCountableTopology
  have : ∀ w, IsTopologicalRing (upperCommutant c h x w) := fun w =>
    IsModuleTopology.isTopologicalRing (BaseField p) _
  have : ∀ w, IsTopologicalAddGroup (upperCommutant c h x w) := fun w =>
    IsModuleTopology.isTopologicalAddGroup (BaseField p) _
  have : ∀ w, LocallyCompactSpace (upperCommutant c h x w) := fun w =>
    locallyCompactSpace_of_finiteDimensional (BaseField p) _
  have : IsFiniteDimensionalOverLocalField (BaseField p)
      (∀ w : UpperPlace E K p, upperCommutant c h x w) := ⟨inferInstance, inferInstance⟩
  have : IsFiniteDimensionalOverLocalField (BaseField p) P := ⟨inferInstance, inferInstance⟩
  -- the trace form transported to the product
  let B' : LinearMap.BilinForm (BaseField p) P :=
    prodBilinForm (piBilinForm (upperCommutantTraceForm c h x)) (baseFieldMulForm p)
  let eL : chartCentralizerAlgebra c h x ≃ₗ[BaseField p] P :=
    (chartCentralizerProdEquiv c h x).toLinearEquiv
  have he : ∀ v v', B' (eL v) (eL v') = chartCentralizerTraceForm c h x v v' := fun v v' => by
    rw [prodBilinForm_apply, piBilinForm_apply]
    exact (chartCentralizerTraceForm_eq_sum c h x v v').symm
  have hsx := chartCentralizerTraceForm_isSymm c h x
  have hsd := map_pairingSelfDualMeasure_of_isometry ψ _ B' hsx hnd eL he
  have hsw := upperCommutantTraceForm_isSymm c h x
  have hsm := baseFieldMulForm_isSymm (p := p)
  have hspi := piBilinForm_isSymm hsw
  have hnd' : B'.Nondegenerate :=
    nondegenerate_of_isometry hsx (prodBilinForm_isSymm hspi hsm) hnd eL he
  obtain ⟨hndpi, hndm⟩ := nondegenerate_of_prodBilinForm hspi hsm hnd'
  have hndw := nondegenerate_of_piBilinForm hsw hndpi
  -- Haar and σ-finiteness of the factor measures
  have : ∀ w, (pairingSelfDualMeasure ψ (upperCommutantTraceForm c h x w)).IsAddHaarMeasure :=
    fun w => isAddHaarMeasure_selfDualMeasure
      (isSelfDualBicharacter_pairingCharacter ψ (hsw w) (hndw w))
  have : (pairingSelfDualMeasure ψ (baseFieldMulForm p)).IsAddHaarMeasure :=
    isAddHaarMeasure_selfDualMeasure (isSelfDualBicharacter_pairingCharacter ψ hsm hndm)
  have : (pairingSelfDualMeasure ψ (piBilinForm (upperCommutantTraceForm c h x))).IsAddHaarMeasure :=
    isAddHaarMeasure_selfDualMeasure (isSelfDualBicharacter_pairingCharacter ψ hspi hndpi)
  have : ∀ w, (unitHaarOfAdditive (upperCommutant c h x w)
      (pairingSelfDualMeasure ψ (upperCommutantTraceForm c h x w))).IsHaarMeasure := fun w =>
    isHaarMeasure_unitHaarOfAdditive (F := BaseField p) _
  have : (unitHaarOfAdditive (BaseField p)
      (pairingSelfDualMeasure ψ (baseFieldMulForm p))).IsHaarMeasure :=
    isHaarMeasure_unitHaarOfAdditive (F := BaseField p) _
  obtain ⟨hpi, hbin⟩ := hPi (BaseField p)
  obtain ⟨hp1, hp2⟩ := hpi (UpperPlace E K p) (fun w => upperCommutant c h x w)
  obtain ⟨hb1, hb2⟩ := hbin (∀ w : UpperPlace E K p, upperCommutant c h x w) (BaseField p)
  have h1 := hb1 ψ (piBilinForm (upperCommutantTraceForm c h x)) (baseFieldMulForm p) hspi hsm
    hndpi hndm
  have h2 := hp1 ψ (upperCommutantTraceForm c h x) hsw hndw
  -- units
  have hvalw := fun w => Langlands.BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal
    (F := BaseField p) (A := upperCommutant c h x w)
  have hvalm := Langlands.BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal
    (F := BaseField p) (A := BaseField p)
  have hvalpi := Langlands.BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal
    (F := BaseField p) (A := ∀ w : UpperPlace E K p, upperCommutant c h x w)
  have hvalP := Langlands.BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal
    (F := BaseField p) (A := P)
  have hvalx := Langlands.BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal
    (F := BaseField p) (A := chartCentralizerAlgebra c h x)
  have : ∀ w, SecondCountableTopology (upperCommutant c h x w)ˣ := fun w =>
    (hvalw w).isEmbedding.secondCountableTopology
  have : SecondCountableTopology (BaseField p)ˣ := hvalm.isEmbedding.secondCountableTopology
  have : SecondCountableTopology (∀ w : UpperPlace E K p, upperCommutant c h x w)ˣ :=
    hvalpi.isEmbedding.secondCountableTopology
  have : ∀ w, LocallyCompactSpace (upperCommutant c h x w)ˣ := fun w =>
    (hvalw w).locallyCompactSpace
  have : LocallyCompactSpace (BaseField p)ˣ := hvalm.locallyCompactSpace
  have : ∀ w, SigmaFinite (unitHaarOfAdditive (upperCommutant c h x w)
      (pairingSelfDualMeasure ψ (upperCommutantTraceForm c h x w))) := fun w => inferInstance
  have : SigmaFinite (unitHaarOfAdditive (BaseField p)
      (pairingSelfDualMeasure ψ (baseFieldMulForm p))) := inferInstance
  have h3 := hb2 (Measure.pi fun w => pairingSelfDualMeasure ψ (upperCommutantTraceForm c h x w))
    (pairingSelfDualMeasure ψ (baseFieldMulForm p))
  have h4 := hp2 (fun w => pairingSelfDualMeasure ψ (upperCommutantTraceForm c h x w))
  -- transport along the algebra isomorphism
  have hcont : Continuous (chartCentralizerProdEquiv c h x) :=
    IsModuleTopology.continuous_of_linearMap eL.toLinearMap
  have hcont' : Continuous (chartCentralizerProdEquiv c h x).symm :=
    IsModuleTopology.continuous_of_linearMap eL.symm.toLinearMap
  have h5 := map_unitHaarOfAdditive_ringEquiv (chartCentralizerProdEquiv c h x).toRingEquiv
    hcont hcont' hvalx hvalP (pairingSelfDualMeasure ψ (chartCentralizerTraceForm c h x))
  have hsd' : (pairingSelfDualMeasure ψ (chartCentralizerTraceForm c h x)).map
      (chartCentralizerProdEquiv c h x).toRingEquiv = pairingSelfDualMeasure ψ B' := hsd
  rw [hsd', h1, h2] at h5
  have hm1 : Measurable (Units.map (chartCentralizerProdEquiv c h x).toRingEquiv.toMonoidHom :
      (chartCentralizerAlgebra c h x)ˣ → Pˣ) :=
    (unitsHomeomorphOfRingEquiv _ hcont hcont').continuous.measurable
  have hm2 : Measurable (MulEquiv.prodUnits :
      Pˣ → (∀ w : UpperPlace E K p, upperCommutant c h x w)ˣ × (BaseField p)ˣ) :=
    Homeomorph.prodUnits.continuous.measurable
  have hm4 : Measurable (MulEquiv.piUnits :
      (∀ w : UpperPlace E K p, upperCommutant c h x w)ˣ → ∀ w, (upperCommutant c h x w)ˣ) :=
    ContinuousMulEquiv.piUnits.continuous.measurable
  have hm3 : Measurable (Prod.map MulEquiv.piUnits id :
      (∀ w : UpperPlace E K p, upperCommutant c h x w)ˣ × (BaseField p)ˣ →
        (∀ w, (upperCommutant c h x w)ˣ) × (BaseField p)ˣ) :=
    hm4.prodMap measurable_id
  have hcomp : (chartCentralizerUnitsProdEquiv c h x : (chartCentralizerAlgebra c h x)ˣ →
      (∀ w, (upperCommutant c h x w)ˣ) × (BaseField p)ˣ) =
      Prod.map MulEquiv.piUnits id ∘ MulEquiv.prodUnits ∘
        Units.map (chartCentralizerProdEquiv c h x).toRingEquiv.toMonoidHom := rfl
  rw [hcomp, ← Measure.map_map hm3 (hm2.comp hm1), ← Measure.map_map hm2 hm1, h5, h3,
    ← Measure.map_prod_map _ _ hm4 measurable_id, h4, Measure.map_id]

end OrdinaryMeasures

section Twisted

open Classical

variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ}

local instance padicFieldCharZeroF (F : PadicField.{uU} p) : CharZero F.Carrier :=
  Algebra.charZero_of_charZero (Padic p) F.Carrier

local instance extensionAlgebraInstF (D : TestDatum.{u, v, w, uU} c θ nfun j) :
    Algebra (BaseField p) D.extension.field.Carrier :=
  D.extensionAlgebra

local instance extensionScalarTowerInstF (D : TestDatum.{u, v, w, uU} c θ nfun j) :
    IsScalarTower ℚ (BaseField p) D.extension.field.Carrier :=
  D.extensionScalarTower

variable (D : TestDatum.{u, v, w, uU} c θ nfun j) (h : IsSplitAbovePrime E K p)

local notation "L" => D.extension.field.Carrier
local notation "QL" => UpperExtensionMatrices E K n p D.extension.field.Carrier

/-- The entrywise Frobenius on `M_n(K_w ⊗ L)`. -/
abbrev upperFrobenius (w : UpperPlace E K p) :
    Matrix (Fin n) (Fin n) (w.1.1.adicCompletion K ⊗[BaseField p] L) ≃ₐ[BaseField p]
      Matrix (Fin n) (Fin n) (w.1.1.adicCompletion K ⊗[BaseField p] L) :=
  ((factorFrobenius D w.1).restrictScalars (BaseField p)).mapMatrix

/-- The matrix coordinate of a point of `G(L)` at an upper place. -/
abbrev upperExtensionCoordinate (δ : D.ExtensionPoints) (w : UpperPlace E K p) :
    Matrix (Fin n) (Fin n) (w.1.1.adicCompletion K ⊗[BaseField p] L) :=
  ((extensionChartUnitsEquiv D h δ : (QL × L)ˣ) : QL × L).1 w

/-- The multiplier of a point of `G(L)`. -/
abbrev multiplierExtensionCoordinate (δ : D.ExtensionPoints) : L :=
  ((extensionChartUnitsEquiv D h δ : (QL × L)ˣ) : QL × L).2

/-- The twisted commutant `{Y | δ_w Φ(Y) = Y δ_w}` of the upper coordinate of `δ`. -/
abbrev upperTwistedCommutant (δ : D.ExtensionPoints) (w : UpperPlace E K p) :
    Subalgebra (BaseField p) (Matrix (Fin n) (Fin n) (w.1.1.adicCompletion K ⊗[BaseField p] L)) :=
  twistedCentralizerSubalgebra (upperFrobenius D w) (upperExtensionCoordinate D h δ w)

/-- The twisted commutant `{t | ν φ(t) = t ν}` of the multiplier of `δ`. -/
abbrev multiplierTwistedAlgebra (δ : D.ExtensionPoints) : Subalgebra (BaseField p) L :=
  twistedCentralizerSubalgebra D.extensionFrobeniusEquiv (multiplierExtensionCoordinate D h δ)

/-- Membership in the twisted centralizer algebra is membership of each component. -/
theorem mem_twistedChartCentralizerAlgebra_iff (δ : D.ExtensionPoints) (y : QL × L) :
    y ∈ twistedChartCentralizerAlgebra D h δ ↔
      (∀ w, y.1 w ∈ upperTwistedCommutant D h δ w) ∧ y.2 ∈ multiplierTwistedAlgebra D h δ := by
  rw [mem_twistedCentralizerSubalgebra]
  constructor
  · intro hy
    exact ⟨fun w => congrFun (congrArg Prod.fst hy) w, congrArg Prod.snd hy⟩
  · rintro ⟨h1, h2⟩
    exact Prod.ext (funext fun w => h1 w) h2

/-- **The twisted centralizer algebra as a product.** -/
def twistedChartCentralizerProdEquiv (δ : D.ExtensionPoints) :
    twistedChartCentralizerAlgebra D h δ ≃ₐ[BaseField p]
      (∀ w : UpperPlace E K p, upperTwistedCommutant D h δ w) × multiplierTwistedAlgebra D h δ where
  toFun v := (fun w => ⟨(v : QL × L).1 w, ((mem_twistedChartCentralizerAlgebra_iff D h δ _).1 v.2).1 w⟩,
    ⟨(v : QL × L).2, ((mem_twistedChartCentralizerAlgebra_iff D h δ _).1 v.2).2⟩)
  invFun y := ⟨(fun w => (y.1 w : Matrix (Fin n) (Fin n) (w.1.1.adicCompletion K ⊗[BaseField p] L)),
      (y.2 : L)),
    (mem_twistedChartCentralizerAlgebra_iff D h δ _).2 ⟨fun w => (y.1 w).2, y.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The inclusion of the twisted commutant at `w` into the twisted centralizer algebra. -/
def upperTwistedInclusion (δ : D.ExtensionPoints) (w : UpperPlace E K p) :
    upperTwistedCommutant D h δ w →ₗ[BaseField p] twistedChartCentralizerAlgebra D h δ where
  toFun Y := ⟨(Pi.single w (Y : Matrix (Fin n) (Fin n) (w.1.1.adicCompletion K ⊗[BaseField p] L)),
      0), (mem_twistedChartCentralizerAlgebra_iff D h δ _).2 ⟨fun w' => by
        dsimp only
        by_cases hw : w' = w
        · subst hw
          rw [Pi.single_eq_same]
          exact Y.2
        · rw [Pi.single_eq_of_ne hw]
          exact zero_mem _, zero_mem _⟩⟩
  map_add' Y Y' := by
    apply Subtype.ext
    refine Prod.ext ?_ (add_zero 0).symm
    exact Pi.single_add (f := fun w : UpperPlace E K p =>
      Matrix (Fin n) (Fin n) (w.1.1.adicCompletion K ⊗[BaseField p] L)) w _ _
  map_smul' s Y := by
    apply Subtype.ext
    refine Prod.ext (funext fun w' => ?_) (smul_zero s).symm
    by_cases hw : w' = w
    · subst hw
      exact (Pi.single_eq_same (M := fun w : UpperPlace E K p =>
        Matrix (Fin n) (Fin n) (w.1.1.adicCompletion K ⊗[BaseField p] L)) w' _).trans
          (congrArg (s • ·) (Pi.single_eq_same (M := fun w : UpperPlace E K p =>
            Matrix (Fin n) (Fin n) (w.1.1.adicCompletion K ⊗[BaseField p] L)) w' _)).symm
    · exact (Pi.single_eq_of_ne (M := fun w : UpperPlace E K p =>
        Matrix (Fin n) (Fin n) (w.1.1.adicCompletion K ⊗[BaseField p] L)) hw _).trans
          ((congrArg (s • ·) (Pi.single_eq_of_ne (M := fun w : UpperPlace E K p =>
            Matrix (Fin n) (Fin n) (w.1.1.adicCompletion K ⊗[BaseField p] L)) hw _)).trans
              (smul_zero s)).symm

/-- The inclusion of the multiplier part into the twisted centralizer algebra. -/
def multiplierTwistedInclusion (δ : D.ExtensionPoints) :
    multiplierTwistedAlgebra D h δ →ₗ[BaseField p] twistedChartCentralizerAlgebra D h δ where
  toFun t := ⟨(0, (t : L)), (mem_twistedChartCentralizerAlgebra_iff D h δ _).2
    ⟨fun _ => zero_mem _, t.2⟩⟩
  map_add' t t' := by
    apply Subtype.ext
    exact Prod.ext (add_zero 0).symm rfl
  map_smul' s t := by
    apply Subtype.ext
    exact Prod.ext (smul_zero s).symm rfl

theorem upperTwistedInclusion_val (δ : D.ExtensionPoints) (w : UpperPlace E K p)
    (Y : upperTwistedCommutant D h δ w) :
    ((upperTwistedInclusion D h δ w Y : twistedChartCentralizerAlgebra D h δ) : QL × L) =
      (Pi.single w (Y : Matrix (Fin n) (Fin n) (w.1.1.adicCompletion K ⊗[BaseField p] L)), 0) :=
  rfl

theorem multiplierTwistedInclusion_val (δ : D.ExtensionPoints) (t : multiplierTwistedAlgebra D h δ) :
    ((multiplierTwistedInclusion D h δ t : twistedChartCentralizerAlgebra D h δ) : QL × L) =
      (0, (t : L)) :=
  rfl

/-- The trace form on the twisted commutant at `w`, restricted from `C'_δ`. -/
def upperTwistedTraceForm (δ : D.ExtensionPoints) (w : UpperPlace E K p) :
    LinearMap.BilinForm (BaseField p) (upperTwistedCommutant D h δ w) :=
  (twistedChartCentralizerTraceForm D h δ).compl₁₂ (upperTwistedInclusion D h δ w)
    (upperTwistedInclusion D h δ w)

/-- The trace form on the multiplier part, restricted from `C'_δ`. -/
def multiplierTwistedTraceForm (δ : D.ExtensionPoints) :
    LinearMap.BilinForm (BaseField p) (multiplierTwistedAlgebra D h δ) :=
  (twistedChartCentralizerTraceForm D h δ).compl₁₂ (multiplierTwistedInclusion D h δ)
    (multiplierTwistedInclusion D h δ)

attribute [local instance] Algebra.TensorProduct.rightAlgebra

theorem algebraMap_upperTwistedTraceForm (δ : D.ExtensionPoints) (w : UpperPlace E K p)
    (Y Y' : upperTwistedCommutant D h δ w) :
    algebraMap (BaseField p) L (upperTwistedTraceForm D h δ w Y Y') =
      factorTrace L w.1 (Matrix.trace
        ((Y : Matrix (Fin n) (Fin n) (w.1.1.adicCompletion K ⊗[BaseField p] L)) *
          (Y' : Matrix (Fin n) (Fin n) (w.1.1.adicCompletion K ⊗[BaseField p] L)))) := by
  change algebraMap (BaseField p) L (twistedTraceValue D h δ _ _) = _
  rw [algebraMap_twistedTraceValue, upperTwistedInclusion_val, upperTwistedInclusion_val]
  unfold chartTracePairing
  rw [mul_zero, add_zero, ← Pi.single_mul, upperTrace_apply,
    Finset.sum_eq_single w (fun w' _ hw => by rw [Pi.single_eq_of_ne hw, Matrix.trace_zero,
      map_zero]) (fun hw => absurd (Finset.mem_univ w) hw), Pi.single_eq_same]

theorem algebraMap_multiplierTwistedTraceForm (δ : D.ExtensionPoints)
    (t t' : multiplierTwistedAlgebra D h δ) :
    algebraMap (BaseField p) L (multiplierTwistedTraceForm D h δ t t') = (t : L) * t' := by
  change algebraMap (BaseField p) L (twistedTraceValue D h δ _ _) = _
  rw [algebraMap_twistedTraceValue, multiplierTwistedInclusion_val,
    multiplierTwistedInclusion_val]
  unfold chartTracePairing
  rw [mul_zero, map_zero, zero_add]

/-- **The trace form on `C'_δ` is the orthogonal sum of the factor forms.** -/
theorem twistedChartCentralizerTraceForm_eq_sum (δ : D.ExtensionPoints)
    (v v' : twistedChartCentralizerAlgebra D h δ) :
    twistedChartCentralizerTraceForm D h δ v v' =
      ∑ w, upperTwistedTraceForm D h δ w ((twistedChartCentralizerProdEquiv D h δ v).1 w)
          ((twistedChartCentralizerProdEquiv D h δ v').1 w) +
        multiplierTwistedTraceForm D h δ (twistedChartCentralizerProdEquiv D h δ v).2
          (twistedChartCentralizerProdEquiv D h δ v').2 := by
  apply (algebraMap (BaseField p) L).injective
  rw [map_add, map_sum, algebraMap_multiplierTwistedTraceForm]
  simp only [algebraMap_upperTwistedTraceForm]
  change algebraMap (BaseField p) L (twistedTraceValue D h δ _ _) = _
  rw [algebraMap_twistedTraceValue]
  unfold chartTracePairing
  rw [upperTrace_apply]
  rfl

end Twisted

section TwistedMeasures

open Classical MeasureTheory Langlands.HarmonicAnalysis Langlands.HarmonicAnalysis.UnitConjugation

variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ}

local instance padicFieldCharZeroT (F : PadicField.{uU} p) : CharZero F.Carrier :=
  Algebra.charZero_of_charZero (Padic p) F.Carrier

local instance extensionAlgebraInstT (D : TestDatum.{u, v, w, uU} c θ nfun j) :
    Algebra (BaseField p) D.extension.field.Carrier :=
  D.extensionAlgebra

local instance extensionScalarTowerInstT (D : TestDatum.{u, v, w, uU} c θ nfun j) :
    IsScalarTower ℚ (BaseField p) D.extension.field.Carrier :=
  D.extensionScalarTower

variable (D : TestDatum.{u, v, w, uU} c θ nfun j) (h : IsSplitAbovePrime E K p)

/-- The extension carries the topology of its local data. -/
local instance extensionFieldTopologyT : TopologicalSpace D.extension.field.Carrier :=
  D.extension.localData.topology

local instance extensionFieldTopologicalRingT : IsTopologicalRing D.extension.field.Carrier := by
  let := D.extension.localData.valuativeRel
  have := D.extension.localData.localField
  infer_instance

/-- The canonical topology of the completion `K_w` as a `p`-adic field. -/
local instance splitPlaceFieldTopologyT (w : FinitePlacesAbove K (rationalPrimePlace p)) :
    TopologicalSpace (splitPlaceField w).Carrier :=
  (splitPlaceField w).canonicalTopologicalData.topology

/-- `ℚ_p` acts on the canonical copy of `K_w` through the completion map. -/
local instance splitPlaceFieldAlgebraT (w : FinitePlacesAbove K (rationalPrimePlace p)) :
    Algebra (BaseField p) (splitPlaceField w).Carrier :=
  (FiniteExtension.completionMap (rationalPrimePlace p) w.1).toAlgebra

attribute [local instance] factorAlgebra factorTopology factor_isModuleTopology
  factor_isTopologicalRing baseField_properSpace

/-- The unit group of `C'_δ` as the product of the unit groups of the factors. -/
def twistedChartCentralizerUnitsProdEquiv (δ : D.ExtensionPoints) :
    (twistedChartCentralizerAlgebra D h δ)ˣ ≃*
      (∀ w : UpperPlace E K p, (upperTwistedCommutant D h δ w)ˣ) ×
        (multiplierTwistedAlgebra D h δ)ˣ :=
  (Units.mapEquiv (twistedChartCentralizerProdEquiv D h δ).toMulEquiv).trans
    (MulEquiv.prodUnits.trans (MulEquiv.prodCongr MulEquiv.piUnits (MulEquiv.refl _)))

/-- The twisted commutant at an upper place has the `ℚ_p`-module topology. -/
theorem isModuleTopology_upperTwistedCommutant (δ : D.ExtensionPoints) (w : UpperPlace E K p) :
    IsModuleTopology (BaseField p) (upperTwistedCommutant D h δ w) := by
  have := isModuleTopology_factor D w.1
  have : IsModuleTopology (BaseField p) (Matrix (Fin n) (Fin n)
      (w.1.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier)) :=
    inferInstanceAs (IsModuleTopology (BaseField p) (Fin n → Fin n →
      w.1.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier))
  exact Langlands.HarmonicAnalysis.UnitConjugation.isModuleTopology_submodule
    (Subalgebra.toSubmodule (upperTwistedCommutant D h δ w))

/-- The multiplier part has the `ℚ_p`-module topology. -/
theorem isModuleTopology_multiplierTwistedAlgebra (δ : D.ExtensionPoints) :
    IsModuleTopology (BaseField p) (multiplierTwistedAlgebra D h δ) := by
  have := isModuleTopology_extensionField D
  exact Langlands.HarmonicAnalysis.UnitConjugation.isModuleTopology_submodule
    (Subalgebra.toSubmodule (multiplierTwistedAlgebra D h δ))

theorem finiteDimensional_upperTwistedCommutant (δ : D.ExtensionPoints) (w : UpperPlace E K p) :
    FiniteDimensional (BaseField p) (upperTwistedCommutant D h δ w) := by
  have := D.isCyclicAlgebra_extensionFrobeniusEquiv.1
  have : Module.Finite (BaseField p)
      (w.1.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier) :=
    Module.Finite.tensorProduct _ _ _
  have : Module.Finite (BaseField p) (Matrix (Fin n) (Fin n)
      (w.1.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier)) :=
    Module.Finite.matrix
  exact FiniteDimensional.finiteDimensional_submodule
    (Subalgebra.toSubmodule (upperTwistedCommutant D h δ w))

theorem finiteDimensional_multiplierTwistedAlgebra (δ : D.ExtensionPoints) :
    FiniteDimensional (BaseField p) (multiplierTwistedAlgebra D h δ) := by
  have := D.isCyclicAlgebra_extensionFrobeniusEquiv.1
  exact FiniteDimensional.finiteDimensional_submodule
    (Subalgebra.toSubmodule (multiplierTwistedAlgebra D h δ))

theorem upperTwistedTraceForm_isSymm (δ : D.ExtensionPoints) (w : UpperPlace E K p) :
    (upperTwistedTraceForm D h δ w).IsSymm :=
  ⟨fun _ _ => (twistedChartCentralizerTraceForm_isSymm D h δ).eq _ _⟩

theorem multiplierTwistedTraceForm_isSymm (δ : D.ExtensionPoints) :
    (multiplierTwistedTraceForm D h δ).IsSymm :=
  ⟨fun _ _ => (twistedChartCentralizerTraceForm_isSymm D h δ).eq _ _⟩

variable [Module.Finite ℚ A]

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **The self-dual unit measure of `C'_δ` as a product.** Assuming `SelfDualPiStatement`,
the unit Haar measure of the self-dual measure of the trace form on `C'_δ` is carried by
`twistedChartCentralizerUnitsProdEquiv` to the product of the unit Haar measures of the
self-dual measures of the factor forms. -/
theorem map_unitHaar_twistedChartCentralizerUnitsProdEquiv
    (hPi : SelfDualPiStatement.{0, v, max v uU, uU})
    (ψ : UnitaryAdditiveCharacter (BaseField p)) (δ : D.ExtensionPoints)
    (hnd : (twistedChartCentralizerTraceForm D h δ).Nondegenerate)
    [MeasurableSpace (twistedChartCentralizerAlgebra D h δ)]
    [BorelSpace (twistedChartCentralizerAlgebra D h δ)]
    [MeasurableSpace (twistedChartCentralizerAlgebra D h δ)ˣ]
    [BorelSpace (twistedChartCentralizerAlgebra D h δ)ˣ]
    [∀ w, MeasurableSpace (upperTwistedCommutant D h δ w)]
    [∀ w, BorelSpace (upperTwistedCommutant D h δ w)]
    [∀ w, MeasurableSpace (upperTwistedCommutant D h δ w)ˣ]
    [∀ w, BorelSpace (upperTwistedCommutant D h δ w)ˣ]
    [MeasurableSpace (multiplierTwistedAlgebra D h δ)]
    [BorelSpace (multiplierTwistedAlgebra D h δ)]
    [MeasurableSpace (multiplierTwistedAlgebra D h δ)ˣ]
    [BorelSpace (multiplierTwistedAlgebra D h δ)ˣ] :
    letI : ∀ w, IsTopologicalRing (upperTwistedCommutant D h δ w) := fun w =>
      inferInstanceAs (IsTopologicalRing (upperTwistedCommutant D h δ w).toSubring)
    letI : ∀ w, LocallyCompactSpace (upperTwistedCommutant D h δ w) := fun w =>
      have := isModuleTopology_upperTwistedCommutant D h δ w
      have := finiteDimensional_upperTwistedCommutant D h δ w
      have := baseField_locallyCompactSpace p
      (locallyCompact_t2_of_isModuleTopology (BaseField p) (upperTwistedCommutant D h δ w)).1
    letI : IsTopologicalRing (multiplierTwistedAlgebra D h δ) :=
      inferInstanceAs (IsTopologicalRing (multiplierTwistedAlgebra D h δ).toSubring)
    letI : LocallyCompactSpace (multiplierTwistedAlgebra D h δ) :=
      have := isModuleTopology_multiplierTwistedAlgebra D h δ
      have := finiteDimensional_multiplierTwistedAlgebra D h δ
      have := baseField_locallyCompactSpace p
      (locallyCompact_t2_of_isModuleTopology (BaseField p) (multiplierTwistedAlgebra D h δ)).1
    (unitHaarOfAdditive (twistedChartCentralizerAlgebra D h δ)
        (pairingSelfDualMeasure ψ (twistedChartCentralizerTraceForm D h δ))).map
          (twistedChartCentralizerUnitsProdEquiv D h δ) =
      (Measure.pi fun w => unitHaarOfAdditive (upperTwistedCommutant D h δ w)
          (pairingSelfDualMeasure ψ (upperTwistedTraceForm D h δ w))).prod
        (unitHaarOfAdditive (multiplierTwistedAlgebra D h δ)
          (pairingSelfDualMeasure ψ (multiplierTwistedTraceForm D h δ))) := by
  classical
  let := Global.FiniteCompletion.valuativeRel (rationalPrimePlace p)
  have := Global.FiniteCompletion.isNonarchimedeanLocalField (rationalPrimePlace p)
  have := isModuleTopology_twistedChartCentralizerAlgebra D h δ
  have := isModuleTopology_upperTwistedCommutant D h δ
  have := isModuleTopology_multiplierTwistedAlgebra D h δ
  have := finiteDimensional_upperTwistedCommutant D h δ
  have := finiteDimensional_multiplierTwistedAlgebra D h δ
  have : FiniteDimensional (BaseField p) (twistedChartCentralizerAlgebra D h δ) :=
    LinearEquiv.finiteDimensional (twistedChartCentralizerProdEquiv D h δ).toLinearEquiv.symm
  let P := (∀ w : UpperPlace E K p, upperTwistedCommutant D h δ w) × multiplierTwistedAlgebra D h δ
  let : MeasurableSpace (∀ w : UpperPlace E K p, upperTwistedCommutant D h δ w)ˣ := borel _
  have : BorelSpace (∀ w : UpperPlace E K p, upperTwistedCommutant D h δ w)ˣ := ⟨rfl⟩
  let : MeasurableSpace Pˣ := borel _
  have : BorelSpace Pˣ := ⟨rfl⟩
  have : ∀ w, IsFiniteDimensionalOverLocalField (BaseField p) (upperTwistedCommutant D h δ w) :=
    fun w => ⟨inferInstance, inferInstance⟩
  have : IsFiniteDimensionalOverLocalField (BaseField p) (multiplierTwistedAlgebra D h δ) :=
    ⟨inferInstance, inferInstance⟩
  have : ∀ w, SecondCountableTopology (upperTwistedCommutant D h δ w) := fun w =>
    IsFiniteDimensionalOverLocalField.secondCountableTopology
  have : SecondCountableTopology (multiplierTwistedAlgebra D h δ) :=
    IsFiniteDimensionalOverLocalField.secondCountableTopology
  have : IsTopologicalRing (multiplierTwistedAlgebra D h δ) := IsModuleTopology.isTopologicalRing (BaseField p) _
  have : IsTopologicalAddGroup (multiplierTwistedAlgebra D h δ) :=
    IsModuleTopology.isTopologicalAddGroup (BaseField p) _
  have : LocallyCompactSpace (multiplierTwistedAlgebra D h δ) := locallyCompactSpace_of_finiteDimensional (BaseField p) _
  have : ∀ w, IsTopologicalRing (upperTwistedCommutant D h δ w) := fun w =>
    IsModuleTopology.isTopologicalRing (BaseField p) _
  have : ∀ w, IsTopologicalAddGroup (upperTwistedCommutant D h δ w) := fun w =>
    IsModuleTopology.isTopologicalAddGroup (BaseField p) _
  have : ∀ w, LocallyCompactSpace (upperTwistedCommutant D h δ w) := fun w =>
    locallyCompactSpace_of_finiteDimensional (BaseField p) _
  have : IsFiniteDimensionalOverLocalField (BaseField p)
      (∀ w : UpperPlace E K p, upperTwistedCommutant D h δ w) := ⟨inferInstance, inferInstance⟩
  have : IsFiniteDimensionalOverLocalField (BaseField p) P := ⟨inferInstance, inferInstance⟩
  -- the trace form transported to the product
  let B' : LinearMap.BilinForm (BaseField p) P :=
    prodBilinForm (piBilinForm (upperTwistedTraceForm D h δ)) (multiplierTwistedTraceForm D h δ)
  let eL : twistedChartCentralizerAlgebra D h δ ≃ₗ[BaseField p] P :=
    (twistedChartCentralizerProdEquiv D h δ).toLinearEquiv
  have he : ∀ v v', B' (eL v) (eL v') = twistedChartCentralizerTraceForm D h δ v v' := fun v v' => by
    rw [prodBilinForm_apply, piBilinForm_apply]
    exact (twistedChartCentralizerTraceForm_eq_sum D h δ v v').symm
  have hsx := twistedChartCentralizerTraceForm_isSymm D h δ
  have hsd := map_pairingSelfDualMeasure_of_isometry ψ _ B' hsx hnd eL he
  have hsw := upperTwistedTraceForm_isSymm D h δ
  have hsm := multiplierTwistedTraceForm_isSymm D h δ
  have hspi := piBilinForm_isSymm hsw
  have hnd' : B'.Nondegenerate :=
    nondegenerate_of_isometry hsx (prodBilinForm_isSymm hspi hsm) hnd eL he
  obtain ⟨hndpi, hndm⟩ := nondegenerate_of_prodBilinForm hspi hsm hnd'
  have hndw := nondegenerate_of_piBilinForm hsw hndpi
  -- Haar and σ-finiteness of the factor measures
  have : ∀ w, (pairingSelfDualMeasure ψ (upperTwistedTraceForm D h δ w)).IsAddHaarMeasure :=
    fun w => isAddHaarMeasure_selfDualMeasure
      (isSelfDualBicharacter_pairingCharacter ψ (hsw w) (hndw w))
  have : (pairingSelfDualMeasure ψ (multiplierTwistedTraceForm D h δ)).IsAddHaarMeasure :=
    isAddHaarMeasure_selfDualMeasure (isSelfDualBicharacter_pairingCharacter ψ hsm hndm)
  have : (pairingSelfDualMeasure ψ (piBilinForm (upperTwistedTraceForm D h δ))).IsAddHaarMeasure :=
    isAddHaarMeasure_selfDualMeasure (isSelfDualBicharacter_pairingCharacter ψ hspi hndpi)
  have : ∀ w, (unitHaarOfAdditive (upperTwistedCommutant D h δ w)
      (pairingSelfDualMeasure ψ (upperTwistedTraceForm D h δ w))).IsHaarMeasure := fun w =>
    isHaarMeasure_unitHaarOfAdditive (F := BaseField p) _
  have : (unitHaarOfAdditive (multiplierTwistedAlgebra D h δ)
      (pairingSelfDualMeasure ψ (multiplierTwistedTraceForm D h δ))).IsHaarMeasure :=
    isHaarMeasure_unitHaarOfAdditive (F := BaseField p) _
  obtain ⟨hpi, hbin⟩ := hPi (BaseField p)
  obtain ⟨hp1, hp2⟩ := hpi (UpperPlace E K p) (fun w => upperTwistedCommutant D h δ w)
  obtain ⟨hb1, hb2⟩ := hbin (∀ w : UpperPlace E K p, upperTwistedCommutant D h δ w) (multiplierTwistedAlgebra D h δ)
  have h1 := hb1 ψ (piBilinForm (upperTwistedTraceForm D h δ)) (multiplierTwistedTraceForm D h δ) hspi hsm
    hndpi hndm
  have h2 := hp1 ψ (upperTwistedTraceForm D h δ) hsw hndw
  -- units
  have hvalw := fun w => Langlands.BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal
    (F := BaseField p) (A := upperTwistedCommutant D h δ w)
  have hvalm := Langlands.BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal
    (F := BaseField p) (A := multiplierTwistedAlgebra D h δ)
  have hvalpi := Langlands.BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal
    (F := BaseField p) (A := ∀ w : UpperPlace E K p, upperTwistedCommutant D h δ w)
  have hvalP := Langlands.BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal
    (F := BaseField p) (A := P)
  have hvalx := Langlands.BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal
    (F := BaseField p) (A := twistedChartCentralizerAlgebra D h δ)
  have : ∀ w, SecondCountableTopology (upperTwistedCommutant D h δ w)ˣ := fun w =>
    (hvalw w).isEmbedding.secondCountableTopology
  have : SecondCountableTopology (multiplierTwistedAlgebra D h δ)ˣ := hvalm.isEmbedding.secondCountableTopology
  have : SecondCountableTopology (∀ w : UpperPlace E K p, upperTwistedCommutant D h δ w)ˣ :=
    hvalpi.isEmbedding.secondCountableTopology
  have : ∀ w, LocallyCompactSpace (upperTwistedCommutant D h δ w)ˣ := fun w =>
    (hvalw w).locallyCompactSpace
  have : LocallyCompactSpace (multiplierTwistedAlgebra D h δ)ˣ := hvalm.locallyCompactSpace
  have : ∀ w, SigmaCompactSpace (upperTwistedCommutant D h δ w)ˣ := fun w =>
    sigmaCompactSpace_of_locallyCompact_secondCountable
  have : SigmaCompactSpace (multiplierTwistedAlgebra D h δ)ˣ := sigmaCompactSpace_of_locallyCompact_secondCountable
  have : T2Space P := IsFiniteDimensionalOverLocalField.t2Space
  have : ∀ w, SigmaFinite (unitHaarOfAdditive (upperTwistedCommutant D h δ w)
      (pairingSelfDualMeasure ψ (upperTwistedTraceForm D h δ w))) := fun w => inferInstance
  have : SigmaFinite (unitHaarOfAdditive (multiplierTwistedAlgebra D h δ)
      (pairingSelfDualMeasure ψ (multiplierTwistedTraceForm D h δ))) := inferInstance
  have h3 := hb2 (Measure.pi fun w => pairingSelfDualMeasure ψ (upperTwistedTraceForm D h δ w))
    (pairingSelfDualMeasure ψ (multiplierTwistedTraceForm D h δ))
  have h4 := hp2 (fun w => pairingSelfDualMeasure ψ (upperTwistedTraceForm D h δ w))
  -- transport along the algebra isomorphism
  have hcont : Continuous (twistedChartCentralizerProdEquiv D h δ) :=
    IsModuleTopology.continuous_of_linearMap eL.toLinearMap
  have hcont' : Continuous (twistedChartCentralizerProdEquiv D h δ).symm :=
    IsModuleTopology.continuous_of_linearMap eL.symm.toLinearMap
  have h5 := map_unitHaarOfAdditive_ringEquiv (twistedChartCentralizerProdEquiv D h δ).toRingEquiv
    hcont hcont' hvalx hvalP (pairingSelfDualMeasure ψ (twistedChartCentralizerTraceForm D h δ))
  have hsd' : (pairingSelfDualMeasure ψ (twistedChartCentralizerTraceForm D h δ)).map
      (twistedChartCentralizerProdEquiv D h δ).toRingEquiv = pairingSelfDualMeasure ψ B' := hsd
  rw [hsd', h1, h2] at h5
  have hm1 : Measurable (Units.map (twistedChartCentralizerProdEquiv D h δ).toRingEquiv.toMonoidHom :
      (twistedChartCentralizerAlgebra D h δ)ˣ → Pˣ) :=
    (unitsHomeomorphOfRingEquiv _ hcont hcont').continuous.measurable
  have hm2 : Measurable (MulEquiv.prodUnits :
      Pˣ → (∀ w : UpperPlace E K p, upperTwistedCommutant D h δ w)ˣ × (multiplierTwistedAlgebra D h δ)ˣ) :=
    Homeomorph.prodUnits.continuous.measurable
  have hm4 : Measurable (MulEquiv.piUnits :
      (∀ w : UpperPlace E K p, upperTwistedCommutant D h δ w)ˣ → ∀ w, (upperTwistedCommutant D h δ w)ˣ) :=
    ContinuousMulEquiv.piUnits.continuous.measurable
  have hm3 : Measurable (Prod.map MulEquiv.piUnits id :
      (∀ w : UpperPlace E K p, upperTwistedCommutant D h δ w)ˣ × (multiplierTwistedAlgebra D h δ)ˣ →
        (∀ w, (upperTwistedCommutant D h δ w)ˣ) × (multiplierTwistedAlgebra D h δ)ˣ) :=
    hm4.prodMap measurable_id
  have hcomp : (twistedChartCentralizerUnitsProdEquiv D h δ : (twistedChartCentralizerAlgebra D h δ)ˣ →
      (∀ w, (upperTwistedCommutant D h δ w)ˣ) × (multiplierTwistedAlgebra D h δ)ˣ) =
      Prod.map MulEquiv.piUnits id ∘ MulEquiv.prodUnits ∘
        Units.map (twistedChartCentralizerProdEquiv D h δ).toRingEquiv.toMonoidHom := rfl
  rw [hcomp, ← Measure.map_map hm3 (hm2.comp hm1), ← Measure.map_map hm2 hm1, h5, h3,
    ← Measure.map_prod_map _ _ hm4 measurable_id, h4, Measure.map_id]


end TwistedMeasures

end Langlands.Shimura.KottwitzLocal
