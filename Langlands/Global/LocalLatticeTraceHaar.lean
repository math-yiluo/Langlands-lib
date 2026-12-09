import Langlands.Global.FiniteAdelicLatticeLocalVolume
import Langlands.Global.LocalModularCharacter.HaarScaleNorm
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct

/-! # Local Gram normalization of additive Haar -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Module Set
open scoped ENNReal NNReal TensorProduct

set_option autoImplicit false

namespace Langlands.Global.RationalLattice

section Local

variable (v : FinitePlace ℚ)

local notation "K" v:max => FiniteCompletion ℚ v

private local instance : SecondCountableTopology (K v) :=
  finiteCompletion_secondCountableTopology ℚ v

private local instance : LocallyCompactSpace (K v) :=
  placeCompletion.locallyCompactSpace ℚ (.inr v)

variable {W : Type*} [AddCommGroup W] [Module (K v) W]

/-- The lattice of vectors with integral coordinates in `b`. -/
def localCoordinateLattice {ι : Type*} (b : Basis ι (K v) W) : Set W :=
  {x | ∀ i, b.repr x i ∈ v.adicCompletionIntegers ℚ}

variable [TopologicalSpace W] [IsModuleTopology (K v) W]

private def localCoordinates {ι : Type*} [Fintype ι] (b : Basis ι (K v) W) : W ≃ₜ+ (ι → K v) :=
  let : IsTopologicalAddGroup W := IsModuleTopology.isTopologicalAddGroup (K v) W
  { toAddEquiv := b.equivFun.toAddEquiv
    continuous_toFun := IsModuleTopology.continuous_of_linearMap b.equivFun.toLinearMap
    continuous_invFun := IsModuleTopology.continuous_of_linearMap b.equivFun.symm.toLinearMap }

private theorem isCompact_localIntegerBox (ι : Type*) :
    IsCompact (univ.pi (fun _ : ι => (v.adicCompletionIntegers ℚ : Set (K v)))) :=
  isCompact_univ_pi fun _ => isCompact_adicCompletionIntegers ℚ v

private theorem isOpen_localIntegerBox (ι : Type*) [Finite ι] :
    IsOpen (univ.pi (fun _ : ι => (v.adicCompletionIntegers ℚ : Set (K v)))) :=
  isOpen_set_pi finite_univ fun _ _ => Valued.isOpen_valuationSubring (K v)

/-- A finite coordinate lattice is compact and open in the module topology. -/
theorem isCompact_isOpen_localCoordinateLattice {ι : Type*} [Fintype ι] (b : Basis ι (K v) W) :
    IsCompact (localCoordinateLattice v b) ∧ IsOpen (localCoordinateLattice v b) := by
  let e := localCoordinates v b
  have h : localCoordinateLattice v b =
      e ⁻¹' (univ.pi (fun _ : ι => (v.adicCompletionIntegers ℚ : Set (K v)))) := by
    ext x
    simp [localCoordinateLattice, e, localCoordinates]
  rw [h]
  exact ⟨e.toHomeomorph.isCompact_preimage.mpr (isCompact_localIntegerBox v ι),
    (isOpen_localIntegerBox v ι).preimage e.continuous⟩

variable [MeasurableSpace W] [BorelSpace W]

/-- A local Haar measure has Gram normalization when the mass of each coordinate lattice
is the square root of the local norm of the corresponding Gram determinant. -/
def HasLocalGramHaarNormalization (D : LinearMap.BilinForm (K v) W) (μ : Measure W) : Prop :=
  ∀ (d : ℕ) (b : Basis (Fin d) (K v) W),
    μ (localCoordinateLattice v b) = ENNReal.ofReal (Real.sqrt ‖(D.toMatrix b).det‖)

omit [TopologicalSpace W] [IsModuleTopology (K v) W] [MeasurableSpace W] [BorelSpace W] in
private theorem gramFactor_change {d : ℕ} (D : LinearMap.BilinForm (K v) W)
    (b c : Basis (Fin d) (K v) W) :
    ENNReal.ofReal (Real.sqrt ‖(D.toMatrix c).det‖) =
      (‖(b.toMatrix c).det‖₊ : ℝ≥0∞) * ENNReal.ofReal (Real.sqrt ‖(D.toMatrix b).det‖) := by
  rw [← LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b c D, Matrix.det_mul,
    Matrix.det_mul, Matrix.det_transpose, mul_right_comm, ← sq, norm_mul, norm_pow,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
    ENNReal.ofReal_mul (norm_nonneg _), ← coe_nnnorm, ENNReal.ofReal_coe_nnreal]

omit [TopologicalSpace W] [IsModuleTopology (K v) W] [MeasurableSpace W] [BorelSpace W] in
private theorem det_changeCoordinates {d : ℕ} (b c : Basis (Fin d) (K v) W) :
    (LinearEquiv.det (c.equivFun.symm.trans b.equivFun) : K v) = (b.toMatrix c).det := by
  rw [LinearEquiv.coe_det, ← LinearMap.det_toMatrix (Pi.basisFun (K v) (Fin d))]
  congr 1
  ext i j
  simp [Basis.toMatrix_apply]

/-- A nondegenerate pairing admits a single additive Haar measure with the Gram
normalization in every finite coordinate basis. -/
theorem exists_addHaar_localGramNormalization [Module.Finite (K v) W]
    (D : LinearMap.BilinForm (K v) W) (hD : D.Nondegenerate) :
    ∃ μ : Measure W, μ.IsAddHaarMeasure ∧ HasLocalGramHaarNormalization v D μ := by
  let d := finrank (K v) W
  let b := finBasis (K v) W
  let : IsTopologicalAddGroup W := IsModuleTopology.isTopologicalAddGroup (K v) W
  let : MeasurableSpace (Fin d → K v) := borel _
  let : BorelSpace (Fin d → K v) := ⟨rfl⟩
  let S : Set (Fin d → (K v)) := univ.pi (fun _ => (v.adicCompletionIntegers ℚ : Set (K v)))
  let C : TopologicalSpace.PositiveCompacts (Fin d → (K v)) :=
    ⟨⟨S, isCompact_localIntegerBox v _⟩, by
      rw [(isOpen_localIntegerBox v (Fin d)).interior_eq]
      exact ⟨0, by simp⟩⟩
  let a := ENNReal.ofReal (Real.sqrt ‖(D.toMatrix b).det‖)
  let ν : Measure (Fin d → (K v)) := a • addHaarMeasure C
  have ha : a ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.sqrt_pos_of_pos
    (norm_pos_iff.mpr ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp hD)))).ne'
  let : ν.IsAddHaarMeasure := IsAddHaarMeasure.smul (addHaarMeasure C) ha ENNReal.ofReal_ne_top
  let e := localCoordinates v b
  let μ : Measure W := ν.map e.symm
  refine ⟨μ, e.symm.isAddHaarMeasure_map ν, fun n c => ?_⟩
  have hn : n = d := by simpa [d] using (finrank_eq_card_basis c).symm
  subst n
  let A : (Fin d → K v) ≃ₗ[K v] (Fin d → K v) := c.equivFun.symm.trans b.equivFun
  let φ := linearPiContinuousAddEquiv A
  have hpre :
      φ ⁻¹' (e.symm ⁻¹' localCoordinateLattice v c) = S := by
    ext x
    have hφ : e.symm (φ x) = c.equivFun.symm x :=
      b.equivFun.symm_apply_apply _
    change (∀ i, c.repr (e.symm (φ x)) i ∈ v.adicCompletionIntegers ℚ) ↔ x ∈ S
    rw [hφ]
    rw [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
    simp [S]
  have hmass : addEquivAddHaarChar φ • ν S = ν (e.symm ⁻¹' localCoordinateLattice v c) := by
    simpa only [hpre] using
      addEquivAddHaarChar_smul_preimage ν (X := e.symm ⁻¹' localCoordinateLattice v c) φ
  have hchar : addEquivAddHaarChar φ = ‖(b.toMatrix c).det‖₊ := by
    let : MeasurableSpace (K v) := borel _
    let : BorelSpace (K v) := ⟨rfl⟩
    let χ : (K v)ˣ →* ℝ≥0 := nnnormHom.toMonoidHom.comp (Units.coeHom (K v))
    calc
      _ = χ (LinearEquiv.det A) :=
        addEquivAddHaarChar_linearPi_eq (Field.toIsField (K v)) addHaar χ
          (finiteCompletion_map_mul_left v addHaar) A
      _ = _ := congrArg nnnorm (det_changeCoordinates v b c)
  have hνS : ν S = a := by
    change (a • addHaarMeasure C) (C : Set (Fin d → (K v))) = a
    rw [Measure.smul_apply, smul_eq_mul, addHaarMeasure_self, mul_one]
  change ν.map e.symm.toMeasurableEquiv _ = _
  rw [MeasurableEquiv.map_apply]
  change ν (e.symm ⁻¹' localCoordinateLattice v c) = _
  rw [← hmass, hchar, hνS, gramFactor_change v D b c]
  rfl

end Local

section Rational

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]

local notation "Af" => FiniteAdeles ℚ
local notation "Vf" => (Af ⊗[ℚ] V)
local notation "K" v:max => FiniteCompletion ℚ v
local notation "Vv" v:max => (K v ⊗[ℚ] V)

private local instance (v : FinitePlace ℚ) : TopologicalSpace (Vv v) :=
  moduleTopology (K v) (Vv v)
private local instance (v : FinitePlace ℚ) : MeasurableSpace (Vv v) := borel _
private local instance (v : FinitePlace ℚ) : BorelSpace (Vv v) := ⟨rfl⟩
private local instance : TopologicalSpace Vf := moduleTopology Af Vf
private local instance : MeasurableSpace Vf := borel _

omit [Module.Finite ℚ V] in
private theorem gramDet_baseChange (v : FinitePlace ℚ) (D : LinearMap.BilinForm ℚ V)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ V) :
    ((D.baseChange (K v)).toMatrix (b.baseChange (K v))).det =
      algebraMap ℚ (K v) (D.toMatrix b).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [LinearMap.BilinForm.toMatrix_apply, Algebra.smul_def]

/-- The base-changed rational pairing admits Gram-normalized local additive Haar. -/
theorem exists_addHaar_baseChange_localGramNormalization (v : FinitePlace ℚ)
    (D : LinearMap.BilinForm ℚ V) (hD : D.Nondegenerate) :
    ∃ μ : Measure (Vv v), μ.IsAddHaarMeasure ∧
      HasLocalGramHaarNormalization v (D.baseChange (K v)) μ := by
  let b := finBasis ℚ V
  apply exists_addHaar_localGramNormalization
  rw [LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (b.baseChange (K v)),
    gramDet_baseChange]
  exact (algebraMap ℚ (K v)).injective.ne
    ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp hD)

omit [Module.Finite ℚ V] in
/-- The finite adelic mass of a completed full lattice with Gram normalization
is the product of its local masses in the base-changed lattice bases. -/
theorem measure_completedIntegralLattice_eq_finprod_local
    (D : LinearMap.BilinForm ℚ V) (hD : D.Nondegenerate)
    {L : Submodule ℤ V} [Submodule.IsLattice ℚ L] {d : ℕ} (b : Basis (Fin d) ℤ L)
    (μ : Measure Vf) (hμ : μ (completedIntegralLattice L) ^ 2 * adelicGramWeight D b = 1)
    (μv : ∀ v : FinitePlace ℚ, Measure (Vv v))
    (hμv : ∀ v, HasLocalGramHaarNormalization v (D.baseChange (K v)) (μv v)) :
    μ (completedIntegralLattice L) =
      ∏ᶠ v : FinitePlace ℚ, μv v (localCoordinateLattice v ((b.extendOfIsLattice ℚ).baseChange (K v))) := by
  have h (v : FinitePlace ℚ) :
      μv v (localCoordinateLattice v ((b.extendOfIsLattice ℚ).baseChange (K v))) =
        localGramVolumeFactor v (D.toMatrix (b.extendOfIsLattice ℚ)).det := by
    rw [hμv v d, gramDet_baseChange]
    rfl
  simp_rw [h]
  apply (ENNReal.pow_right_strictMono (n := 2) (by decide)).injective
  dsimp only
  rw [finprod_localGramVolumeFactor_sq D hD b]
  exact ENNReal.eq_inv_of_mul_eq_one_left hμ

end Rational

end Langlands.Global.RationalLattice
