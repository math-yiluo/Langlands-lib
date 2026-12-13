import Langlands.Shimura.Unitary.HarrisClozelAssociatedRealFactor
import Langlands.Shimura.Unitary.HarrisClozelFibreClosedOrbits

/-! # The signature chart on the complex completion of the CM field -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false

open CategoryTheory Topology NumberField
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Shimura.ClozelRealPlace Langlands.JacquetLanglands
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.Shimura.HarrisClozel

open AlgebraInvolution

variable {F A : Type} [Field F] [NumberField F] [IsTotallyComplex F]
  [DivisionRing A] [Algebra F A] [FiniteDimensional F A]

local notation "Gd" => divisionGroup (E := F) (A := A)

section Completion

open NumberField.InfinitePlace.Completion

/-- The completion at the place of `φ`, identified with `ℂ` by `φ` itself. -/
def complexCompletionChart (φ : F →+* ℂ) :
    letI : Algebra F ℂ := φ.toAlgebra
    {a : (NumberField.InfinitePlace.mk φ).Completion ≃ₐ[F] ℂ //
      Continuous a ∧ Continuous a.symm} := by
  let _ : Algebra F ℂ := φ.toAlgebra
  let v := NumberField.InfinitePlace.mk φ
  let h := IsTotallyComplex.isComplex v
  let e := ringEquivComplexOfIsComplex h
  have he (x : F) : e (algebraMap F v.Completion x) = v.embedding x :=
    extensionEmbedding_coe v ((WithAbs.equiv v.1).symm x)
  have hc : Continuous e := (isometryEquivComplexOfIsComplex h).continuous
  have hc' : Continuous e.symm := (isometryEquivComplexOfIsComplex h).symm.continuous
  have hv : NumberField.InfinitePlace.mk v.embedding = NumberField.InfinitePlace.mk φ :=
    v.mk_embedding
  by_cases heq : v.embedding = φ
  · exact ⟨{ e with commutes' := fun x => (he x).trans (DFunLike.congr_fun heq x) }, hc, hc'⟩
  · have heq' := (NumberField.InfinitePlace.mk_eq_iff.mp hv).resolve_left heq
    refine ⟨{ e.trans Complex.conjAe.toRingEquiv with commutes' := ?_ },
      Complex.isometry_conj.continuous.comp hc, hc'.comp Complex.isometry_conj.continuous⟩
    intro x
    change Complex.conjAe (e (algebraMap F v.Completion x)) = φ x
    rw [he]
    exact DFunLike.congr_fun heq' x

variable [Algebra F ℂ] (v : NumberField.InfinitePlace F) (a : v.Completion ≃ₐ[F] ℂ)
  (ha : Continuous a) (ha' : Continuous a.symm)

private local instance complexAffinePointTopology :
    TopologicalSpace ((Gd).affinePoints (CommAlgCat.of F ℂ)) :=
  (Gd).affinePointsTopologicalSpace (CommAlgCat.of F ℂ)
private local instance : TopologicalSpace (ℂ ⊗[F] A) := moduleTopology ℂ _
private local instance : IsModuleTopology ℂ (ℂ ⊗[F] A) := ⟨rfl⟩

private def pointsEquivComplex (ha : Continuous a) (ha' : Continuous a.symm) :
    PlaceGroupPoints F Gd (.inl v) ≃ₜ* (Gd).affinePoints (CommAlgCat.of F ℂ) :=
  let f := CommAlgCat.ofHom a.toAlgHom
  let b := CommAlgCat.ofHom a.symm.toAlgHom
  { toFun := (Gd).affinePointMap f
    invFun := (Gd).affinePointMap b
    left_inv := fun x => by
      have hfb : f ≫ b = 𝟙 _ := by
        apply CommAlgCat.hom_ext
        exact AlgHom.ext fun z => a.symm_apply_apply z
      change ((Gd).affinePointMap b).comp ((Gd).affinePointMap f) x = x
      rw [← GroupScheme.affinePointMap_comp, hfb, GroupScheme.affinePointMap_id]
      rfl
    right_inv := fun y => by
      have hbf : b ≫ f = 𝟙 _ := by
        apply CommAlgCat.hom_ext
        exact AlgHom.ext fun z => a.apply_symm_apply z
      change ((Gd).affinePointMap f).comp ((Gd).affinePointMap b) y = y
      rw [← GroupScheme.affinePointMap_comp, hbf, GroupScheme.affinePointMap_id]
      rfl
    map_mul' := map_mul _
    continuous_toFun := (Gd).continuous_affinePointMap f ha
    continuous_invFun := (Gd).continuous_affinePointMap b ha' }

/-- Tensor coordinates at the complex place, using a specified completion map. -/
def complexTensorChart (ha : Continuous a) (ha' : Continuous a.symm) :
    PlaceGroupPoints F Gd (.inl v) ≃ₜ* (ℂ ⊗[F] A)ˣ :=
  (pointsEquivComplex v a ha ha').trans
    (FiniteAlgebraUnits.affinePointsContinuousEquiv (Module.finBasis F A) (R := ℂ))

include ha ha' in
theorem complexTensorChart_rational (q : RationalGroupPoints F Gd) :
    complexTensorChart v a ha ha' (atPlace F Gd (.inl v) (rational F Gd q)) =
      baseChangeUnit (k := F) ℂ (divisionRationalUnitsEquiv A q) := by
  let f := CommAlgCat.ofHom (Algebra.ofId F (Adeles F))
  let g := CommAlgCat.ofHom (adeleProjection F (.inl v))
  let b := CommAlgCat.ofHom a.toAlgHom
  let j := CommAlgCat.ofHom (Algebra.ofId F ℂ)
  have h : f ≫ g ≫ b = j := by
    apply CommAlgCat.hom_ext
    exact AlgHom.ext fun x => (f ≫ g ≫ b).hom.commutes x |>.trans (j.hom.commutes x).symm
  change FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis F A) (CommAlgCat.of F ℂ)
    ((((Gd).affinePointMap b).comp ((Gd).affinePointMap g)).comp ((Gd).affinePointMap f) q) = _
  rw [← GroupScheme.affinePointMap_comp, ← GroupScheme.affinePointMap_comp, h,
    GroupScheme.affinePointMap_apply, FiniteAlgebraUnits.affinePointsEquiv_naturality]
  apply Units.ext
  let y := (FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis F A) (CommAlgCat.of F F) q).val
  change Algebra.TensorProduct.map (Algebra.ofId F ℂ) (AlgHom.id F A) y =
    (1 : ℂ) ⊗ₜ[F] Algebra.TensorProduct.lid F A y
  clear_value y
  induction y using TensorProduct.inductionOn with
  | tmul c x =>
    rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lid_tmul, AlgHom.id_apply,
      Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  | add y z hy hz => rw [map_add, hy, hz, map_add, TensorProduct.tmul_add]

private theorem denseRange_complexBaseChange (hk : DenseRange (algebraMap F ℂ)) :
    DenseRange (baseChangeUnit (A := A) (k := F) ℂ) := by
  have hval := Langlands.BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal
    (F := ℂ) (A := ℂ ⊗[F] A)
  have hinj : Function.Injective (Algebra.TensorProduct.includeRight : A →ₐ[F] ℂ ⊗[F] A) :=
    Algebra.TensorProduct.includeRight_injective (algebraMap F ℂ).injective
  have : Nontrivial (ℂ ⊗[F] A) := hinj.nontrivial
  intro x
  have h : x.val ∈ closure ((fun w : A => (1 : ℂ) ⊗ₜ[F] w) '' (⊤ : Submodule F A)) := by
    apply span_tmul_subset_closure hk
    generalize x.val = y
    rw [SetLike.mem_coe]
    induction y using TensorProduct.inductionOn with
    | tmul z w =>
      rw [show z ⊗ₜ[F] w = z • ((1 : ℂ) ⊗ₜ[F] w) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, Submodule.mem_top, rfl⟩)
    | add _ _ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨_, ⟨y, hy, rfl⟩, w, _, hw⟩ := mem_closure_iff_nhds.mp h _ (hval.image_mem_nhds.mpr hU)
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp only [TensorProduct.tmul_zero] at hw
    exact y.ne_zero hw.symm
  exact ⟨y, hy, Units.mk0 w hw0, Units.ext hw⟩

include ha ha' in
private theorem denseRange_complexPlace :
    DenseRange (fun q : RationalGroupPoints F Gd => atPlace F Gd (.inl v) (rational F Gd q)) := by
  have hk : DenseRange (algebraMap F ℂ) := by
    have hv : DenseRange (algebraMap F v.Completion) := by
      refine Dense.mono ?_ (NumberField.InfinitePlace.Completion.denseRange_coe (v := v))
      rintro _ ⟨x, rfl⟩
      exact ⟨WithAbs.equiv v.1 x, rfl⟩
    rw [show ⇑(algebraMap F ℂ) = a ∘ (algebraMap F v.Completion) from
      funext fun x => (a.commutes x).symm]
    exact a.surjective.denseRange.comp hv ha
  let e := complexTensorChart (A := A) v a ha ha'
  have hd := e.symm.surjective.denseRange.comp (denseRange_complexBaseChange hk) e.symm.continuous
  refine Dense.mono ?_ hd
  rintro _ ⟨x, rfl⟩
  refine ⟨(divisionRationalUnitsEquiv A).symm x, ?_⟩
  apply e.injective
  rw [Function.comp_apply, e.apply_symm_apply, complexTensorChart_rational,
    MulEquiv.apply_symm_apply]

variable {n : ℕ}

private def matrixChartContinuous (u : ℂ ⊗[F] A ≃ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) :
    (ℂ ⊗[F] A) ≃ₜ* MatrixAlgebra n := by
  let : IsModuleTopology ℂ (MatrixAlgebra n) := isModuleTopologyOfFiniteDimensional
  let : ContinuousAdd (ℂ ⊗[F] A) := IsModuleTopology.toContinuousAdd ℂ _
  let e := u.trans (AlgEquiv.funUnique ℂ Unit (Matrix (Fin n) (Fin n) ℂ)).symm
  exact { e.toRingEquiv.toMulEquiv with
    continuous_toFun := IsModuleTopology.continuous_of_linearMap e.toLinearMap
    continuous_invFun := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap }

private def complexMatrixChart (ha : Continuous a) (ha' : Continuous a.symm)
    (u : ℂ ⊗[F] A ≃ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) :
    PlaceGroupPoints F Gd (.inl v) ≃ₜ* ComplexGroup n :=
  (complexTensorChart v a ha ha').trans (Units.mapContinuousMulEquiv (matrixChartContinuous u))

include ha ha' in
private theorem complexMatrixChart_rational
    (u : ℂ ⊗[F] A ≃ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) (q : RationalGroupPoints F Gd) :
    (complexMatrixChart v a ha ha' u (atPlace F Gd (.inl v) (rational F Gd q))).val () =
      u (1 ⊗ₜ[F] (divisionRationalUnitsEquiv A q : A)) := by
  change u (complexTensorChart v a ha ha' (atPlace F Gd (.inl v) (rational F Gd q))).val = _
  rw [complexTensorChart_rational, baseChangeUnit_val]

end Completion

variable {E : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [Algebra E A] [IsScalarTower E F A] [Algebra.IsCentral F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  (τ : E →+* ℝ)

local notation "vτ" => NumberField.InfinitePlace.mk (Φ τ)

/-- The completion chart at the place of `Φ τ`, acting on the division group. -/
def signaturePlaceChart : PlaceGroupPoints F Gd (.inl vτ) ≃ₜ* ComplexGroup n := by
  let _ : Algebra E ℝ := τ.toAlgebra
  let _ : Algebra F ℂ := (Φ τ).toAlgebra
  let a := complexCompletionChart (Φ τ)
  let u := FiniteUnitary.matrixChartOfCenterCompatible D.dimension
    (C.equiv τ).toAlgHom (C.equiv τ).surjective (C.center τ)
  exact complexMatrixChart vτ a.val a.property.1 a.property.2 u.val

/-- The completion chart realizes the prescribed signature chart on rational points. -/
theorem signaturePlaceChart_rational (q : RationalGroupPoints F Gd) :
    signaturePlaceChart D C τ (atPlace F Gd (.inl vτ) (rational F Gd q)) =
      realFactorPoint D C (divisionRationalUnitsEquiv A q) τ := by
  let _ : Algebra E ℝ := τ.toAlgebra
  let _ : Algebra F ℂ := (Φ τ).toAlgebra
  apply Units.ext
  funext i
  cases i
  unfold signaturePlaceChart realFactorPoint
  rw [complexMatrixChart_rational, realFactorsEquiv_point]
  exact (FiniteUnitary.matrixChartOfCenterCompatible D.dimension
    (C.equiv τ).toAlgHom (C.equiv τ).surjective (C.center τ)).property _

private theorem twist_rational (q : RationalGroupPoints F Gd) :
    divisionAdelicInvolution D (rational F Gd q) = rational F Gd
      ((divisionRationalUnitsEquiv A).symm (D.involution.inverseUnits (divisionRationalUnitsEquiv A q))) := by
  apply (divisionAdelicTensorUnitsEquiv (E := E) (F := F) (A := A)).injective
  rw [divisionAdelicTensorUnitsEquiv_involution, divisionAdelicTensorUnitsEquiv_rational,
    divisionAdelicTensorUnitsEquiv_rational, MulEquiv.apply_symm_apply]
  exact Units.ext rfl

/-- The signature twist intertwines inversion after involution on rational units. -/
theorem realFactorPoint_inverseUnits (x : Aˣ) :
    realFactorPoint D C (D.involution.inverseUnits x) τ =
      (realFactorInvolution D C τ).inverseUnits (realFactorPoint D C x τ) := by
  let _ : Algebra E ℝ := τ.toAlgebra
  apply Units.ext
  funext i
  cases i
  change (realFactorPoint D C (D.involution.inverseUnits x) τ).val () =
    realFactorInvolution D C τ ((realFactorPoint D C x τ)⁻¹).val ()
  have hinv : (realFactorPoint D C x τ)⁻¹ = realFactorPoint D C x⁻¹ τ := by
    unfold realFactorPoint
    rw [_root_.map_inv, _root_.map_inv, Pi.inv_apply]
  rw [hinv]
  unfold realFactorPoint
  rw [realFactorsEquiv_point, realFactorInvolution_apply, realFactorsEquiv_point]
  exact C.compatible τ ((1 : ℝ) ⊗ₜ[E] (x⁻¹ : Aˣ).val)

/-- The signature chart intertwines the adelic twist at its complex place. -/
theorem isRealFactorChart_signaturePlaceChart :
    IsRealFactorChart D C τ vτ (signaturePlaceChart D C τ) := by
  refine ⟨?_, signaturePlaceChart_rational D C τ⟩
  let _ : Algebra F ℂ := (Φ τ).toAlgebra
  let a := complexCompletionChart (Φ τ)
  have hd := denseRange_complexPlace (A := A) vτ a.val a.property.1 a.property.2
  have ht : Continuous (divisionRealPlaceInvolution D vτ) :=
    (atPlace F Gd (.inl vτ)).continuous.comp
      ((continuous_divisionAdelicInvolution D).comp (continuous_ofPlace F Gd (.inl vτ)))
  have h := hd.equalizer ((signaturePlaceChart D C τ).continuous.comp ht)
    ((continuous_inverseUnits (realFactorInvolution D C τ)).comp
      (signaturePlaceChart D C τ).continuous)
  intro x
  refine congr_fun (h ?_) x
  funext q
  change signaturePlaceChart D C τ (divisionRealPlaceInvolution D vτ
      (atPlace F Gd (.inl vτ) (rational F Gd q))) = (realFactorInvolution D C τ).inverseUnits
        (signaturePlaceChart D C τ (atPlace F Gd (.inl vτ) (rational F Gd q)))
  rw [← atPlace_divisionAdelicInvolution_real, twist_rational, signaturePlaceChart_rational,
    signaturePlaceChart_rational, MulEquiv.apply_symm_apply, realFactorPoint_inverseUnits]

open MeasureTheory

attribute [local instance] complexGroup_borelSpace

/-- An associated pair at each signature chart gives associated real factors
for division tests pulled back from the complex groups. -/
theorem hasAssociatedRealFactors_of_signaturePlaceChart
    (S : Finset (Place F)) (fLocal : (j : Place F) → PlaceGroupPoints F Gd j → ℂ)
    (μG : Measure (ComplexGroup n)) [μG.IsHaarMeasure] [μG.IsMulRightInvariant]
    (ηH : ∀ t, Measure (realFactorInvolution D C t).unitary)
    (φ : (E →+* ℝ) → ComplexGroup n → ℂ) (f : ∀ t, (realFactorInvolution D C t).unitary → ℂ)
    (hS : ∀ t, (.inl (NumberField.InfinitePlace.mk (Φ t)) : Place F) ∈ S)
    (hp : ∀ t, fLocal (.inl (NumberField.InfinitePlace.mk (Φ t))) = φ t ∘ signaturePlaceChart D C t)
    (ha : ∀ t, ClozelRealPlace.IsAssociated (realFactorInvolution D C t) μG (ηH t) (φ t) (f t)) :
    HasAssociatedRealFactors D C S fLocal := by
  intro t
  refine ⟨_, signaturePlaceChart D C t, μG, inferInstance, inferInstance, ηH t, f t, hS t,
    isRealFactorChart_signaturePlaceChart D C t, ?_⟩
  rw [hp, Function.comp_assoc, show (signaturePlaceChart D C t) ∘
      (signaturePlaceChart D C t).symm = id from funext (signaturePlaceChart D C t).apply_symm_apply]
  exact ha t

end Langlands.Shimura.HarrisClozel
