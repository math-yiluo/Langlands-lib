import Langlands.Global.Factors.CuspidalPairEisensteinJointRealization
import Langlands.Global.Factors.CuspidalPairEisensteinArchimedeanBridge
import Langlands.Global.Factors.CuspidalPairEisensteinArchimedeanJacquetIntegrand

/-! # The archimedean open cell at all infinite places -/

noncomputable section

universe u

open MeasureTheory NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open scoped ENNReal NNReal Classical

namespace Langlands.Global.CuspidalPairEisenstein

open Langlands.Automorphic InfinitePlaceFamily Langlands.Archimedean Langlands.HarmonicAnalysis
open Langlands.RankinSelberg ArchimedeanPlaceModel ArchimedeanBridge

open private map_openCellUnipotent component_openCellWeyl from
  Langlands.Global.Factors.CuspidalPairEisensteinArchimedeanBridge

variable {F : Type u} [Field F] [NumberField F]

/-! ### Measurable structure of the local fields -/

instance placeFieldMeasurableSpace (i : Index F) : MeasurableSpace (placeField i) := by
  cases i <;> exact inferInstance

instance placeFieldBorelSpace (i : Index F) : BorelSpace (placeField i) := by
  cases i <;> exact inferInstance

instance placeFieldSecondCountable (i : Index F) : SecondCountableTopology (placeField i) := by
  cases i <;> exact inferInstance

instance placeFieldSigmaFinite (i : Index F) (μ : AdditiveHaarMeasure (placeField i)) :
    SigmaFinite μ.measure := by
  cases i <;> infer_instance

/-! ### Adelic elements through their components at the indexed places -/

/-- An adelic element is determined by its finite part and its components at the indexed
infinite places. -/
theorem ext_placeModel {n : ℕ} {g h : AdelicGL F n}
    (hf : AdelicGL.finite F n g = AdelicGL.finite F n h)
    (hi : ∀ i : Index F, (placeModel i).component g = (placeModel i).component h) : g = h := by
  refine ext_components hf fun v => ?_
  have key : ∀ i : Index F, (placeModel i).place = v →
      completionComponent v g = completionComponent v h := by
    rintro i rfl
    apply Matrix.GeneralLinearGroup.ext
    intro a b
    apply (placeModel i).ringEquiv.injective
    exact congrArg (fun x : Langlands.GeneralLinear n (placeField i) => x a b) (hi i)
  by_cases hv : v.IsReal
  · exact key (.inl ⟨v, hv⟩) rfl
  · exact key (.inr ⟨v, not_isReal_iff_isComplex.mp hv⟩) rfl

/-- The component of an element with identity infinite part is the identity. -/
theorem component_ofFinite {n : ℕ} (i : Index F) (x : FiniteAdelicGL F n) :
    (placeModel i).component (AdelicGL.ofFinite F n x) = 1 := by
  apply Matrix.GeneralLinearGroup.ext
  intro a b
  change (placeModel i).ringEquiv
    ((AdelicGL.infinite F n (AdelicGL.ofFinite F n x) : Matrix (Fin n) (Fin n) (InfiniteAdeles F))
      a b (placeModel i).place) = _
  rw [AdelicGL.infinite_ofFinite]
  change (placeModel i).ringEquiv ((1 : Matrix (Fin n) (Fin n) (InfiniteAdeles F)) a b
    (placeModel i).place) = (1 : Matrix (Fin n) (Fin n) (placeField i)) a b
  by_cases hab : a = b
  · subst hab
    simp only [Matrix.one_apply_eq]
    exact map_one (placeModel i).ringEquiv
  · simp only [Matrix.one_apply_ne hab]
    exact map_zero (placeModel i).ringEquiv

/-- Every adelic element is the joint inclusion of its components at the infinite places times
its finite part. -/
theorem jointInclusion_components_mul_ofFinite {n : ℕ} (g : AdelicGL F n) :
    jointInclusion n (fun i => (placeModel i).component g) *
      AdelicGL.ofFinite F n (AdelicGL.finite F n g) = g := by
  refine ext_placeModel ?_ fun i => ?_
  · rw [map_mul, finite_jointInclusion, AdelicGL.finite_ofFinite, one_mul]
  · rw [map_mul, component_jointInclusion, component_ofFinite, mul_one]

/-! ### Archimedean matrices at the indexed places -/

/-- The coordinate of an infinite adele at an indexed infinite place. -/
def placeCoordinate : (i : Index F) → InfiniteAdeles F → placeField i
  | .inl v, x => (InfiniteAdeleRing.ringEquiv_mixedSpace F x).1 v
  | .inr v, x => (InfiniteAdeleRing.ringEquiv_mixedSpace F x).2 v

/-- The infinite adele with prescribed coordinates at the indexed infinite places. -/
def ofPlaceCoordinates (x : ∀ i : Index F, placeField i) : InfiniteAdeles F :=
  (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (fun v => x (.inl v), fun v => x (.inr v))

theorem placeCoordinate_ofPlaceCoordinates (x : ∀ i : Index F, placeField i) (i : Index F) :
    placeCoordinate i (ofPlaceCoordinates x) = x i := by
  cases i with
  | inl v =>
    change (InfiniteAdeleRing.ringEquiv_mixedSpace F
      ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm _)).1 v = _
    rw [RingEquiv.apply_symm_apply]
  | inr v =>
    change (InfiniteAdeleRing.ringEquiv_mixedSpace F
      ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm _)).2 v = _
    rw [RingEquiv.apply_symm_apply]

theorem ofPlaceCoordinates_placeCoordinate (x : InfiniteAdeles F) :
    ofPlaceCoordinates (fun i => placeCoordinate i x) = x :=
  (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm_apply_apply x

/-- The coordinate of `ofPlaceCoordinates x` read through the place model of `i` is `x i`. -/
theorem ringEquiv_ofPlaceCoordinates (x : ∀ i : Index F, placeField i) (i : Index F) :
    (placeModel i).ringEquiv (ofPlaceCoordinates x (placeModel i).place) = x i := by
  cases i with
  | inl v =>
    change ringEquivRealOfIsReal v.2
      ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm _ v.1) = _
    rw [infiniteAdeleCoordinates_symm_real F _ v.1 v.2, RingEquiv.apply_symm_apply]
  | inr v =>
    change ringEquivComplexOfIsComplex v.2
      ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm _ v.1) = _
    rw [infiniteAdeleCoordinates_symm_complex F _ v.1 v.2, RingEquiv.apply_symm_apply]

theorem continuous_ofPlaceCoordinates :
    Continuous (ofPlaceCoordinates : (∀ i : Index F, placeField i) → InfiniteAdeles F) :=
  (continuous_infiniteAdeleCoordinates_symm F).comp
    ((continuous_pi fun v => continuous_apply (Sum.inl v)).prodMk
      (continuous_pi fun v => continuous_apply (Sum.inr v)))

theorem continuous_placeCoordinate (i : Index F) :
    Continuous (placeCoordinate (F := F) i) := by
  cases i with
  | inl v =>
    exact (continuous_apply v).comp (continuous_fst.comp (continuous_infiniteAdeleCoordinates F))
  | inr v =>
    exact (continuous_apply v).comp (continuous_snd.comp (continuous_infiniteAdeleCoordinates F))

variable (r t : ℕ)

/-- Assemble a family of rectangular matrices at the indexed infinite places into one archimedean
matrix. -/
def jointMatrix :
    (∀ i : Index F, Matrix (Fin (t + 1)) (Fin (r + 1)) (placeField i)) ≃ₜ+
      Matrix (Fin (t + 1)) (Fin (r + 1)) (InfiniteAdeles F) where
  toFun X a b := ofPlaceCoordinates fun i => X i a b
  invFun Y i a b := placeCoordinate i (Y a b)
  left_inv X := by
    funext i a b
    exact placeCoordinate_ofPlaceCoordinates (fun i => X i a b) i
  right_inv Y := by
    funext a b
    exact ofPlaceCoordinates_placeCoordinate (Y a b)
  map_add' X Y := by
    funext a b
    show ofPlaceCoordinates (fun i => X i a b + Y i a b) =
      ofPlaceCoordinates (fun i => X i a b) + ofPlaceCoordinates (fun i => Y i a b)
    exact (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm.map_add
      (fun v => X (.inl v) a b, fun v => X (.inr v) a b)
      (fun v => Y (.inl v) a b, fun v => Y (.inr v) a b)
  continuous_toFun := by
    refine continuous_pi fun a => continuous_pi fun b => ?_
    exact continuous_ofPlaceCoordinates.comp
      (continuous_pi fun i => (continuous_apply_apply a b).comp (continuous_apply i))
  continuous_invFun := by
    refine continuous_pi fun i => continuous_pi fun a => continuous_pi fun b => ?_
    exact (continuous_placeCoordinate i).comp (continuous_apply_apply a b)

variable {r t}

theorem jointMatrix_apply (X : ∀ i : Index F, Matrix (Fin (t + 1)) (Fin (r + 1)) (placeField i))
    (a : Fin (t + 1)) (b : Fin (r + 1)) :
    jointMatrix r t X a b = ofPlaceCoordinates fun i => X i a b :=
  rfl

/-- The component at the indexed place `i` of the open-cell unipotent element of an assembled
archimedean matrix is the local open-cell unipotent element of the matrix at `i`. -/
theorem component_openCellUnipotent_jointMatrix
    (X : ∀ i : Index F, Matrix (Fin (t + 1)) (Fin (r + 1)) (placeField i)) (i : Index F) :
    (placeModel i).component (openCellUnipotent F r t (archimedeanMatrix F r t (jointMatrix r t X))) =
      LocalJacquet.openCellUnipotent (placeField i) r t (X i) := by
  let P := placeModel (F := F) i
  let f : Adeles F →+* placeField i :=
    P.ringEquiv.toRingHom.comp ((evaluate P.place).comp
      (RingHom.fst (InfiniteAdeleRing F) (FiniteAdeles F)))
  change Matrix.GeneralLinearGroup.map f
    (openCellUnipotent F r t (archimedeanMatrix F r t (jointMatrix r t X))) = _
  have hX : (archimedeanMatrix F r t (jointMatrix r t X)).map f = X i := by
    apply Matrix.ext
    intro a b
    exact ringEquiv_ofPlaceCoordinates (fun i => X i a b) i
  rw [map_openCellUnipotent (r := r) (t := t) f, hX]
  rfl

/-- The open-cell point `w u'(X) g` for an assembled archimedean matrix `X`: its components at the
indexed places are `w u'(X_i) g_i`, and its finite part is that of `w g`. -/
theorem openCell_jointMatrix (X : ∀ i : Index F, Matrix (Fin (t + 1)) (Fin (r + 1)) (placeField i))
    (g : AdelicGL F (r + t + 2)) :
    openCellWeyl F r t * openCellUnipotent F r t (archimedeanMatrix F r t (jointMatrix r t X)) * g =
      jointInclusion (r + t + 2) (fun i => LocalJacquet.openCellWeyl (placeField i) r t *
          LocalJacquet.openCellUnipotent (placeField i) r t (X i) * (placeModel i).component g) *
        AdelicGL.ofFinite F (r + t + 2) (AdelicGL.finite F (r + t + 2) (openCellWeyl F r t * g)) := by
  refine (jointInclusion_components_mul_ofFinite _).symm.trans ?_
  congr 2
  · funext i
    rw [map_mul, map_mul, component_openCellWeyl (placeModel i),
      component_openCellUnipotent_jointMatrix]
  · simp only [map_mul, ArchimedeanJacquet.finite_openCellUnipotent_archimedeanMatrix, mul_one]

/-! ### Haar measures -/

local notation "MatInf" => Matrix (Fin (t + 1)) (Fin (r + 1)) (InfiniteAdeles F)
set_option quotPrecheck false in
local notation "MatPlaces" => ∀ i : Index F, Matrix (Fin (t + 1)) (Fin (r + 1)) (placeField i)

private local instance : MeasurableSpace MatInf := borel _
private local instance : BorelSpace MatInf := ⟨rfl⟩
private local instance : SecondCountableTopology (InfiniteAdeles F) :=
  infiniteAdeles_secondCountableTopology F
private local instance : SecondCountableTopology MatInf :=
  inferInstanceAs (SecondCountableTopology (Fin (t + 1) → Fin (r + 1) → InfiniteAdeles F))
private local instance : LocallyCompactSpace MatInf :=
  inferInstanceAs (LocallyCompactSpace (Fin (t + 1) → Fin (r + 1) → InfiniteAdeles F))
private local instance (i : Index F) :
    SecondCountableTopology (Matrix (Fin (t + 1)) (Fin (r + 1)) (placeField i)) :=
  inferInstanceAs (SecondCountableTopology (Fin (t + 1) → Fin (r + 1) → placeField i))

private local instance : (archimedeanOpenCellHaar F r t).IsAddHaarMeasure := by
  unfold archimedeanOpenCellHaar
  infer_instance

variable (r t) in
/-- The product, over the indexed infinite places, of the entrywise product measures of chosen
additive Haar measures on the local fields. -/
def jointCellMeasure (μ : ∀ i : Index F, AdditiveHaarMeasure (placeField i)) : Measure MatPlaces :=
  Measure.pi fun i => rectangularMeasure (μ i) (t + 1) (r + 1)

private local instance (μ : ∀ i : Index F, AdditiveHaarMeasure (placeField i)) (i : Index F) :
    (rectangularMeasure (μ i) (t + 1) (r + 1)).IsAddHaarMeasure := by
  unfold rectangularMeasure
  have (_ : Fin (t + 1)) :
      (Measure.pi fun _ : Fin (r + 1) => (μ i).measure).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure _
  exact Measure.pi.isAddHaarMeasure _

private local instance (μ : ∀ i : Index F, AdditiveHaarMeasure (placeField i)) (i : Index F) :
    SigmaFinite (rectangularMeasure (μ i) (t + 1) (r + 1)) := by
  have := placeFieldSigmaFinite i (μ i)
  have : ∀ _ : Fin (t + 1), SigmaFinite (Measure.pi fun _ : Fin (r + 1) => (μ i).measure) :=
    fun _ => Measure.pi.sigmaFinite _
  exact Measure.pi.sigmaFinite _

private local instance (μ : ∀ i : Index F, AdditiveHaarMeasure (placeField i)) :
    (jointCellMeasure r t μ).IsAddHaarMeasure := by
  unfold jointCellMeasure
  exact Measure.pi.isAddHaarMeasure _

variable (r t) in
/-- `jointMatrix` as a measurable equivalence. -/
def jointMatrixMeasurableEquiv : MatPlaces ≃ᵐ MatInf :=
  (jointMatrix (F := F) r t).toHomeomorph.toMeasurableEquiv

private local instance (μ : ∀ i : Index F, AdditiveHaarMeasure (placeField i)) :
    ((jointCellMeasure r t μ).map (jointMatrixMeasurableEquiv (F := F) r t)).IsAddHaarMeasure :=
  ContinuousAddEquiv.isAddHaarMeasure_map _ (jointMatrix (F := F) r t)

variable (r t) in
/-- The ratio of `archimedeanOpenCellHaar` to the image under `jointMatrix` of the product of the
local measures. -/
def jointCellFactor (μ : ∀ i : Index F, AdditiveHaarMeasure (placeField i)) : ℝ≥0 :=
  Measure.addHaarScalarFactor (archimedeanOpenCellHaar F r t)
    ((jointCellMeasure r t μ).map (jointMatrixMeasurableEquiv (F := F) r t))

theorem jointCellFactor_pos (μ : ∀ i : Index F, AdditiveHaarMeasure (placeField i)) :
    0 < jointCellFactor r t μ :=
  Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _

theorem archimedeanOpenCellHaar_eq_smul_map (μ : ∀ i : Index F, AdditiveHaarMeasure (placeField i)) :
    archimedeanOpenCellHaar F r t =
      (jointCellFactor r t μ : ℝ≥0∞) •
        (jointCellMeasure r t μ).map (jointMatrixMeasurableEquiv (F := F) r t) :=
  Measure.isAddLeftInvariant_eq_smul _ _

/-- **Change of variables to the indexed places.** The integral for `archimedeanOpenCellHaar` is
`jointCellFactor` times the integral over the families of local matrices. -/
theorem integral_archimedeanOpenCellHaar (μ : ∀ i : Index F, AdditiveHaarMeasure (placeField i))
    (G : MatInf → ℂ) :
    ∫ x, G x ∂archimedeanOpenCellHaar F r t =
      (jointCellFactor r t μ : ℝ) • ∫ X, G (jointMatrix r t X) ∂jointCellMeasure r t μ := by
  rw [archimedeanOpenCellHaar_eq_smul_map μ, integral_smul_measure, integral_map_equiv]
  rfl

/-- Integrability for `archimedeanOpenCellHaar` passes to the families of local matrices. -/
theorem integrable_comp_jointMatrix (μ : ∀ i : Index F, AdditiveHaarMeasure (placeField i))
    {G : MatInf → ℂ} (hG : Integrable G (archimedeanOpenCellHaar F r t)) :
    Integrable (fun X => G (jointMatrix r t X)) (jointCellMeasure r t μ) := by
  rw [archimedeanOpenCellHaar_eq_smul_map μ] at hG
  have h := (integrable_smul_measure (ENNReal.coe_ne_zero.mpr (jointCellFactor_pos μ).ne')
    ENNReal.coe_ne_top).mp hG
  exact (integrable_map_equiv _ _).mp h

/-- Almost-everywhere properties for `archimedeanOpenCellHaar` pass to the families of local
matrices. -/
theorem ae_jointMatrix (μ : ∀ i : Index F, AdditiveHaarMeasure (placeField i)) {p : MatInf → Prop}
    (hp : ∀ᵐ x ∂archimedeanOpenCellHaar F r t, p x) :
    ∀ᵐ X ∂jointCellMeasure r t μ, p (jointMatrix r t X) := by
  rw [archimedeanOpenCellHaar_eq_smul_map μ] at hp
  have hp' := (Measure.ae_ennreal_smul_measure_iff
    (ENNReal.coe_ne_zero.mpr (jointCellFactor_pos μ).ne')).mp hp
  exact (jointMatrixMeasurableEquiv (F := F) r t).measurableEmbedding.ae_map_iff.mp hp'

end Langlands.Global.CuspidalPairEisenstein
