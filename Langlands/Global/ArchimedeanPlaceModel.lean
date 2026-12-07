import Langlands.Global.AdelicBlockParabolicPlaceNorm
import Langlands.Global.AdelicGLInverseTranspose
import Langlands.Global.AdelicGLStandardCompact
import Langlands.Global.ArchimedeanPlaceRestriction
import Langlands.Representation.Archimedean.GeneralLinear
import Langlands.HarmonicAnalysis.FieldTransport

/-! # The general linear group at a single infinite place -/

noncomputable section

universe u

open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open scoped Classical ContDiff Manifold Matrix.Norms.Operator NNReal

namespace Langlands.Global

open ArchimedeanGL Langlands.GeneralLinear Langlands.Archimedean
open RankinSelbergGlobal Langlands.HarmonicAnalysis
open AdelicBlockDeterminantCharacter

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The real or complex chart of an infinite place, with its scalar field retained in the type. -/
inductive ArchimedeanPlaceModel (F : Type u) [Field F] : (K : Type) → [RCLike K] → Type u
  | ofIsReal {w : InfinitePlace F} (hw : w.IsReal) : ArchimedeanPlaceModel F ℝ
  | ofIsComplex {w : InfinitePlace F} (hw : w.IsComplex) : ArchimedeanPlaceModel F ℂ

namespace ArchimedeanPlaceModel

variable {F : Type u} [Field F] {K : Type} [RCLike K]

/-- The infinite place underlying the real or complex chart. -/
def place : ArchimedeanPlaceModel F K → InfinitePlace F
  | .ofIsReal (w := w) _ => w
  | .ofIsComplex (w := w) _ => w

/-- Any infinite place has its real or complex chart. -/
theorem exists_model (w : InfinitePlace F) :
    (∃ P : ArchimedeanPlaceModel F ℝ, P.place = w) ∨
      (∃ P : ArchimedeanPlaceModel F ℂ, P.place = w) := by
  by_cases hw : w.IsReal
  · exact Or.inl ⟨.ofIsReal hw, rfl⟩
  · exact Or.inr ⟨.ofIsComplex (not_isReal_iff_isComplex.mp hw), rfl⟩

variable (P : ArchimedeanPlaceModel F K)

/-- The chosen completion coordinates agree with the coordinates of the mixed space. -/
def ringEquiv : P.place.Completion ≃+* K :=
  match P with
  | .ofIsReal hw => ringEquivRealOfIsReal hw
  | .ofIsComplex hw => ringEquivComplexOfIsComplex hw

/-- Completion coordinates preserve the norm before raising it to the place multiplicity. -/
theorem isometry_ringEquiv : Isometry P.ringEquiv := by
  cases P with
  | ofIsReal hw => exact (isometryEquivRealOfIsReal hw).isometry
  | ofIsComplex hw => exact (isometryEquivComplexOfIsComplex hw).isometry

/-- The inverse chart is also isometric. -/
theorem isometry_ringEquiv_symm : Isometry P.ringEquiv.symm := by
  cases P with
  | ofIsReal hw => exact (isometryEquivRealOfIsReal hw).symm.isometry
  | ofIsComplex hw => exact (isometryEquivComplexOfIsComplex hw).symm.isometry

/-- Push forward a regular Haar measure from the completion to the model field. -/
def haarMeasureEquiv [MeasurableSpace P.place.Completion] [BorelSpace P.place.Completion]
    [MeasurableSpace K] [BorelSpace K] :
    AdditiveHaarMeasure P.place.Completion ≃ AdditiveHaarMeasure K :=
  FieldTransport.haarMeasureEquiv P.ringEquiv P.isometry_ringEquiv.continuous
    P.isometry_ringEquiv_symm.continuous

@[simp] theorem norm_ringEquiv (x : P.place.Completion) : ‖P.ringEquiv x‖ = ‖x‖ :=
  P.isometry_ringEquiv.norm_map_of_map_zero (map_zero _) x

/-- The place multiplicity is the dimension of its scalar field over the reals. -/
theorem mult_eq_finrank : P.place.mult = Module.finrank ℝ K := by
  cases P with
  | ofIsReal hw => exact hw.mult_eq_one.trans (Module.finrank_self ℝ).symm
  | ofIsComplex hw => exact hw.mult_eq_two.trans Complex.finrank_real_complex.symm

/-- Insert a matrix into the chosen factor in the mixed real and complex group coordinates. -/
def mixedInclusion (n : ℕ) : Langlands.GeneralLinear n K →* ArchimedeanGL F n :=
  match P with
  | .ofIsReal hw => realPlaceGL F n ⟨_, hw⟩
  | .ofIsComplex hw => complexPlaceGL F n ⟨_, hw⟩

/-- The ring homomorphism evaluating an infinite adele at a specified place. -/
abbrev evaluate (v : InfinitePlace F) : InfiniteAdeleRing F →+* v.Completion :=
  Pi.evalRingHom (fun w : InfinitePlace F => w.Completion) v

variable [NumberField F] {n : ℕ}

/-- Insert a local invertible matrix with identity components away from the chosen place. -/
def inclusion (n : ℕ) : Langlands.GeneralLinear n K →* AdelicGL F n :=
  (AdelicGL.ofInfinite F n).toMonoidHom.comp
    ((archimedeanGLCoordinates F n).symm.toMonoidHom.comp (P.mixedInclusion n))

/-- Read the completion component of an adelic invertible matrix. -/
def completionComponent (v : InfinitePlace F) : AdelicGL F n →* Langlands.GeneralLinear n v.Completion :=
  (Matrix.GeneralLinearGroup.map (evaluate v)).comp (AdelicGL.infinite F n).toMonoidHom

/-- Read the local group component in the real or complex coordinates of the place. -/
def component : AdelicGL F n →* Langlands.GeneralLinear n K :=
  (Matrix.GeneralLinearGroup.map P.ringEquiv.toRingHom).comp (completionComponent P.place)

@[simp] theorem finite_inclusion (g : Langlands.GeneralLinear n K) :
    AdelicGL.finite F n (P.inclusion n g) = 1 :=
  AdelicGL.finite_ofInfinite F n _

@[simp] theorem coordinates_infinite_inclusion (g : Langlands.GeneralLinear n K) :
    archimedeanGLCoordinates F n (AdelicGL.infinite F n (P.inclusion n g)) = P.mixedInclusion n g := by
  change archimedeanGLCoordinates F n
    (AdelicGL.infinite F n (AdelicGL.ofInfinite F n ((archimedeanGLCoordinates F n).symm _))) = _
  rw [AdelicGL.infinite_ofInfinite, ContinuousMulEquiv.apply_symm_apply]

private theorem infinite_inclusion_apply (g : Langlands.GeneralLinear n K) (i j : Fin n) :
    AdelicGL.infinite F n (P.inclusion n g) i j =
      (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (P.mixedInclusion n g i j) := by
  change (AdelicGL.infinite F n (AdelicGL.ofInfinite F n _)) i j = _
  rw [AdelicGL.infinite_ofInfinite]
  rfl

/-- The local component of an inserted matrix is the original matrix. -/
@[simp] theorem component_inclusion (g : Langlands.GeneralLinear n K) :
    P.component (P.inclusion n g) = g := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  change P.ringEquiv (AdelicGL.infinite F n (P.inclusion n g) i j P.place) = g i j
  rw [P.infinite_inclusion_apply]
  cases P with
  | ofIsReal hw =>
    erw [infiniteAdeleCoordinates_symm_real F _ _ hw]
    let w : {v : InfinitePlace F // v.IsReal} := ⟨_, hw⟩
    change (ringEquivRealOfIsReal hw) ((ringEquivRealOfIsReal hw).symm
      ((Pi.mulSingle w g : {v : InfinitePlace F // v.IsReal} → Langlands.GeneralLinear n ℝ)
        w i j)) = g i j
    rw [RingEquiv.apply_symm_apply, Pi.mulSingle_eq_same]
  | ofIsComplex hw =>
    erw [infiniteAdeleCoordinates_symm_complex F _ _ hw]
    let w : {v : InfinitePlace F // v.IsComplex} := ⟨_, hw⟩
    change (ringEquivComplexOfIsComplex hw) ((ringEquivComplexOfIsComplex hw).symm
      ((Pi.mulSingle w g : {v : InfinitePlace F // v.IsComplex} → Langlands.GeneralLinear n ℂ)
        w i j)) = g i j
    rw [RingEquiv.apply_symm_apply, Pi.mulSingle_eq_same]

/-- At every other infinite place an inserted matrix has identity component. -/
theorem completionComponent_inclusion_of_ne (g : Langlands.GeneralLinear n K)
    {v : InfinitePlace F} (hv : v ≠ P.place) : completionComponent v (P.inclusion n g) = 1 := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  change AdelicGL.infinite F n (P.inclusion n g) i j v = (1 : Langlands.GeneralLinear n v.Completion) i j
  rw [P.infinite_inclusion_apply]
  by_cases hr : v.IsReal
  · erw [infiniteAdeleCoordinates_symm_real F _ v hr]
    cases P with
    | ofIsReal hw =>
      let w : {v : InfinitePlace F // v.IsReal} := ⟨_, hw⟩
      change (ringEquivRealOfIsReal hr).symm
        ((Pi.mulSingle w g : {v : InfinitePlace F // v.IsReal} → Langlands.GeneralLinear n ℝ)
          ⟨v, hr⟩ i j) = _
      rw [Pi.mulSingle_eq_of_ne (fun h => hv (congrArg Subtype.val h))]
      simp only [Units.val_one, Matrix.one_apply]
      split_ifs <;> simp
    | ofIsComplex hw =>
      change (ringEquivRealOfIsReal hr).symm ((1 : Matrix (Fin n) (Fin n) ℝ) i j) = _
      simp only [Units.val_one, Matrix.one_apply]
      split_ifs <;> simp
  · have hc : v.IsComplex := not_isReal_iff_isComplex.mp hr
    erw [infiniteAdeleCoordinates_symm_complex F _ v hc]
    cases P with
    | ofIsReal hw =>
      change (ringEquivComplexOfIsComplex hc).symm ((1 : Matrix (Fin n) (Fin n) ℂ) i j) = _
      simp only [Units.val_one, Matrix.one_apply]
      split_ifs <;> simp
    | ofIsComplex hw =>
      let w : {v : InfinitePlace F // v.IsComplex} := ⟨_, hw⟩
      change (ringEquivComplexOfIsComplex hc).symm
        ((Pi.mulSingle w g : {v : InfinitePlace F // v.IsComplex} → Langlands.GeneralLinear n ℂ)
          ⟨v, hc⟩ i j) = _
      rw [Pi.mulSingle_eq_of_ne (fun h => hv (congrArg Subtype.val h))]
      simp only [Units.val_one, Matrix.one_apply]
      split_ifs <;> simp

/-- Equality of the finite components and of all infinite components gives adelic equality. -/
theorem ext_components {g h : AdelicGL F n} (hf : AdelicGL.finite F n g = AdelicGL.finite F n h)
    (hi : ∀ v : InfinitePlace F, completionComponent v g = completionComponent v h) : g = h := by
  apply (AdelicGL.split F n).injective
  refine Prod.ext ?_ hf
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  funext v
  exact congrArg (fun a : Langlands.GeneralLinear n v.Completion => a i j) (hi v)

/-- Replace only the component at the indicated place by the identity. -/
def offPlace (g : AdelicGL F n) : AdelicGL F n := (P.inclusion n (P.component g))⁻¹ * g

@[simp] theorem component_offPlace (g : AdelicGL F n) : P.component (P.offPlace g) = 1 := by
  simp [offPlace]

/-- Reassemble an element from its local component and its component away from the place. -/
theorem inclusion_mul_offPlace (g : AdelicGL F n) : P.inclusion n (P.component g) * P.offPlace g = g := by
  simp [offPlace, ← mul_assoc]

/-- Matrices supported at the place commute with adelic elements having identity there. -/
theorem commute_inclusion {h : AdelicGL F n} (hh : P.component h = 1) (g : Langlands.GeneralLinear n K) :
    Commute (P.inclusion n g) h := by
  apply ext_components
  · simp
  · intro v
    simp only [map_mul]
    by_cases hv : v = P.place
    · subst v
      have he : completionComponent P.place h = 1 := by
        apply Matrix.GeneralLinearGroup.ext
        intro i j
        apply P.ringEquiv.injective
        have he := congrArg (fun a : Langlands.GeneralLinear n K => a i j) hh
        change P.ringEquiv (completionComponent P.place h i j) = _ at he
        simpa [Matrix.one_apply] using he
      rw [he, one_mul, mul_one]
    · rw [P.completionComponent_inclusion_of_ne g hv, one_mul, mul_one]

/-- Inserting a local matrix multiplies the normalized determinant by its local absolute value. -/
theorem determinantNorm_inclusion (g : Langlands.GeneralLinear n K) :
    ((determinantNorm F n (P.inclusion n g) : ℝ≥0) : ℝ) = ‖g.val.det‖ ^ Module.finrank ℝ K := by
  cases P with
  | ofIsReal hw =>
    change ((determinantNorm F n (AdelicGL.realPlaceInclusion F n ⟨_, hw⟩ g) : ℝ≥0) : ℝ) = _
    rw [coe_determinantNorm_realPlaceInclusion, Module.finrank_self, pow_one, Real.norm_eq_abs]
  | ofIsComplex hw =>
    change ((determinantNorm F n (AdelicGL.complexPlaceInclusion F n ⟨_, hw⟩ g) : ℝ≥0) : ℝ) = _
    rw [coe_determinantNorm_complexPlaceInclusion, Complex.finrank_real_complex]

/-- The local orthogonal or unitary subgroup maps into the standard adelic compact subgroup. -/
theorem inclusion_mem_standardCompact {g : Langlands.GeneralLinear n K} (hg : g ∈ unitaryCompact K n) :
    P.inclusion n g ∈ PrimitiveAdelicHeight.standardCompact F n := by
  apply (PrimitiveAdelicHeight.mem_standardCompact_iff F n _).2
  refine ⟨?_, by rw [P.finite_inclusion]; exact (FiniteAdelicGL.standardIntegral F n).one_mem⟩
  have he := P.coordinates_infinite_inclusion g
  cases P with
  | ofIsReal hw =>
    let k : Matrix.unitaryGroup (Fin n) ℝ := ⟨g.val, hg⟩
    have hk : Unitary.toUnits k = g := Units.ext rfl
    rw [← hk] at he ⊢
    rw [show (ofIsReal hw : ArchimedeanPlaceModel F ℝ).mixedInclusion n (Unitary.toUnits k) =
        realPlaceGL F n ⟨_, hw⟩ (Unitary.toUnits k) from rfl, realPlaceGL_unitary] at he
    rw [(archimedeanGLCoordinates F n).injective he]
    exact (realPlaceCompactInclusion F n ⟨_, hw⟩ k).property
  | ofIsComplex hw =>
    let k : Matrix.unitaryGroup (Fin n) ℂ := ⟨g.val, hg⟩
    have hk : Unitary.toUnits k = g := Units.ext rfl
    rw [← hk] at he ⊢
    rw [show (ofIsComplex hw : ArchimedeanPlaceModel F ℂ).mixedInclusion n (Unitary.toUnits k) =
        complexPlaceGL F n ⟨_, hw⟩ (Unitary.toUnits k) from rfl, complexPlaceGL_unitary] at he
    rw [(archimedeanGLCoordinates F n).injective he]
    exact (complexPlaceCompactInclusion F n ⟨_, hw⟩ k).property

/-- Insertion into the mixed group is smooth in its real manifold structure. -/
theorem contMDiff_mixedInclusion :
    ContMDiff (matrixModel K n) 𝓘(ℝ, ArchimedeanMatrix F n) ∞ (P.mixedInclusion n) := by
  cases P with
  | ofIsReal hw => exact contMDiff_realPlaceGL ⟨_, hw⟩
  | ofIsComplex hw => exact contMDiff_complexPlaceGL ⟨_, hw⟩

end ArchimedeanPlaceModel

end Langlands.Global
