import Langlands.Representation.GLHighestWeight.DeterminantTwistDerivative
import Langlands.Representation.Archimedean.MatrixTensorFiniteVectors
import Langlands.Shimura.Unitary.HarrisUnitaryExpGK
import Langlands.Shimura.Unitary.DefinitePositivity
import Langlands.GroupScheme.MatrixRepresentationDenseCompact
import Langlands.Group.StarPolarRealization
import Langlands.Representation.Plancherel.FiniteMatrixOpennessProof
import Langlands.Representation.Unitary.UnitarizabilityContinuationProof

/-! # The compact places of the Harris norm-one group through a highest-weight model

See the paired Markdown.
-/

noncomputable section

open Matrix Langlands.Representation.GLHighestWeight Langlands.Archimedean

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Representation.GLHighestWeight

variable {J : Type*} [Fintype J] [DecidableEq J] {n : ℕ} (e : J → Fin n → ℕ) (c : J → ℤ)

/-- The determinant-twisted model depends continuously on the tuple of invertible matrices. -/
theorem continuous_hwTwist : Continuous (hwTwist (S := ℂ) e c) := by
  have hval : Continuous fun g : J → GeneralLinearGroup (Fin n) ℂ => (hwTwist e c g).val := by
    apply continuous_matrix
    intro j l
    have hfun : (fun g : J → GeneralLinearGroup (Fin n) ℂ => (hwTwist e c g).val j l) =
        fun g => (∏ i, (g i).val.det ^ c i) *
          MvPolynomial.aeval (fun v : Var J n => (g v.1).val v.2.1 v.2.2) (hwMatrix e j l) :=
      funext fun g => hwTwist_val_apply e c g j l
    rw [hfun]
    refine (continuous_finsetProd _ fun i _ => ?_).mul ?_
    · exact (Units.continuous_val.comp (continuous_apply i)).matrix_det.zpow₀ (c i)
        fun g => Or.inl ((Matrix.isUnit_iff_isUnit_det _).mp (g i).isUnit).ne_zero
    · simp_rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map]
      exact (MvPolynomial.continuous_eval _).comp (continuous_pi fun v : Var J n =>
        (Units.continuous_val.comp (continuous_apply v.1)).matrix_elem v.2.1 v.2.2)
  refine Units.continuous_iff.mpr ⟨hval, (hval.comp continuous_inv).congr fun g => ?_⟩
  change (hwTwist e c g⁻¹).val = ((hwTwist e c g)⁻¹).val
  rw [map_inv]

end Langlands.Representation.GLHighestWeight

namespace Langlands.Shimura

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I] {d : I}

local notation "G" => HarrisUnitaryGroup n I d
local notation "I₀" => {i : I // i ≠ d}
local notation "U" => Matrix.unitaryGroup (Fin n) ℂ
local notation "L" => HarrisUnitaryLieAlgebra n I

omit [Fintype I] in
/-- At a place other than the distinguished one, the coordinate of a norm-one element is a
unitary matrix. -/
theorem harrisUnitary_coord_mem_unitaryGroup (g : G) (i : I₀) :
    g.val.val i.val ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  have h := congrFun ((AlgebraInvolution.mem_unitary_iff _ _).mp g.property) i.val
  change g.val.val i.val *
    signatureAdjoint n (if i.val = d then n - 1 else n) (g.val.val i.val) = 1 at h
  rw [ite_eq_right i.property, signatureAdjoint_self_apply] at h
  exact Matrix.mem_unitaryGroup_iff.mpr h

/-- The coordinates of a norm-one element at the places other than the distinguished one. -/
def harrisCompactPlaceUnitary : G →* (I₀ → U) where
  toFun g i := ⟨g.val.val i.val, harrisUnitary_coord_mem_unitaryGroup g i⟩
  map_one' := rfl
  map_mul' _ _ := funext fun _ => Subtype.ext rfl

omit [Fintype I] in
theorem continuous_harrisCompactPlaceUnitary :
    Continuous (harrisCompactPlaceUnitary (n := n) (I := I) (d := d)) :=
  continuous_pi fun i => ((continuous_apply i.val).comp
    (Units.continuous_val.comp continuous_subtype_val)).subtype_mk _

/-- The coordinates at the places other than the distinguished one, as invertible matrices. -/
def harrisCompactPlaceUnits : G →* (I₀ → GeneralLinearGroup (Fin n) ℂ) :=
  (MonoidHom.pi fun i => Unitary.toUnits.comp (Pi.evalMonoidHom (fun _ : I₀ => U) i)).comp
    harrisCompactPlaceUnitary

omit [Fintype I] in
@[simp] theorem harrisCompactPlaceUnits_val (g : G) (i : I₀) :
    (harrisCompactPlaceUnits g i).val = g.val.val i.val :=
  rfl

omit [Fintype I] [DecidableEq I] in
private theorem continuous_toUnits_pi :
    Continuous (MonoidHom.pi fun i => Unitary.toUnits.comp (Pi.evalMonoidHom (fun _ : I₀ => U) i)) := by
  have hι : Continuous (Unitary.toUnits : U → GeneralLinearGroup (Fin n) ℂ) := by
    rw [Units.continuous_iff]
    exact ⟨continuous_subtype_val,
      (continuous_star.comp continuous_subtype_val).congr fun _ => rfl⟩
  exact continuous_pi fun i => hι.comp (continuous_apply i)

omit [Fintype I] in
theorem continuous_harrisCompactPlaceUnits :
    Continuous (harrisCompactPlaceUnits (n := n) (I := I) (d := d)) :=
  continuous_toUnits_pi.comp continuous_harrisCompactPlaceUnitary

variable (e : {i : I // i ≠ d} → Fin n → ℕ) (c : {i : I // i ≠ d} → ℤ)

local notation "N" => Matrix (Fin (hwDim e)) (Fin (hwDim e)) ℂ

private theorem exists_unitary_conj_hwTwist :
    ∃ Q : GeneralLinearGroup (Fin (hwDim e)) ℂ, ∀ u : I₀ → U,
      (Q * hwTwist e c (MonoidHom.pi (fun i => Unitary.toUnits.comp
        (Pi.evalMonoidHom (fun _ : I₀ => U) i)) u) * Q⁻¹).val ∈
        Matrix.unitaryGroup (Fin (hwDim e)) ℂ := by
  let η : (I₀ → U) →* GeneralLinearGroup (Fin (hwDim e)) ℂ :=
    (hwTwist e c).comp (MonoidHom.pi fun i => Unitary.toUnits.comp
      (Pi.evalMonoidHom (fun _ : I₀ => U) i))
  have hη : Continuous η := (continuous_hwTwist e c).comp continuous_toUnits_pi
  let : CompactSpace U :=
    isCompact_iff_compactSpace.mp Langlands.Group.StarPolarCyclic.isCompact_unitaryGroup
  obtain ⟨H, hpos, hH⟩ := Langlands.Group.DenseCompactForm.exists_posDef_invariant η.range
    (isCompact_range hη)
  obtain ⟨B, hB⟩ := Langlands.Group.StarPolarCyclic.exists_eq_star_mul_self_of_posDef hpos
  have hBU : IsUnit B := isUnit_of_mul_isUnit_right (hB ▸ H.isUnit)
  let Q := hBU.unit
  have hQv : Q.val = B := hBU.unit_spec
  have hQ : H.val = star Q.val * Q.val := by rw [hQv]; exact hB
  refine ⟨Q, fun u => ?_⟩
  let b := η u
  have hb : b ∈ η.range := ⟨u, rfl⟩
  have h := congrArg Units.val (hH b hb)
  change star b.val * H.val * b.val = H.val at h
  rw [hQ] at h
  change (Q * b * Q⁻¹).val ∈ unitary N
  apply (Q * b * Q⁻¹).isUnit.mem_unitary_iff_star_mul_self.mpr
  change star (Q.val * b.val * (Q⁻¹ : GeneralLinearGroup _ ℂ).val) *
    (Q.val * b.val * (Q⁻¹ : GeneralLinearGroup _ ℂ).val) = 1
  rw [star_mul, star_mul]
  calc
    _ = star (Q⁻¹ : GeneralLinearGroup _ ℂ).val * (star b.val * (star Q.val * Q.val) * b.val) *
        (Q⁻¹ : GeneralLinearGroup _ ℂ).val := by
      noncomm_ring
    _ = star (Q⁻¹ : GeneralLinearGroup _ ℂ).val * (star Q.val * Q.val) *
        (Q⁻¹ : GeneralLinearGroup _ ℂ).val := by rw [h]
    _ = star (Q.val * (Q⁻¹ : GeneralLinearGroup _ ℂ).val) *
        (Q.val * (Q⁻¹ : GeneralLinearGroup _ ℂ).val) := by
      rw [star_mul]
      noncomm_ring
    _ = 1 := by rw [Units.mul_inv, star_one, one_mul]

/-- A change of basis in which the determinant-twisted model of the compact places acts by
unitary matrices. -/
def harrisCompactPlaceBasis : GeneralLinearGroup (Fin (hwDim e)) ℂ :=
  (exists_unitary_conj_hwTwist e c).choose

local notation "Q" => harrisCompactPlaceBasis e c

/-- The norm-one group acting through its coordinates at the places other than the
distinguished one, by the determinant-twisted highest-weight model in the basis
`harrisCompactPlaceBasis`. -/
def harrisCompactPlaceAction : G →* N :=
  (Units.coeHom N).comp ((MulAut.conj Q).toMonoidHom.comp
    ((hwTwist e c).comp harrisCompactPlaceUnits))

theorem harrisCompactPlaceAction_apply (g : G) :
    harrisCompactPlaceAction e c g =
      (Q).val * (hwTwist e c (harrisCompactPlaceUnits g)).val * (Q⁻¹ : GeneralLinearGroup _ ℂ).val :=
  rfl

theorem harrisCompactPlaceAction_mem_unitaryGroup (g : G) :
    harrisCompactPlaceAction e c g ∈ Matrix.unitaryGroup (Fin (hwDim e)) ℂ :=
  (exists_unitary_conj_hwTwist e c).choose_spec (harrisCompactPlaceUnitary g)

theorem continuous_harrisCompactPlaceAction : Continuous (harrisCompactPlaceAction e c) :=
  ((continuous_const.mul (Units.continuous_val.comp
    ((continuous_hwTwist e c).comp continuous_harrisCompactPlaceUnits))).mul
      continuous_const).congr fun g => (harrisCompactPlaceAction_apply e c g).symm

/-- The action only depends on the coordinates at the places other than the distinguished
one. -/
theorem harrisCompactPlaceAction_eq_of_coord {g g' : G}
    (h : ∀ i : I₀, g.val.val i.val = g'.val.val i.val) :
    harrisCompactPlaceAction e c g = harrisCompactPlaceAction e c g' := by
  have hu : harrisCompactPlaceUnits g = harrisCompactPlaceUnits g' :=
    funext fun i => Units.ext (h i)
  rw [harrisCompactPlaceAction_apply, harrisCompactPlaceAction_apply, hu]

theorem harrisCompactPlaceAction_eq_one {g : G} (h : ∀ i : I₀, g.val.val i.val = 1) :
    harrisCompactPlaceAction e c g = 1 := by
  rw [harrisCompactPlaceAction_eq_of_coord e c (g' := 1) h, map_one]

private theorem conj_mul_conj (a b : N) :
    (Q).val * a * (Q⁻¹ : GeneralLinearGroup _ ℂ).val *
        ((Q).val * b * (Q⁻¹ : GeneralLinearGroup _ ℂ).val) =
      (Q).val * (a * b) * (Q⁻¹ : GeneralLinearGroup _ ℂ).val := by
  calc
    _ = (Q).val * a * ((Q⁻¹ : GeneralLinearGroup _ ℂ).val * (Q).val) * b *
        (Q⁻¹ : GeneralLinearGroup _ ℂ).val := by noncomm_ring
    _ = _ := by rw [Units.inv_mul, mul_one, mul_assoc (Q).val]

/-- The differential of `harrisCompactPlaceAction`: the differential of the
determinant-twisted model at the components of `X` at the places other than the
distinguished one, in the basis `harrisCompactPlaceBasis`. -/
def harrisCompactPlaceLie : L →ₗ⁅ℂ⁆ N where
  toFun X := (Q).val * hwTwistLie e c (fun i : I₀ => X.matrices i.val) *
    (Q⁻¹ : GeneralLinearGroup _ ℂ).val
  map_add' X Y := by
    rw [show (fun i : I₀ => (X + Y).matrices i.val) =
        (fun i : I₀ => X.matrices i.val) + (fun i : I₀ => Y.matrices i.val) from rfl,
      ← hwTwistLieHom_apply, map_add, Matrix.mul_add, Matrix.add_mul, hwTwistLieHom_apply,
      hwTwistLieHom_apply]
  map_smul' a X := by
    rw [show (fun i : I₀ => (a • X).matrices i.val) = a • (fun i : I₀ => X.matrices i.val)
        from rfl, ← hwTwistLieHom_apply, map_smul, hwTwistLieHom_apply, Matrix.mul_smul,
      Matrix.smul_mul, RingHom.id_apply]
  map_lie' {X Y} := by
    rw [show (fun i : I₀ => (⁅X, Y⁆).matrices i.val) =
        (fun i : I₀ => X.matrices i.val) * (fun i : I₀ => Y.matrices i.val) -
          (fun i : I₀ => Y.matrices i.val) * (fun i : I₀ => X.matrices i.val) from rfl,
      hwTwistLie_commutator, Ring.lie_def, conj_mul_conj, conj_mul_conj, ← Matrix.sub_mul,
      ← Matrix.mul_sub]

theorem harrisCompactPlaceLie_apply (X : L) :
    harrisCompactPlaceLie e c X = (Q).val * hwTwistLie e c (fun i : I₀ => X.matrices i.val) *
      (Q⁻¹ : GeneralLinearGroup _ ℂ).val :=
  rfl

/-- Along a tangent curve of the norm-one group, the entries of `harrisCompactPlaceAction`
have the entries of `harrisCompactPlaceLie` as derivatives. -/
theorem hasDerivAt_harrisCompactPlaceAction {γ : ℝ → G} {X : L}
    (hγ : IsHarrisUnitaryTangent γ X) (j l : Fin (hwDim e)) :
    HasDerivAt (fun t => harrisCompactPlaceAction e c (γ t) j l)
      (harrisCompactPlaceLie e c X j l) 0 := by
  have h0 : (fun t => harrisCompactPlaceUnits (γ t)) 0 = 1 := by
    change harrisCompactPlaceUnits (γ 0) = 1
    rw [hγ.1, map_one]
  have hT := hasDerivAt_hwTwist e c (γ := fun t => harrisCompactPlaceUnits (γ t))
    (Z := fun i : I₀ => X.matrices i.val) h0 fun i a b => hγ.2 i.val a b
  have hs := HasDerivAt.sum (u := Finset.univ) fun b _ => HasDerivAt.sum (u := Finset.univ)
    fun a _ => ((hT a b).const_mul ((Q).val j a)).mul_const
      ((Q⁻¹ : GeneralLinearGroup _ ℂ).val b l)
  convert hs using 1
  · funext t
    simp only [harrisCompactPlaceAction_apply, Matrix.mul_apply, Finset.sum_mul, Finset.sum_apply]
  · simp only [harrisCompactPlaceLie_apply, Matrix.mul_apply, Finset.sum_mul]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

local notation "K" => harrisUnitaryCompact n I d

/-- Along a tangent curve of the norm-one group, the tensor product of
`harrisCompactPlaceAction` with `π` has derivative `harrisCompactPlaceLie ⊗ 1 + 1 ⊗ ξ` on the
compact-finite vectors, when `ξ` differentiates `π` along the curve. -/
theorem hasDerivAt_harrisCompactPlace_matrixTensorFiniteLie (π : G →* (E →L[ℂ] E))
    (ξ : L →ₗ⁅ℂ⁆ Module.End ℂ (continuousFinite (π.comp (K).subtype)).toSubmodule)
    {γ : ℝ → G} {Y : L} (hγ : IsHarrisUnitaryTangent γ Y)
    (hπ : ∀ v : (continuousFinite (π.comp (K).subtype)).toSubmodule,
      HasDerivAt (fun t => π (γ t) (v : E)) (ξ Y v : E) 0)
    (v : (continuousFinite ((matrixTensorAction (harrisCompactPlaceAction e c) π).comp
      (K).subtype)).toSubmodule) :
    HasDerivAt (fun t => matrixTensorAction (harrisCompactPlaceAction e c) π (γ t)
        (v : PiLp 2 (fun _ : Fin (hwDim e) => E)))
      (matrixTensorFiniteLie (harrisCompactPlaceAction e c) π K (harrisCompactPlaceLie e c) ξ Y v :
        PiLp 2 (fun _ : Fin (hwDim e) => E)) 0 :=
  hasDerivAt_matrixTensorFiniteLie (harrisCompactPlaceAction e c) π K
    (harrisCompactPlaceLie e c) ξ hγ.1 Y (hasDerivAt_harrisCompactPlaceAction e c hγ) hπ v

/-- The tensor product of `harrisCompactPlaceAction` with an action `π` whose compact-finite
vectors carry an exponential differential `ξ` has the exponential differential
`harrisCompactPlaceLie ⊗ 1 + 1 ⊗ ξ`. -/
theorem isHarrisUnitaryExponentialDifferential_matrixTensorAction (π : G →* (E →L[ℂ] E))
    (ξ : L →ₗ⁅ℂ⁆ Module.End ℂ (continuousFinite (π.comp (K).subtype)).toSubmodule)
    (hξ : IsHarrisUnitaryExponentialDifferential π ξ) :
    IsHarrisUnitaryExponentialDifferential (matrixTensorAction (harrisCompactPlaceAction e c) π)
      (matrixTensorFiniteLie (harrisCompactPlaceAction e c) π K (harrisCompactPlaceLie e c) ξ) :=
  fun X hX v => hasDerivAt_harrisCompactPlace_matrixTensorFiniteLie e c π ξ
    (isHarrisUnitaryTangent_expCurve X hX) (hξ X hX) v

/-! ## The values span all matrices -/

local notation "M" => Matrix (Fin n) (Fin n) ℂ

omit [Fintype I] in
private theorem mem_of_hasDerivAt_of_mem {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (S : Submodule ℂ V) {f : ℝ → V} {f' : V}
    (hf : HasDerivAt f f' 0) (hS : ∀ t, f t ∈ S) : f' ∈ S := by
  have hclosed : IsClosed (S : Set V) := S.closed_of_finiteDimensional
  refine hclosed.mem_of_tendsto (hasDerivAt_iff_tendsto_slope.mp hf)
    (Filter.Eventually.of_forall fun t => ?_)
  rw [slope_def_module]
  exact S.smul_of_tower_mem _ (S.sub_mem (hS t) (hS 0))

/-- The element of `∏_{i ∈ I} 𝔤𝔩_n(ℂ)` with components `Z` at the places other than the
distinguished one and `0` there. -/
private def compactPlaceLieElement (Z : {i : I // i ≠ d} → M) : L :=
  HarrisUnitaryLieAlgebra.mk fun i => if h : i = d then 0 else Z ⟨i, h⟩

omit [Fintype I] in
private theorem compactPlaceLieElement_restrict (Z : {i : I // i ≠ d} → M) :
    (fun i : {i : I // i ≠ d} => (compactPlaceLieElement Z).matrices i.val) = Z :=
  funext fun i => by simp [compactPlaceLieElement, i.property]

omit [Fintype I] in
private theorem compactPlaceLieElement_mem (Z : {i : I // i ≠ d} → M)
    (hZ : ∀ i, star (Z i) = -Z i) : compactPlaceLieElement Z ∈ harrisUnitaryRealForm n I d := by
  change (compactPlaceLieElement Z).matrices +
    harrisArchimedeanInvolution n I d (compactPlaceLieElement Z).matrices = 0
  funext i
  change (if h : i = d then 0 else Z ⟨i, h⟩) + signatureAdjoint n (if i = d then n - 1 else n)
    (if h : i = d then 0 else Z ⟨i, h⟩) = 0
  by_cases h : i = d
  · rw [dite_eq_left h, map_zero, add_zero]
  · rw [dite_eq_right h, ite_eq_right h, signatureAdjoint_self_apply, hZ, add_neg_cancel]

private theorem conj_mulVec_conj (T : N) (w : Fin (hwDim e) → ℂ) :
    ((Q).val * T * (Q⁻¹ : GeneralLinearGroup _ ℂ).val) *ᵥ ((Q).val *ᵥ w) =
      (Q).val *ᵥ (T *ᵥ w) := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one,
    ← Matrix.mulVec_mulVec]

omit [Fintype I] [DecidableEq I] in
/-- Every tuple of complex matrices is `A + i B` with `A` and `B` skew-Hermitian. -/
private theorem exists_skew_decomposition (Z : {i : I // i ≠ d} → M) :
    ∃ A B : {i : I // i ≠ d} → M, (∀ i, star (A i) = -A i) ∧ (∀ i, star (B i) = -B i) ∧
      Z = A + Complex.I • B := by
  refine ⟨(1 / 2 : ℂ) • (Z - star Z), (-Complex.I / 2) • (Z + star Z), fun i => ?_,
    fun i => ?_, ?_⟩
  · simp only [Pi.smul_apply, Pi.sub_apply, Pi.star_apply, star_smul, star_sub, star_star]
    rw [← smul_neg, neg_sub]
    congr 1
    simp
  · simp only [Pi.smul_apply, Pi.add_apply, Pi.star_apply, star_smul, star_add, star_star]
    rw [← neg_smul, add_comm (star (Z i))]
    congr 1
    apply Complex.ext <;> norm_num
  · funext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.star_apply, smul_add, smul_sub,
      smul_smul]
    have h1 : Complex.I * (-Complex.I / 2) = 1 / 2 := by
      linear_combination (-1 / 2 : ℂ) * Complex.I_sq
    rw [h1]
    ext a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring

/-- The values of `harrisCompactPlaceAction` have no common invariant subspace other than `0`
and the whole space. -/
theorem isIrreducibleFamily_harrisCompactPlaceAction :
    UnitarizabilityContinuation.IsIrreducibleFamily (harrisCompactPlaceAction e c) := by
  intro S hS
  have hskew (Z : {i : I // i ≠ d} → M) (hZ : ∀ i, star (Z i) = -Z i) (x) (hx : x ∈ S) :
      harrisCompactPlaceLie e c (compactPlaceLieElement Z) *ᵥ x ∈ S := by
    have hX := compactPlaceLieElement_mem Z hZ
    have hγ := isHarrisUnitaryTangent_expCurve _ hX
    refine mem_of_hasDerivAt_of_mem S (f := fun t =>
      harrisCompactPlaceAction e c (harrisUnitaryExpCurve _ hX t) *ᵥ x) ?_ fun t => hS _ x hx
    rw [hasDerivAt_pi]
    intro j
    simp only [Matrix.mulVec, dotProduct]
    have h := HasDerivAt.sum (u := Finset.univ) fun l _ =>
      (hasDerivAt_harrisCompactPlaceAction e c hγ j l).mul_const (x l)
    convert h using 1
    funext t
    simp only [Finset.sum_apply]
  let W := S.comap (Matrix.toLin' (Q).val)
  have hmemW (w : Fin (hwDim e) → ℂ) : w ∈ W ↔ (Q).val *ᵥ w ∈ S := by
    rw [Submodule.mem_comap, Matrix.toLin'_apply]
  have hWskew (Z : {i : I // i ≠ d} → M) (hZ : ∀ i, star (Z i) = -Z i) (w) (hw : w ∈ W) :
      hwTwistLie e c Z *ᵥ w ∈ W := by
    rw [hmemW] at hw ⊢
    have h := hskew Z hZ _ hw
    rwa [harrisCompactPlaceLie_apply, compactPlaceLieElement_restrict, conj_mulVec_conj] at h
  have hW (Z : {i : I // i ≠ d} → M) (w) (hw : w ∈ W) : hwTwistLie e c Z *ᵥ w ∈ W := by
    obtain ⟨A, B, hA, hB, hZ⟩ := exists_skew_decomposition Z
    rw [hZ, ← hwTwistLieHom_apply, map_add, map_smul, hwTwistLieHom_apply, hwTwistLieHom_apply,
      Matrix.add_mulVec, Matrix.smul_mulVec]
    exact W.add_mem (hWskew A hA w hw) (W.smul_mem _ (hWskew B hB w hw))
  have hQQ (s : Fin (hwDim e) → ℂ) : (Q).val *ᵥ ((Q⁻¹ : GeneralLinearGroup _ ℂ).val *ᵥ s) = s := by
    rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  rcases hwTwistLie_irreducible e c W hW with h | h
  · left
    refine (Submodule.eq_bot_iff S).mpr fun s hs => ?_
    have hmem : (Q⁻¹ : GeneralLinearGroup _ ℂ).val *ᵥ s ∈ W := (hmemW _).mpr (by rwa [hQQ])
    rw [h, Submodule.mem_bot] at hmem
    rw [← hQQ s, hmem, Matrix.mulVec_zero]
  · right
    refine eq_top_iff.mpr fun s _ => ?_
    have hmem : (Q⁻¹ : GeneralLinearGroup _ ℂ).val *ᵥ s ∈ W := h ▸ Submodule.mem_top
    rw [hmemW, hQQ] at hmem
    exact hmem

/-- The values of `harrisCompactPlaceAction` span the space of all matrices. -/
theorem span_range_harrisCompactPlaceAction :
    Submodule.span ℂ (Set.range (harrisCompactPlaceAction e c)) = ⊤ := by
  have h := (Langlands.Plancherel.FiniteMatrixOpenness.matrix_irreducible_iff_adjoin_eq_top
    (harrisCompactPlaceAction e c)).mp (isIrreducibleFamily_harrisCompactPlaceAction e c)
  have hcl : (Submonoid.closure (Set.range (harrisCompactPlaceAction e c)) : Set N) =
      Set.range (harrisCompactPlaceAction e c) := by
    rw [← MonoidHom.coe_mrange, Submonoid.closure_eq]
  rw [← hcl, ← Algebra.adjoin_eq_span, h, Algebra.top_toSubmodule]

end Langlands.Shimura
