import Langlands.BaseChange.FiniteAlgebraUnits
import Langlands.Endoscopy.Tempered.SplitOrbitScalingStatement
import Langlands.Endoscopy.Tempered.SplitDilationProof
import Langlands.Endoscopy.Tempered.SplitCentralizerExpProof
import Langlands.Analysis.Local.QuotientAutomorphismProof
import Langlands.HarmonicAnalysis.FiniteDimensionalQuotient
import Langlands.HarmonicAnalysis.LinearHaarScaling
import Mathlib.Topology.Algebra.Group.OpenMapping

noncomputable section
namespace Langlands.Endoscopy.SplitBC
open MeasureTheory MeasureTheory.Measure HarmonicAnalysis QuotientIntegration MulAction ActionOrbital
  Tempered _root_.Topology
open scoped NNReal ENNReal
namespace OrbitScaling
variable {F V H : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [TopologicalSpace V] [IsModuleTopology F V] [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] [LocallyCompactSpace H]
  [MeasurableSpace H] [BorelSpace H]

private theorem linear_char (e : V ≃ₗ[F] V) (β : H ≃ₜ* H)
    (E : Multiplicative V →* H) (ho : IsOpenEmbedding E)
    (he : ∀ X : V, E (.ofAdd (e X)) = β (E (.ofAdd X))) :
    mulEquivHaarChar β = distribHaarChar F (LinearEquiv.det e) := by
  let _ : IsTopologicalAddGroup V := IsModuleTopology.isTopologicalAddGroup F V
  let _ : LocallyCompactSpace V := locallyCompactSpace_of_finiteDimensional F V
  let _ : SecondCountableTopology V := secondCountableTopology_of_finiteDimensional F V
  let _ : MeasurableSpace V := _root_.borel V
  let _ : BorelSpace V := ⟨rfl⟩
  let _ : MeasurableSpace (Multiplicative V) := ‹MeasurableSpace V›
  let _ : BorelSpace (Multiplicative V) := ⟨rfl⟩
  let dh : Measure H := haar
  let u : V → H := fun x => E (.ofAdd x)
  have hu : MeasurableEmbedding u := ho.measurableEmbedding
  let μ : Measure V := dh.comap u
  have hh := IsHaarMeasure.comap (mH := inferInstance) dh ho
  have : μ.IsAddHaarMeasure := {
    toIsFiniteMeasureOnCompacts := hh.toIsFiniteMeasureOnCompacts
    toIsOpenPosMeasure := hh.toIsOpenPosMeasure
    map_add_left_eq_self := fun v => hh.toIsMulLeftInvariant.map_mul_left_eq_self (.ofAdd v) }
  let a : V ≃ₜ V := { e.toEquiv with
    continuous_toFun := IsModuleTopology.continuous_of_linearMap e.toLinearMap
    continuous_invFun := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap }
  have h : mulEquivHaarChar β • μ = μ.map e.symm := by
    change _ = μ.map a.toMeasurableEquiv.symm
    rw [MeasurableEquiv.map_symm]
    ext S _
    have hi : u '' (e '' S) = β '' (u '' S) := by
      rw [Set.image_image, Set.image_image]
      exact congrArg (fun f : V → H => f '' S) (funext he)
    have hβ := congrArg (fun m : Measure H => m (u '' S)) (mulEquivHaarChar_smul_eq_comap dh β)
    rw [a.toMeasurableEquiv.measurableEmbedding.comap_apply, Measure.smul_apply]
    change _ • (dh.comap u) S = (dh.comap u) (e '' S)
    rw [hu.comap_apply, hu.comap_apply, hi]
    have hb : MeasurableEmbedding β := β.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    simpa only [Measure.smul_apply, hb.comap_apply] using hβ
  rw [map_linearEquiv_addHaar, LinearEquiv.det_symm, map_inv,
    show (distribHaarChar F (LinearEquiv.det e)⁻¹)⁻¹ = distribHaarChar F (LinearEquiv.det e) by
      apply inv_eq_of_mul_eq_one_right
      rw [← map_mul, inv_mul_cancel, map_one]] at h
  have h' := addHaarScalarFactor_smul μ μ (c := mulEquivHaarChar β)
  rw! [h] at h'
  symm
  simpa only [addHaarScalarFactor_smul, addHaarScalarFactor_self, smul_eq_mul, mul_one] using h'

private theorem open_hom {K L : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [LocallyCompactSpace K] [SigmaCompactSpace K] [Group L] [TopologicalSpace L]
    [IsTopologicalGroup L] [T2Space L] [LocallyCompactSpace L]
    (f : K →* L) (hc : Continuous f) (hi : Function.Injective f) (ho : IsOpen (f.range : Set L)) :
    IsOpenEmbedding f := by
  have : LocallyCompactSpace f.range := ho.isOpenEmbedding_subtypeVal.locallyCompactSpace
  have hop := f.rangeRestrict.isOpenMap_of_sigmaCompact f.rangeRestrict_surjective
    (hc.subtype_mk (fun x => show f x ∈ f.range from ⟨x,rfl⟩))
  exact isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨hc, hi, ho.isOpenMap_subtype_val.comp hop⟩

variable {b : Family} {n : ℕ} [CharZero F]

theorem exp_open {Z : Mat b n F} (hn : ∀ X : lieCentralizer Z, X.val ^ size b n = 0)
    (hs : ∀ g : pointCentralizer Z, ∀ i, g.val.val.val i i = 1 ∨ g.val.val.val i i = -1)
    (E : Multiplicative (lieCentralizer Z) →* pointCentralizer Z)
    (he : ∀ X, (E X).val.val.val = IsNilpotent.exp X.toAdd.val) (hi : Function.Injective E)
    (hr : ∀ g : pointCentralizer Z, g ∈ E.range ↔ ∀ i, g.val.val.val i i = 1)
    [LocallyCompactSpace (pointCentralizer Z)] : IsOpenEmbedding E := by
  let _ : T2Space F := t2Space_of_finiteDimensional F F
  let _ : IsModuleTopology F (Mat b n F) := isModuleTopology_matrix F _ _
  let _ : IsModuleTopology F (lieCentralizer Z) := isModuleTopology_submodule _
  let _ : LocallyCompactSpace (lieCentralizer Z) := locallyCompactSpace_of_finiteDimensional F _
  let _ : SecondCountableTopology (lieCentralizer Z) := secondCountableTopology_of_finiteDimensional F _
  let _ : SigmaCompactSpace (Multiplicative (lieCentralizer Z)) :=
    inferInstanceAs (SigmaCompactSpace (lieCentralizer Z))
  have hc : Continuous fun X : Multiplicative (lieCentralizer Z) => (E X).val.val.val := by
    simp_rw [he, fun X : lieCentralizer Z => IsNilpotent.exp_eq_sum (hn X)]
    apply continuous_finsetSum
    intro i _
    have h : Continuous fun X : Multiplicative (lieCentralizer Z) => X.toAdd.val :=
      continuous_subtype_val
    have hq (q : ℚ) (X : Mat b n F) : q • X = (q : F) • X := by
      ext r s
      simp [Rat.smul_def]
    simp_rw [hq]
    exact (h.pow i).const_smul (((i.factorial : ℚ)⁻¹ : ℚ) : F)
  apply open_hom E _ hi
  · have eq : (E.range : Set (pointCentralizer Z)) =
        ⋂ i : Index b n, {g | g.val.val.val i i ≠ -1} := by
      ext g
      rw [Set.mem_iInter, SetLike.mem_coe, hr]
      constructor
      · intro h i
        change g.val.val.val i i ≠ -1
        rw [h]
        norm_num
      · exact fun h i => (hs g i).resolve_right (h i)
    rw [eq]
    refine isOpen_iInter_of_finite fun i => ?_
    have h : Continuous fun g : pointCentralizer Z => g.val.val.val :=
      Units.continuous_val.comp (continuous_subtype_val.comp continuous_subtype_val)
    exact isClosed_eq (h.matrix_elem i i) continuous_const |>.isOpen_compl
  · apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    refine Units.continuous_iff.mpr ⟨hc, ?_⟩
    have h := hc.comp continuous_inv
    simp only [Function.comp_def, map_inv] at h
    exact h
private def inner {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (u : G) : G ≃ₜ* G where
  toMulEquiv := MulAut.conj u
  continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
  continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const

private theorem inner_char {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (u : G) (θ : G ≃ₜ* G) (hu : θ u = u⁻¹) : mulEquivHaarChar (inner u) = 1 := by
  have h : (inner u).trans θ = θ.trans (inner u).symm := by
    ext g
    change θ (u * g * u⁻¹) = u⁻¹ * θ g * u
    rw [map_mul, map_mul, map_inv, hu, inv_inv]
  have hm := congrArg mulEquivHaarChar h
  rw [mulEquivHaarChar_trans, mulEquivHaarChar_trans, mul_comm (mulEquivHaarChar θ)] at hm
  have hi := mul_right_cancel₀ (mulEquivHaarChar_pos θ).ne' hm
  apply (sq_eq_sq₀ zero_le zero_le).mp
  rw [sq, sq, one_mul]
  calc
    _ = mulEquivHaarChar (inner u) * mulEquivHaarChar (inner u).symm := congrArg (_ * ·) hi
    _ = 1 := by simp [← mulEquivHaarChar_trans]

open scoped _root_.Matrix
omit [CharZero F] in
private theorem torus_inverse (u : points b n F) (hu : u ∈ torus b n F) :
    ∃ θ : points b n F ≃ₜ* points b n F, θ u = u⁻¹ := by
  let J := gram b n F
  have hj : Jᵀ * J = 1 := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem i.rev (Finset.mem_univ _)]
    · by_cases h : i = j
      · subst j
        simp [J, gram, -Fin.val_rev]
        split_ifs <;> simp
      · simp [J, gram, h, Ne.symm h, Matrix.one_apply_ne, -Fin.val_rev]
    · intro k _ hk
      have h : i ≠ k.rev := fun e => hk (by rw [e, Fin.rev_rev])
      simp [J, gram, h]
  let w : (Mat b n F)ˣ := ⟨J, Jᵀ, mul_eq_one_comm.mp hj, hj⟩
  let U := UnitaryGroup.ofForm (AlgHom.id F F) (gram b n F)
  have hw : w ∈ U := by change Jᵀ * J * J = J; rw [hj, one_mul]
  have hn (x : (Mat b n F)ˣ) : inner w⁻¹ x ∈ points b n F ↔ x ∈ points b n F := by
    change w⁻¹ * x * (w⁻¹)⁻¹ ∈ points b n F ↔ _
    rw [inv_inv]
    unfold points
    rw [Subgroup.mem_inf, Subgroup.mem_inf, U.mul_mem_cancel_right hw,
      U.mul_mem_cancel_left (U.inv_mem hw)]
    unfold U
    split
    · simp [MonoidHom.mem_ker, mul_comm, mul_left_comm]
    · simp
  refine ⟨subgroupAutomorphism _ (inner w⁻¹) hn, ?_⟩
  have ht : u.val.valᵀ = u.val.val := by
    obtain ⟨t,ht⟩ := show u.val ∈ (diagonal b).range from hu
    rw [← ht]
    exact Matrix.diagonal_transpose _
  have h : u.val.valᵀ * J * u.val.val = J := u.property.1
  rw [ht] at h
  have e : u.val * w * u.val = w := Units.ext h
  apply Subtype.ext
  change w⁻¹ * u.val * (w⁻¹)⁻¹ = u.val⁻¹
  rw [inv_inv, mul_assoc]
  apply eq_inv_of_mul_eq_one_left
  rw [mul_assoc, e, inv_mul_cancel]

private theorem point_char (Z : Mat b n F) (c : Fin n → F) (hc : ∀ i, c i ≠ 0)
    (hz : Z = ∑ i : Fin n, c i • negativeSimple b F i)
    (S : Subgroup (points b n F)) (hS : S = pointCentralizer Z)
    [LocallyCompactSpace S] [MeasurableSpace S] [BorelSpace S] (u : points b n F)
    (β : S ≃ₜ* S) (hβ : ∀ g, (β g).val = u * g.val * u⁻¹)
    (e : lieCentralizer Z ≃ₗ[F] lieCentralizer Z)
    (he : ∀ X : lieCentralizer Z, (e X).val = u.val.val * X.val * (u.val⁻¹).val) :
    mulEquivHaarChar β = distribHaarChar F (LinearEquiv.det e) := by
  subst S Z
  let Z := ∑ i : Fin n, c i • negativeSimple b F i
  let _ : IsModuleTopology F (Mat b n F) := isModuleTopology_matrix F _ _
  let _ : IsModuleTopology F (lieCentralizer Z) := isModuleTopology_submodule _
  obtain ⟨hn,hs,E,hE,hi,hr⟩ := splitCentralizerExp F b n c hc
  apply linear_char e β E (exp_open hn hs E hE hi hr)
  intro X
  apply Subtype.ext
  rw [hβ]
  apply Subtype.ext
  apply Units.ext
  change (E (.ofAdd (e X))).val.val.val = u.val.val * (E (.ofAdd X)).val.val.val * (u.val⁻¹).val
  rw [hE,hE]
  change IsNilpotent.exp (e X).val = u.val.val * IsNilpotent.exp X.val * (u.val⁻¹).val
  rw [he]
  let f : Mat b n F →+* Mat b n F := {
    toFun := fun A => u.val.val * A * (u.val⁻¹).val
    map_one' := by simp
    map_zero' := by simp
    map_add' := by intros; simp [mul_add, add_mul]
    map_mul' := by intros; simp [mul_assoc] }
  exact (IsNilpotent.map_exp (show IsNilpotent X.val from ⟨_,hn X⟩) f).symm

attribute [local instance] adjointAction

omit [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem stab_eq (Y : lieSpace b n F) :
    stabilizer (points b n F) Y = pointCentralizer Y.val := by
  ext g
  rw [mem_stabilizer_iff, Subtype.ext_iff]
  change g.val.val * Y.val * (g.val⁻¹).val = Y.val ↔ g.val.val * Y.val = Y.val * g.val.val
  constructor
  · intro h
    have e := congrArg (fun M => M * g.val.val) h
    simpa only [mul_assoc, Units.inv_mul, mul_one] using e
  · intro h
    rw [h, mul_assoc, Units.mul_inv, mul_one]

omit [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem action_scalar (a : Fˣ) (u : points b n F) (Y : lieSpace b n F) :
    u • a • Y = a • u • Y := by
  apply Subtype.ext
  change u.val.val * (a.val • Y.val) * (u.val⁻¹).val = a.val • (u.val.val * Y.val * (u.val⁻¹).val)
  rw [Matrix.mul_smul, Matrix.smul_mul]

omit [CharZero F] in
private theorem normalizes {u : points b n F} {a : Fˣ} {Y : lieSpace b n F}
    (hu : u • Y = a • Y) (g : points b n F) :
    inner u g ∈ stabilizer (points b n F) Y ↔ g ∈ stabilizer (points b n F) Y := by
  rw [mem_stabilizer_iff, mem_stabilizer_iff]
  have hi : u⁻¹ • Y = a⁻¹ • Y := by
    apply MulAction.injective u
    dsimp only
    rw [smul_inv_smul, action_scalar, hu, inv_smul_smul]
  change (u * g * u⁻¹) • Y = Y ↔ _
  rw [mul_smul, mul_smul, hi, action_scalar, action_scalar]
  constructor
  · intro h
    apply MulAction.injective u
    dsimp only
    rw [hu]
    apply MulAction.injective a⁻¹
    dsimp only
    rwa [inv_smul_smul]
  · intro h
    rw [h, hu, inv_smul_smul]

end OrbitScaling
open OrbitScaling
open scoped _root_.Matrix
attribute [local instance] adjointAction

/-- Dilation and the ratio of the stabilizer and ambient Haar moduli. -/
theorem splitOrbitModulus {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {b : Family} {n : ℕ}
    [LocallyCompactSpace (points b n F)] [MeasurableSpace (points b n F)] [BorelSpace (points b n F)]
    (c : Fin n → F) (hc : ∀ i, c i ≠ 0) (Y : lieSpace b n F)
    (hy : Y.val = ∑ i : Fin n, c i • negativeSimple b F i) :
    let S := stabilizer (points b n F) Y
    ∀ t : Fˣ, ∃ (u : points b n F) (α : points b n F ≃ₜ* points b n F), u • Y = t ^ 2 • Y ∧
      (∀ g, α g = u * g * u⁻¹) ∧
      ∃ h : ∀ g, α g ∈ S ↔ g ∈ S, ∀ [LocallyCompactSpace S] [MeasurableSpace S] [BorelSpace S],
        mulEquivHaarChar (subgroupAutomorphism S α h) / mulEquivHaarChar α =
          distribHaarChar F t ^ (2 * n ^ 2) := by
  intro S t
  have hd : ∃ u : points b n F, u ∈ torus b n F ∧
      u.val.val * Y.val * (u.val⁻¹).val = (t.val ^ 2) • Y.val ∧
      ∃ e : lieCentralizer Y.val ≃ₗ[F] lieCentralizer Y.val,
        (∀ M : lieCentralizer Y.val, (e M).val = u.val.val * M.val * (u.val⁻¹).val) ∧
        LinearEquiv.det e = t ^ (2 * n ^ 2) := by
    rw [hy]
    exact splitDilation F b n c hc t
  obtain ⟨u,ht,hu,e,he,hdet⟩ := hd
  have h : u • Y = t ^ 2 • Y := Subtype.ext hu
  refine ⟨u,inner u,h,fun _ => rfl,normalizes h,?_⟩
  intro _ _ _
  obtain ⟨θ,hθ⟩ := torus_inverse u ht
  rw [inner_char u θ hθ, div_one, point_char Y.val c hc hy S (stab_eq Y) u _ (fun _ => rfl) e he,
    hdet, map_pow]

/-- Local compactness in the matrix topology of the split classical group. -/
theorem locallyCompact_points (b : Family) (n : ℕ) (F : Type) [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    LocallyCompactSpace (points b n F) := by
  let _ : T2Space F := t2Space_of_finiteDimensional F F
  let _ : IsModuleTopology F (Mat b n F) := isModuleTopology_matrix F _ _
  let _ : LocallyCompactSpace (Mat b n F) := locallyCompactSpace_of_finiteDimensional F _
  have hval := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := Mat b n F)
  let _ : LocallyCompactSpace (Mat b n F)ˣ := hval.locallyCompactSpace
  have hf : IsClosed (UnitaryGroup.ofForm (AlgHom.id F F) (gram b n F) : Set (Mat b n F)ˣ) := by
    have hc : Continuous fun g : (Mat b n F)ˣ => g.valᵀ * gram b n F * g.val :=
      (Units.continuous_val.matrix_transpose.mul continuous_const).mul Units.continuous_val
    exact isClosed_eq hc continuous_const
  have hd : IsClosed ((if b = .oddSO then GeneralLinear.determinant.ker else ⊤ :
      Subgroup (Mat b n F)ˣ) : Set (Mat b n F)ˣ) := by
    split
    · have hc : Continuous fun g : (Mat b n F)ˣ => g.val.det := Units.continuous_val.matrix_det
      convert isClosed_eq hc (continuous_const (y := (1 : F))) using 1
      ext g
      simp [MonoidHom.mem_ker, Units.ext_iff, Matrix.GeneralLinearGroup.val_det_apply]
    · exact isClosed_univ
  exact (hf.inter hd).locallyCompactSpace

theorem splitOrbitScaling : SplitOrbitScalingStatement := by
  intro F _ _ _ _ _ b n c hc G Y hy S _ _ _ _ _ _ _ _ dg _ _ dh _ _ ν hν D hD t f
  let _ : T2Space F := t2Space_of_finiteDimensional F F
  let _ : IsModuleTopology F (Mat b n F) := isModuleTopology_matrix F _ _
  let _ : SecondCountableTopology (Mat b n F) := secondCountableTopology_of_finiteDimensional F _
  let _ : LocallyCompactSpace G := locallyCompact_points b n F
  have hS : IsClosed (S : Set G) := by
    change IsClosed (stabilizer (points b n F) Y : Set (points b n F))
    rw [stab_eq Y]
    have h : Continuous (fun g : points b n F => g.val.val) :=
      Units.continuous_val.comp continuous_subtype_val
    exact isClosed_eq (h.mul continuous_const) (continuous_const.mul h)
  let _ : LocallyCompactSpace S := hS.locallyCompactSpace
  have hval := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := Mat b n F)
  let _ : SecondCountableTopology (Mat b n F)ˣ := hval.isEmbedding.secondCountableTopology
  let _ : SecondCountableTopology G := TopologicalSpace.Subtype.secondCountableTopology
    (G : Set (Mat b n F)ˣ)
  let _ : SecondCountableTopology S := TopologicalSpace.Subtype.secondCountableTopology (S : Set G)
  let _ : T2Space G := inferInstanceAs (T2Space (points b n F))
  let _ : T2Space S := inferInstance
  let _ : SigmaCompactSpace G := inferInstance
  let _ : SigmaCompactSpace S := inferInstance
  have : dg.Regular := Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  have : dh.Regular := Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  obtain ⟨u,α,hu,ha,h,hm⟩ := splitOrbitModulus c hc Y hy t
  let q := quotientAutomorphism S α h
  let r := rightTranslate S u
  let T := q.trans r
  have hmap : ν.map T = ((distribHaarChar F t ^ (2 * n ^ 2) : ℝ≥0) : ℝ≥0∞) • ν := by
    have hq := hν.map_quotientAutomorphism S hS α h
    rw [hm] at hq
    change (Measure.map (r ∘ q) ν) = _
    rw [← Measure.map_map r.continuous.measurable q.continuous.measurable, hq,
      Measure.map_smul _ r.continuous.measurable.aemeasurable, (hν.right_invariant u).map_eq]
  have hinv : u⁻¹ • Y = (t ^ 2)⁻¹ • Y := by
    apply MulAction.injective u
    dsimp only
    rw [smul_inv_smul, action_scalar, hu, inv_smul_smul]
  have hf : orbitFunction G Y (UnitConjugation.scalarDilation (t ^ 2) f) =
      (orbitFunction G Y f) ∘ T := by
    funext x
    induction x using Quotient.inductionOn with
    | _ g =>
      change f ((t ^ 2)⁻¹ • (g⁻¹ • Y)) = f ((α g * u)⁻¹ • Y)
      rw [ha, inv_mul_cancel_right, mul_inv_rev, mul_smul, hinv, action_scalar]
  rw [hD, hD]
  unfold orbitalIntegral
  rw [hf]
  refine (integral_map_equiv T.toMeasurableEquiv (orbitFunction G Y f) (μ := ν)).symm.trans ?_
  change (∫ x, orbitFunction G Y f x ∂ν.map T) = _
  rw [hmap, integral_smul_measure, ENNReal.coe_toReal, Complex.real_smul]
  simp only [NNReal.coe_pow, Complex.ofReal_pow, dilationRadius]
  rfl

end Langlands.Endoscopy.SplitBC
