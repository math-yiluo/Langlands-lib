import Langlands.Endoscopy.LieKernel.SplitMatrixTopology
import Langlands.Endoscopy.Weighted.ParabolicCellProof
import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.Analysis.Local.QuotientCompactOpenOrbitProof
import Langlands.BruhatTits.Unipotent.RationalPointCompactOpen
import Mathlib.Topology.Metrizable.Urysohn

/-! # Iwasawa integration on the quotient by the diagonal torus of `GL₂` -/

noncomputable section

namespace Langlands.Endoscopy.LieKernel.SplitMatrix

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology MeasureTheory QuotientIntegration
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
  LieKernel.Instances ENNReal

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

attribute [local instance] locallyOfFiniteType_G2

theorem t2Space_points : T2Space (rationalPoints (G2 F)) := by
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  exact rationalPoint_t2Space F (G2 F)

theorem locallyCompactSpace_points : LocallyCompactSpace (rationalPoints (G2 F)) := by
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  exact rationalPoint_locallyCompactSpace F (G2 F)

attribute [local instance] t2Space_points locallyCompactSpace_points

theorem locallyCompactSpace_tSub : LocallyCompactSpace (tSub (F := F)) :=
  isClosed_tSub.isClosedEmbedding_subtypeVal.locallyCompactSpace

theorem locallyCompactSpace_nSub : LocallyCompactSpace (nSub (F := F)) :=
  isClosed_nSub.isClosedEmbedding_subtypeVal.locallyCompactSpace

attribute [local instance] locallyCompactSpace_tSub locallyCompactSpace_nSub

/-- The inclusion of the diagonal subgroup. -/
def iT : tSub (F := F) →ₜ* rationalPoints (G2 F) :=
  ⟨tSub.subtype, continuous_subtype_val⟩

/-- The inclusion of the unipotent subgroup. -/
def jN : nSub (F := F) →ₜ* rationalPoints (G2 F) :=
  ⟨nSub.subtype, continuous_subtype_val⟩

@[simp] theorem iT_apply (t : tSub (F := F)) : iT t = t.val := rfl
@[simp] theorem jN_apply (n : nSub (F := F)) : jN n = n.val := rfl

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The inverse of an invertible diagonal matrix. -/
theorem inv_val_of_diag (t : GL (Fin 2) F) (h01 : (t : Matrix (Fin 2) (Fin 2) F) 0 1 = 0)
    (h10 : (t : Matrix (Fin 2) (Fin 2) F) 1 0 = 0) :
    (t : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0 ∧ (t : Matrix (Fin 2) (Fin 2) F) 1 1 ≠ 0 ∧
      ((t⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
        !![((t : Matrix (Fin 2) (Fin 2) F) 0 0)⁻¹, 0; 0, ((t : Matrix (Fin 2) (Fin 2) F) 1 1)⁻¹] := by
  have hdet : (t : Matrix (Fin 2) (Fin 2) F).det ≠ 0 :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Units.isUnit _) |>.ne_zero
  rw [Matrix.det_fin_two, h01, h10, mul_zero, sub_zero] at hdet
  have h0 : (t : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0 := left_ne_zero_of_mul hdet
  have h1 : (t : Matrix (Fin 2) (Fin 2) F) 1 1 ≠ 0 := right_ne_zero_of_mul hdet
  refine ⟨h0, h1, ?_⟩
  rw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.det_fin_two, h01, h10]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h0]; field_simp

theorem tSub_normalizes (a : tSub (F := F)) (b : nSub (F := F)) :
    ∃ c : nSub (F := F), jN b * iT a = iT a * jN c := by
  refine ⟨⟨(a.val)⁻¹ * b.val * a.val, ?_⟩, by simp only [jN_apply, iT_apply]; group⟩
  obtain ⟨u, hu⟩ := (mem_nSub_iff _).mp b.2
  obtain ⟨h01, h10⟩ := (mem_tSub_iff _).mp a.2
  rw [mem_nSub_iff']
  rw [map_mul, map_mul, map_inv, hu]
  obtain ⟨h0, h1, hinv⟩ := inv_val_of_diag (mat a.val) h01 h10
  simp only [Units.val_mul, hinv, unip_val, Matrix.mul_apply, Fin.sum_univ_two]
  simp [h01, h10, h0, h1]

theorem tSub_mem_kSub (a : tSub (F := F)) (b : nSub (F := F))
    (h : iT a * jN b ∈ kOpen (F := F)) : iT a ∈ kOpen (F := F) := by
  obtain ⟨u, hu⟩ := (mem_nSub_iff _).mp b.2
  obtain ⟨h01, h10⟩ := (mem_tSub_iff _).mp a.2
  obtain ⟨h0, h1, hinv⟩ := inv_val_of_diag (mat a.val) h01 h10
  change mat (a.val * b.val) ∈ BaseChange.TwistedVanDijk.integralGL F 2 at h
  change mat a.val ∈ BaseChange.TwistedVanDijk.integralGL F 2
  rw [GeneralLinearGroup.mem_integralSubgroup] at h ⊢
  obtain ⟨hf, hi⟩ := h
  rw [map_mul, hu] at hf hi
  have e00 := hf 0 0
  have e11 := hf 1 1
  have f00 := hi 0 0
  have f11 := hi 1 1
  have hun : ((unip u)⁻¹ : GL (Fin 2) F) = unip (-u) := by
    rw [inv_eq_iff_mul_eq_one, ← unip_add, add_neg_cancel]
    ext i j; fin_cases i <;> fin_cases j <;> simp [unip]
  rw [mul_inv_rev, hun] at f00 f11
  simp only [Units.val_mul, unip_val, Matrix.mul_apply, Fin.sum_univ_two, hinv, h01, h10] at e00 e11 f00 f11
  simp at e00 e11 f00 f11
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [h01, h10, e00, e11, zero_mem]
  · rw [hinv]
    fin_cases i <;> fin_cases j <;> simp [f00, f11, zero_mem]

theorem cell_eq_univ :
    {g : rationalPoints (G2 F) | ∃ a b, (iT a * jN b)⁻¹ * g ∈ kOpen (F := F)} = Set.univ := by
  ext g
  simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  obtain ⟨t, h01, h10, u, k, hk, hg⟩ := exists_iwasawa (mat g)
  refine ⟨⟨mat.symm t, (mem_tSub_iff _).mpr (by rw [MulEquiv.apply_symm_apply]; exact ⟨h01, h10⟩)⟩,
    ⟨mat.symm (unip u), (mem_nSub_iff _).mpr ⟨u, by rw [MulEquiv.apply_symm_apply]⟩⟩, ?_⟩
  change mat ((mat.symm t * mat.symm (unip u))⁻¹ * g) ∈ BaseChange.TwistedVanDijk.integralGL F 2
  rw [map_mul, map_inv, map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, hg]
  simpa [mul_assoc] using hk

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem eq_diagonal_of (M : Matrix (Fin 2) (Fin 2) F) (h01 : M 0 1 = 0) (h10 : M 1 0 = 0) :
    M = Matrix.diagonal fun i => M i i := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h01, h10]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem tSub_comm (a b : tSub (F := F)) : a * b = b * a := by
  apply Subtype.ext
  apply mat.injective
  obtain ⟨a01, a10⟩ := (mem_tSub_iff _).mp a.2
  obtain ⟨b01, b10⟩ := (mem_tSub_iff _).mp b.2
  rw [Subgroup.coe_mul, Subgroup.coe_mul, map_mul, map_mul]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, eq_diagonal_of _ a01 a10, eq_diagonal_of _ b01 b10,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

/-- The identity of the top subgroup with the group. -/
def topHomeo : (⊤ : Subgroup (tSub (F := F))) ≃ₜ* tSub (F := F) :=
  { Subgroup.topEquiv with
    continuous_toFun := continuous_subtype_val
    continuous_invFun := continuous_id.subtype_mk _ }

/-- The top subgroup of a topological group, identified with the group. -/
def topHomeoGen (M : Type*) [Group M] [TopologicalSpace M] : (⊤ : Subgroup M) ≃ₜ* M where
  toFun a := a.val
  invFun m := ⟨m, Subgroup.mem_top m⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

@[simp] theorem topHomeoGen_apply {M : Type*} [Group M] [TopologicalSpace M]
    (a : (⊤ : Subgroup M)) : topHomeoGen M a = a.val := rfl

@[simp] theorem topHomeoGen_symm_apply {M : Type*} [Group M] [TopologicalSpace M] (m : M) :
    ((topHomeoGen M).symm m).val = m := rfl

/-- A compatible measure on the one-point quotient by the whole group has mass one. -/
theorem real_univ_eq_one {M : Type u} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [T2Space M] [LocallyCompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (dm : Measure M) [dm.IsHaarMeasure] [dm.IsMulRightInvariant] [dm.Regular]
    [MeasurableSpace (LeftQuotient (⊤ : Subgroup M))] [BorelSpace (LeftQuotient (⊤ : Subgroup M))]
    [(dm.map (topHomeoGen M).symm).IsMulRightInvariant]
    (ν : Measure (LeftQuotient (⊤ : Subgroup M)))
    (hν : IsCompatible (⊤ : Subgroup M) dm (dm.map (topHomeoGen M).symm) ν) :
    ν.real Set.univ = 1 := by
  obtain ⟨f, hf⟩ := exists_compact_integral_ne_zero dm (NeZero.ne dm)
  let g : M → ℂ := fun m => (f m : ℂ)
  have hg : Continuous g := Complex.continuous_ofReal.comp f.continuous
  have hgs : HasCompactSupport g := f.hasCompactSupport.comp_left Complex.ofReal_zero
  have hint := hν.integral_formula g hg hgs
  have hsub : Subsingleton (LeftQuotient (⊤ : Subgroup M)) := ⟨fun p q => by
    induction p using Quotient.inductionOn with
    | h a =>
    induction q using Quotient.inductionOn with
    | h b =>
    exact Quotient.sound (QuotientGroup.rightRel_apply.mpr (Subgroup.mem_top _))⟩
  have hval : ∀ q, quotientAverage (⊤ : Subgroup M) (dm.map (topHomeoGen M).symm) g q =
      ∫ m, g m ∂dm := by
    intro q
    induction q using Quotient.inductionOn with
    | h m0 =>
    rw [quotientAverage_mk]
    have hm : Measurable (⇑(topHomeoGen M).symm) := by
      exact (topHomeoGen M).symm.continuous.measurable
    rw [integral_map hm.aemeasurable]
    · have h1 : (fun m : M => g (((topHomeoGen M).symm m).val * m0)) =
          fun m => g (m * m0) := funext fun m => rfl
      rw [h1]
      exact integral_mul_right_eq_self g m0
    · exact ((hg.comp (continuous_subtype_val.mul continuous_const)).aestronglyMeasurable)
  simp_rw [hval, integral_const, Complex.real_smul] at hint
  have hI : (∫ m, g m ∂dm) ≠ 0 := by
    rw [integral_complex_ofReal]
    exact_mod_cast hf
  have := mul_right_cancel₀ hI (hint.trans (one_mul _).symm)
  exact_mod_cast this

section Formula

variable {ψ : HarmonicAnalysis.UnitaryAdditiveCharacter F} (P : Kernel (G2 F) ψ)

/-- The inclusion of a regular split torus. -/
def iH (x : Space (G2 F)) : torus (G2 F) x →ₜ* rationalPoints (G2 F) :=
  ⟨(torus (G2 F) x).subtype, continuous_subtype_val⟩

@[simp] theorem iH_apply (x : Space (G2 F)) (t : torus (G2 F) x) : iH x t = t.val := rfl

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem torus_comm_of_le {x : Space (G2 F)} (hT : ∀ h ∈ torus (G2 F) x, h ∈ tSub (F := F))
    (a b : torus (G2 F) x) : a * b = b * a := by
  have h := tSub_comm (F := F) ⟨a.val, hT _ a.2⟩ ⟨b.val, hT _ b.2⟩
  have h' : (a.val * b.val : rationalPoints (G2 F)) = b.val * a.val := congrArg Subtype.val h
  exact Subtype.ext h'

set_option maxHeartbeats 400000 in
/-- One application of the parabolic cell formula. -/
theorem cell_integral (x : Space (G2 F)) (hx : Regular (G2 F) x)
    (htx : torus (G2 F) x = tSub (F := F))
    (du : Measure (nSub (F := F))) [du.IsHaarMeasure]
    [MeasurableSpace (LeftQuotient (⊤ : Subgroup (torus (G2 F) x)))]
    [BorelSpace (LeftQuotient (⊤ : Subgroup (torus (G2 F) x)))]
    [((P.measures x hx).dh.map (topHomeoGen (torus (G2 F) x)).symm).IsMulRightInvariant]
    (ν : Measure (LeftQuotient (⊤ : Subgroup (torus (G2 F) x))))
    (hν : IsCompatible (⊤ : Subgroup (torus (G2 F) x)) (P.measures x hx).dh
      ((P.measures x hx).dh.map (topHomeoGen (torus (G2 F) x)).symm) ν)
    (φ : LeftQuotient (torus (G2 F) x) → ℂ) (hφ : AEStronglyMeasurable φ (P.measures x hx).ν) :
    ∫ q, φ q ∂(P.measures x hx).ν =
      ((P.measures x hx).dh (iH x ⁻¹' (kOpen (F := F) : Set (rationalPoints (G2 F)))) *
          du (jN ⁻¹' (kOpen (F := F) : Set (rationalPoints (G2 F)))))⁻¹.toReal *
        (ν.real Set.univ * ∫ p : nSub (F := F) × rationalPoints (G2 F),
          φ (leftQuotientMap _ (p.1.val * p.2)) ∂(du.prod
            (P.dg.val.restrict (kSub (F := F) : Set (rationalPoints (G2 F)))))) := by
  have hT : ∀ h ∈ torus (G2 F) x, h ∈ tSub (F := F) := fun h hh => by rw [← htx]; exact hh
  have := P.dg.2
  have : SecondCountableTopology (rationalPoints (G2 F)) :=
    rationalPoint_secondCountableTopology F (G2 F)
  have hHc : IsClosed (torus (G2 F) x : Set (rationalPoints (G2 F))) := (P.measures x hx).closed
  have : SecondCountableTopology (torus (G2 F) x) :=
    hHc.isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology
  have : LocallyCompactSpace (torus (G2 F) x) := hHc.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology (nSub (F := F)) :=
    isClosed_nSub.isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology
  have hnorm : ∀ (a : torus (G2 F) x) (b : nSub (F := F)),
      ∃ c : nSub (F := F), jN b * iH x a = iH x a * jN c := fun a b =>
    tSub_normalizes ⟨a.val, hT _ a.2⟩ b
  have hsplit : ∀ (a : torus (G2 F) x) (b : nSub (F := F)),
      iH x a * jN b ∈ kOpen (F := F) → iH x a ∈ kOpen (F := F) := fun a b h =>
    tSub_mem_kSub ⟨a.val, hT _ a.2⟩ b h
  have hda : ((P.measures x hx).dh.map (topHomeoGen (torus (G2 F) x)).symm).map
      (topHomeoGen (torus (G2 F) x)) = (P.measures x hx).dh := by
    have h1 : Measurable (⇑(topHomeoGen (torus (G2 F) x))) := by
      exact (topHomeoGen _).continuous.measurable
    have h2 : Measurable (⇑(topHomeoGen (torus (G2 F) x)).symm) := by
      exact (topHomeoGen _).symm.continuous.measurable
    rw [Measure.map_map h1 h2]
    have : (⇑(topHomeoGen (torus (G2 F) x)) ∘ ⇑(topHomeoGen (torus (G2 F) x)).symm) = id :=
      funext fun t => rfl
    rw [this, Measure.map_id]
  have h := Endoscopy.Weighted.parabolicCell (iH x) jN kOpen
    hHc.isClosedEmbedding_subtypeVal isClosed_nSub.isClosedEmbedding_subtypeVal
    isCompact_kSub hnorm hsplit (⊤ : Subgroup (torus (G2 F) x)) (torus (G2 F) x)
    isClosed_univ hHc (topHomeoGen _) (fun a => rfl) P.dg.val (P.measures x hx).dh du
    ((P.measures x hx).dh.map (topHomeoGen (torus (G2 F) x)).symm)
    (P.measures x hx).dh hda ν (P.measures x hx).ν hν (P.measures x hx).compat 1
  obtain ⟨-, -, -, hmp⟩ := h
  have hreg : (rightTranslate (torus (G2 F) x) 1) ''
      (leftQuotientMap (torus (G2 F) x) ''
        {g : rationalPoints (G2 F) | ∃ a b, (iH x a * jN b)⁻¹ * g ∈ kOpen (F := F)}) =
        Set.univ := by
    have hcell : {g : rationalPoints (G2 F) | ∃ a b, (iH x a * jN b)⁻¹ * g ∈ kOpen (F := F)} =
        Set.univ := by
      rw [Set.eq_univ_iff_forall]
      intro g
      have hg : g ∈ {g : rationalPoints (G2 F) | ∃ a b, (iT a * jN b)⁻¹ * g ∈ kOpen (F := F)} := by
        rw [cell_eq_univ]; exact Set.mem_univ g
      obtain ⟨a, b, hab⟩ := hg
      have ha : a.val ∈ torus (G2 F) x := by rw [htx]; exact a.2
      exact ⟨⟨a.val, ha⟩, b, hab⟩
    rw [hcell, Set.image_univ_of_surjective (leftQuotient_isOpenQuotientMap _).surjective]
    rw [Set.image_univ_of_surjective (rightTranslate (torus (G2 F) x) 1).surjective]
  rw [hreg, Measure.restrict_univ] at hmp
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hφ),
    integral_smul_measure, Complex.real_smul]
  congr 1
  have hint : ∀ p : LeftQuotient (⊤ : Subgroup (torus (G2 F) x)) ×
      (nSub (F := F) × rationalPoints (G2 F)),
      φ ((rightTranslate (torus (G2 F) x) 1 ∘
        quotientProductMap (⊤ : Subgroup (torus (G2 F) x)) (torus (G2 F) x) (iH x)
          (fun p : nSub (F := F) × rationalPoints (G2 F) => jN p.1 * p.2)
          (fun a => a.val.property)) p) =
        φ (leftQuotientMap _ (p.2.1.val * p.2.2)) := by
    rintro ⟨a, b⟩
    induction a using Quotient.inductionOn with
    | h m =>
    simp only [Function.comp_apply, rightTranslate_one]
    change φ (leftQuotientMap (torus (G2 F) x) ((m : rationalPoints (G2 F)) * (jN b.1 * b.2))) = _
    rw [leftQuotientMap_subgroup_mul (torus (G2 F) x) m]
    rfl
  refine (integral_congr_ae (Filter.Eventually.of_forall hint)).trans ?_
  have : ν.Regular := hν.regular
  have : Subsingleton (LeftQuotient (⊤ : Subgroup (torus (G2 F) x))) := ⟨fun p q => by
    induction p using Quotient.inductionOn with
    | h a =>
    induction q using Quotient.inductionOn with
    | h b =>
    exact Quotient.sound (QuotientGroup.rightRel_apply.mpr (Subgroup.mem_top _))⟩
  have : CompactSpace (LeftQuotient (⊤ : Subgroup (torus (G2 F) x))) := inferInstance
  have : IsFiniteMeasure ν := inferInstance
  rw [← Complex.real_smul]
  exact integral_fun_snd (fun p : nSub (F := F) × rationalPoints (G2 F) =>
    φ (leftQuotientMap _ (p.1.val * p.2)))

/-- The orbit integral formula with a constant determined by the torus and unipotent
measures. -/
theorem cell_formula (x : Space (G2 F)) (hx : Regular (G2 F) x)
    (htx : torus (G2 F) x = tSub (F := F))
    (dt : Measure (tSub (F := F))) (du : Measure (nSub (F := F))) [du.IsHaarMeasure]
    (hdh : (P.measures x hx).dh.map Subtype.val = dt.map Subtype.val)
    (φ : LeftQuotient (torus (G2 F) x) → ℂ) (hφ : AEStronglyMeasurable φ (P.measures x hx).ν) :
    ∫ q, φ q ∂(P.measures x hx).ν =
      (dt (iT ⁻¹' (kOpen (F := F) : Set (rationalPoints (G2 F)))) *
          du (jN ⁻¹' (kOpen (F := F) : Set (rationalPoints (G2 F)))))⁻¹.toReal *
        ∫ p : nSub (F := F) × rationalPoints (G2 F),
          φ (leftQuotientMap _ (p.1.val * p.2)) ∂(du.prod
            (P.dg.val.restrict (kSub (F := F) : Set (rationalPoints (G2 F))))) := by
  classical
  have hT : ∀ h ∈ torus (G2 F) x, h ∈ tSub (F := F) := fun h hh => by rw [← htx]; exact hh
  have hHc : IsClosed (torus (G2 F) x : Set (rationalPoints (G2 F))) := (P.measures x hx).closed
  have : SecondCountableTopology (rationalPoints (G2 F)) :=
    rationalPoint_secondCountableTopology F (G2 F)
  have : SecondCountableTopology (torus (G2 F) x) :=
    hHc.isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology
  have : LocallyCompactSpace (torus (G2 F) x) := hHc.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let M := torus (G2 F) x
  let A : Subgroup M := ⊤
  let dm := (P.measures x hx).dh
  let da : Measure A := dm.map (topHomeoGen M).symm
  have : da.IsHaarMeasure := inferInstance
  have : da.IsMulRightInvariant := ⟨fun y => by
    have h : (fun z : A => z * y) = fun z => y * z :=
      funext fun z => Subtype.ext (torus_comm_of_le hT z.val y.val)
    rw [h, map_mul_left_eq_self]⟩
  let : MeasurableSpace (LeftQuotient A) := borel _
  have : BorelSpace (LeftQuotient A) := ⟨rfl⟩
  have : T3Space M := inferInstance
  have : TopologicalSpace.PseudoMetrizableSpace M := inferInstance
  have : SigmaCompactSpace M := inferInstance
  have : dm.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure dm
  have : SecondCountableTopology A :=
    (topHomeoGen M).toHomeomorph.isEmbedding.secondCountableTopology
  have : LocallyCompactSpace A := (topHomeoGen M).toHomeomorph.isClosedEmbedding.locallyCompactSpace
  have : T3Space A := inferInstance
  have : TopologicalSpace.MetrizableSpace A := TopologicalSpace.metrizableSpace_of_t3_secondCountable A
  have : SigmaCompactSpace A := inferInstance
  have : da.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure da
  obtain ⟨ν, hν⟩ := compatibleMeasureExists A isClosed_univ dm da
  have hν1 : ν.real Set.univ = 1 := real_univ_eq_one dm ν hν
  have hK : MeasurableSet (kOpen (F := F) : Set (rationalPoints (G2 F))) :=
    isOpen_kSub.measurableSet
  have hc : dm (iH x ⁻¹' (kOpen (F := F) : Set (rationalPoints (G2 F)))) =
      dt (iT ⁻¹' (kOpen (F := F) : Set (rationalPoints (G2 F)))) := by
    have h1 := congrArg (fun m : Measure (rationalPoints (G2 F)) =>
      m (kOpen (F := F) : Set (rationalPoints (G2 F)))) hdh
    rwa [Measure.map_apply measurable_subtype_coe hK,
      Measure.map_apply measurable_subtype_coe hK] at h1
  rw [cell_integral P x hx htx du ν hν φ hφ, hν1, Complex.ofReal_one, one_mul]
  change ((dm (iH x ⁻¹' (kOpen (F := F) : Set (rationalPoints (G2 F)))) * _)⁻¹.toReal : ℂ) * _ = _
  rw [hc]

end Formula

end Langlands.Endoscopy.LieKernel.SplitMatrix
