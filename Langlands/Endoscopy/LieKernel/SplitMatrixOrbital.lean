import Langlands.Endoscopy.LieKernel.SplitMatrixCell
import Langlands.Endoscopy.LieKernel.SplitMatrixFourier

/-! # Split orbital integrals of `GL₂` and the Fourier transform -/

noncomputable section

namespace Langlands.Endoscopy.LieKernel.SplitMatrix

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology HarmonicAnalysis HarmonicAnalysis.UnitConjugation
open MeasureTheory QuotientIntegration
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
  LieKernel.Instances ENNReal

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

attribute [local instance] locallyOfFiniteType_G2 measurableSpaceF borelSpaceF secondCountableF
  lam_isAddHaarMeasure t2Space_F isModuleTopology_space t2Space_points locallyCompactSpace_points

theorem continuous_unip : Continuous (unip : F → GL (Fin 2) F) := by
  rw [Units.continuous_iff]
  constructor
  · refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j
    · exact continuous_const
    · exact continuous_id
    · exact continuous_const
    · exact continuous_const
  · refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j
    · exact continuous_const
    · exact continuous_neg
    · exact continuous_const
    · exact continuous_const

theorem matHomeo_symm_unip_mem (u : F) : matHomeo.symm (unip u) ∈ nSub (F := F) :=
  (mem_nSub_iff _).mpr ⟨u, by rw [← matHomeo_apply, ContinuousMulEquiv.apply_symm_apply]⟩

/-- The unipotent coordinate. -/
def nHomeo : F ≃ₜ nSub (F := F) where
  toFun u := ⟨matHomeo.symm (unip u), matHomeo_symm_unip_mem u⟩
  invFun n := (mat n.val : Matrix (Fin 2) (Fin 2) F) 0 1
  left_inv u := by
    simp only
    rw [← matHomeo_apply, ContinuousMulEquiv.apply_symm_apply]
    rfl
  right_inv n := by
    obtain ⟨u, hu⟩ := (mem_nSub_iff _).mp n.2
    apply Subtype.ext
    simp only
    rw [hu]
    apply mat.injective
    rw [← matHomeo_apply, ContinuousMulEquiv.apply_symm_apply, hu]
    rfl
  continuous_toFun := (matHomeo.symm.continuous.comp continuous_unip).subtype_mk _
  continuous_invFun := (continuous_mat_entry 0 1).comp continuous_subtype_val

theorem mat_nHomeo (u : F) : mat (nHomeo u).val = unip u := by
  change mat (matHomeo.symm (unip u)) = unip u
  rw [← matHomeo_apply, ContinuousMulEquiv.apply_symm_apply]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem unip_inv (u : F) : (unip u)⁻¹ = unip (-u) := by
  rw [inv_eq_iff_mul_eq_one, ← unip_add, add_neg_cancel]
  ext i j; fin_cases i <;> fin_cases j <;> simp [unip]

/-- The inverse of a unipotent coordinate acts by conjugation. -/
theorem nHomeo_inv_smul (u : F) (M : Matrix (Fin 2) (Fin 2) F) :
    (nHomeo u).val⁻¹ • coord M =
      coord ((unip (-u) : Matrix (Fin 2) (Fin 2) F) * M * (unip u : Matrix (Fin 2) (Fin 2) F)) := by
  rw [smul_coord, map_inv, mat_nHomeo, unip_inv, unip_inv, neg_neg]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem unip_conj_diag (p s u : F) :
    (unip (-u) : Matrix (Fin 2) (Fin 2) F) * Matrix.diagonal ![p, s] *
        (unip u : Matrix (Fin 2) (Fin 2) F) = !![p, (p - s) * u; 0, s] := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_diagonal, Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp [unip] <;> ring

theorem nHomeo_add (u v : F) : nHomeo (u + v) = nHomeo u * nHomeo v := by
  apply Subtype.ext
  apply mat.injective
  rw [Subgroup.coe_mul, map_mul, mat_nHomeo, mat_nHomeo, mat_nHomeo, unip_add]

/-- The unipotent Haar measure transported from `F`. -/
def du (ψ : UnitaryAdditiveCharacter F) : Measure (nSub (F := F)) := (lam ψ).map nHomeo

theorem du_isMulLeftInvariant (ψ : UnitaryAdditiveCharacter F) : (du ψ).IsMulLeftInvariant := by
  refine ⟨fun n => ?_⟩
  obtain ⟨u, rfl⟩ := nHomeo.surjective n
  have hn : Measurable (nHomeo (F := F)) := nHomeo.continuous.measurable
  have hm : Measurable (fun m : nSub (F := F) => nHomeo u * m) := (continuous_const.mul continuous_id).measurable
  unfold du
  rw [Measure.map_map hm hn]
  have : (fun m : nSub (F := F) => nHomeo u * m) ∘ nHomeo = nHomeo ∘ (fun v => u + v) := by
    funext v
    simp [nHomeo_add]
  rw [this, ← Measure.map_map hn (measurable_const_add u), map_add_left_eq_self]

theorem du_isHaarMeasure (ψ : UnitaryAdditiveCharacter F) : (du ψ).IsHaarMeasure := by
  have := du_isMulLeftInvariant ψ
  let S : Set F := {x | ValuativeRel.valuation F x ≤ 1}
  have hSc : IsCompact S := IsNonarchimedeanLocalField.isCompact_closedBall F 1
  have hSo : IsOpen S := (ValuativeRel.valuation F).isOpen_integer
  have hK : IsCompact (nHomeo '' S) := hSc.image nHomeo.continuous
  refine Measure.isHaarMeasure_of_isCompact_nonempty_interior (du ψ) (nHomeo '' S) hK ?_ ?_ ?_
  · rw [(nHomeo.isOpenMap S hSo).interior_eq]
    exact ⟨nHomeo 0, 0, by simp [S], rfl⟩
  · unfold du
    rw [Measure.map_apply nHomeo.continuous.measurable hK.isClosed.measurableSet,
      nHomeo.preimage_image]
    exact (hSo.measure_pos (lam ψ) ⟨0, by simp [S]⟩).ne'
  · unfold du
    rw [Measure.map_apply nHomeo.continuous.measurable hK.isClosed.measurableSet,
      nHomeo.preimage_image]
    exact hSc.measure_lt_top.ne

theorem continuous_coord : Continuous (coord (F := F)) :=
  IsModuleTopology.continuous_of_linearMap (coord (F := F)).toLinearMap

theorem continuous_coord_symm : Continuous (coord (F := F)).symm :=
  IsModuleTopology.continuous_of_linearMap (coord (F := F)).symm.toLinearMap

/-- The adjoint action is jointly continuous. -/
theorem continuous_smul_space :
    Continuous (fun p : rationalPoints (G2 F) × Space (G2 F) => p.1 • p.2) := by
  have h : (fun p : rationalPoints (G2 F) × Space (G2 F) => p.1 • p.2) = fun p =>
      coord ((mat p.1 : Matrix (Fin 2) (Fin 2) F) * coord.symm p.2 *
        (((mat p.1)⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) :=
    funext fun p => smul_coord' p.1 p.2
  rw [h]
  refine continuous_coord.comp ?_
  have hm : Continuous (fun g : rationalPoints (G2 F) => (mat g : Matrix (Fin 2) (Fin 2) F)) :=
    Units.continuous_val.comp continuous_mat
  have hi : Continuous (fun g : rationalPoints (G2 F) =>
      (((mat g)⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) :=
    Units.continuous_coe_inv.comp continuous_mat
  exact ((hm.comp continuous_fst).matrix_mul (continuous_coord_symm.comp continuous_snd)).matrix_mul
    (hi.comp continuous_fst)

set_option maxHeartbeats 50000 in
theorem continuous_inv_points : Continuous (fun g : rationalPoints (G2 F) => g⁻¹) := by
  have : IsTopologicalGroup (rationalPoints (G2 F)) := rationalPoint_isTopologicalGroup F (G2 F)
  exact continuous_inv

set_option maxHeartbeats 50000 in
theorem continuous_inv_smul (x : Space (G2 F)) :
    Continuous (fun g : rationalPoints (G2 F) => g⁻¹ • x) := by
  have h2 : Continuous (fun g : rationalPoints (G2 F) => (g⁻¹, x)) :=
    continuous_inv_points.prodMk continuous_const
  have h3 := (continuous_smul_space (F := F)).comp h2
  exact h3

/-- The unipotent-times-compact integral attached to an orbit. -/
def nkIntegral (ψ : UnitaryAdditiveCharacter F) (dg : Measure (rationalPoints (G2 F)))
    (φ : Space (G2 F) → ℂ) (x : Space (G2 F)) : ℂ :=
  ∫ q : F × rationalPoints (G2 F), φ (q.2⁻¹ • ((nHomeo q.1).val⁻¹ • x))
    ∂((lam ψ).prod (dg.restrict (kSub (F := F) : Set (rationalPoints (G2 F)))))

/-- The Iwasawa constant attached to the torus measure. -/
def iwasawaConst (ψ : UnitaryAdditiveCharacter F) (dt : Measure (tSub (F := F))) : ℝ :=
  (dt (iT ⁻¹' (kOpen (F := F) : Set (rationalPoints (G2 F)))) *
    du ψ (jN ⁻¹' (kOpen (F := F) : Set (rationalPoints (G2 F)))))⁻¹.toReal

/-- A regular split orbital integral in unipotent and compact coordinates. -/
theorem orbitalIntegral_eq_nk {ψ : UnitaryAdditiveCharacter F} (P : Kernel (G2 F) ψ)
    (x : Space (G2 F)) (hx : Regular (G2 F) x) (htx : torus (G2 F) x = tSub (F := F))
    (dt : Measure (tSub (F := F)))
    (hdh : (P.measures x hx).dh.map Subtype.val = dt.map Subtype.val)
    (φ : Space (G2 F) → ℂ) (hφ : Continuous φ) :
    ActionOrbital.orbitalIntegral (rationalPoints (G2 F)) x (P.measures x hx).ν φ =
      iwasawaConst ψ dt * nkIntegral ψ P.dg.val φ x := by
  have := du_isHaarMeasure ψ
  have := P.dg.2
  have : SecondCountableTopology (rationalPoints (G2 F)) :=
    rationalPoint_secondCountableTopology F (G2 F)
  have hg : Continuous (fun g : rationalPoints (G2 F) => φ (g⁻¹ • x)) :=
    hφ.comp (continuous_inv_smul x)
  have hcont : Continuous (ActionOrbital.orbitFunction (rationalPoints (G2 F)) x φ) :=
    hg.quotient_lift _
  have hae : AEStronglyMeasurable (ActionOrbital.orbitFunction (rationalPoints (G2 F)) x φ)
      (P.measures x hx).ν := hcont.aestronglyMeasurable
  have hcf := cell_formula P x hx htx dt (du ψ) hdh _ hae
  refine hcf.trans ?_
  unfold iwasawaConst nkIntegral
  congr 1
  have hmap : (du ψ).prod (P.dg.val.restrict (kSub (F := F) : Set (rationalPoints (G2 F)))) =
      ((lam ψ).prod (P.dg.val.restrict (kSub (F := F) : Set (rationalPoints (G2 F))))).map
        ((nHomeo.prodCongr (Homeomorph.refl (rationalPoints (G2 F)))).toMeasurableEquiv) := by
    unfold du
    have hid : (P.dg.val.restrict (kSub (F := F) : Set (rationalPoints (G2 F)))).map id =
        P.dg.val.restrict (kSub (F := F) : Set (rationalPoints (G2 F))) := Measure.map_id
    conv_lhs => rw [← hid]
    rw [Measure.map_prod_map _ _ nHomeo.continuous.measurable measurable_id]
    rfl
  rw [hmap, integral_map_equiv]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  simp only
  change φ ((((nHomeo q.1).val * q.2)⁻¹) • x) = _
  rw [mul_inv_rev, mul_smul]

set_option maxHeartbeats 400000 in
/-- Integrability of a compactly supported function along a closed family of orbit points,
over a compact set of conjugators. -/
theorem integrable_conj {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y]
    [BorelSpace Y] [SecondCountableTopology Y] (ν : Measure Y) [IsFiniteMeasureOnCompacts ν]
    [SFinite ν] (dg : Measure (rationalPoints (G2 F))) [IsFiniteMeasureOnCompacts dg] [SFinite dg]
    (c : Y → Space (G2 F)) (hc : Continuous c) (π : Space (G2 F) → Y) (hπ : Continuous π)
    (hπc : ∀ y, π (c y) = y) (φ : Space (G2 F) → ℂ) (hφ : Continuous φ)
    (hφs : HasCompactSupport φ) :
    Integrable (fun q : Y × rationalPoints (G2 F) => φ (q.2⁻¹ • c q.1))
      (ν.prod (dg.restrict (kSub (F := F) : Set (rationalPoints (G2 F))))) := by
  have : SecondCountableTopology (rationalPoints (G2 F)) :=
    rationalPoint_secondCountableTopology F (G2 F)
  set K : Set (rationalPoints (G2 F)) := (kSub (F := F) : Set (rationalPoints (G2 F)))
  have hKc : IsCompact K := isCompact_kSub
  have hKm : MeasurableSet K := isOpen_kSub.measurableSet
  have hcont : Continuous (fun q : Y × rationalPoints (G2 F) => φ (q.2⁻¹ • c q.1)) := by
    have h1 : Continuous (fun q : Y × rationalPoints (G2 F) => (q.2⁻¹, c q.1)) :=
      (continuous_inv_points.comp continuous_snd).prodMk (hc.comp continuous_fst)
    have h2 := (continuous_smul_space (F := F)).comp h1
    exact hφ.comp h2
  -- the compact set of orbit points
  set C : Set (Space (G2 F)) :=
    (fun p : rationalPoints (G2 F) × Space (G2 F) => p.1 • p.2) '' (K ×ˢ tsupport φ)
  have hC : IsCompact C := (hKc.prod hφs).image continuous_smul_space
  set S : Set Y := π '' C
  have hS : IsCompact S := hC.image hπ
  have hprod : ν.prod (dg.restrict K) = (ν.prod dg).restrict (Set.univ ×ˢ K) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [hprod]
  refine IntegrableOn.of_forall_sdiff_eq_zero (s := S ×ˢ K) ?_ (MeasurableSet.univ.prod hKm) ?_
  · exact hcont.continuousOn.integrableOn_compact (hS.prod hKc)
  · rintro ⟨y, g⟩ ⟨⟨-, hg⟩, hyS⟩
    by_contra hne
    apply hyS
    refine ⟨?_, hg⟩
    have hmem : g⁻¹ • c y ∈ tsupport φ := subset_tsupport _ hne
    refine ⟨c y, ⟨(g, g⁻¹ • c y), ⟨hg, hmem⟩, ?_⟩, hπc y⟩
    simp only [smul_inv_smul]

end Langlands.Endoscopy.LieKernel.SplitMatrix
