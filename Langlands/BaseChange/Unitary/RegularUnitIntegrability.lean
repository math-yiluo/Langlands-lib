import Langlands.BaseChange.Unitary.RegularUnitCentralizerPowers
import Langlands.BaseChange.Unitary.KottwitzUnitOrbitFormula
import Langlands.BaseChange.FiniteAlgebraUnits
import Langlands.HarmonicAnalysis.Distribution.TransposeInvariantProof

/-! Finiteness of the double cosets contributing to regular ordinary unit orbital integrals. -/

noncomputable section

set_option autoImplicit false

open Filter Matrix Topology
open Langlands.HarmonicAnalysis.Distribution
open Langlands.TraceFormula

namespace Langlands.BaseChange.Unitary.UnramifiedUnitaryDatum

universe u v

variable {n : ℕ} (D : UnramifiedUnitaryDatum.{u,v} n)

private abbrev component (w : D.W) (y : D.H) :
    Matrix.GeneralLinearGroup (Fin n) (D.B w) :=
  ContinuousMulEquiv.piUnits y w

private theorem component_charpoly_conj (a y : D.H) (w : D.W) :
    ((a * y * a⁻¹).val w).charpoly = (y.val w).charpoly := by
  change (((D.component w a * D.component w y * (D.component w a)⁻¹).val)).charpoly =
    (D.component w y).val.charpoly
  simp only [Units.val_mul, Matrix.coe_units_inv, Matrix.charpoly_units_conj]

/-- Linear conjugation preserves regular semisimplicity. -/
theorem isRegularSemisimple_conj {x : D.H} (hx : D.IsRegularSemisimple x) (h : D.H) :
    D.IsRegularSemisimple (MulAut.conj h x) := fun w => by
  rw [MulAut.conj_apply, D.component_charpoly_conj]
  exact hx w

private theorem exists_tendsto_conjugator {Z : Type*} {l : Filter Z} {f : Z → D.H}
    {x : D.H} (hx : D.IsRegularSemisimple x) (hf : Tendsto f l (𝓝 x))
    (hchar : ∀ᶠ z in l, ∀ w, ((f z).val w).charpoly = (x.val w).charpoly) :
    ∃ a : Z → D.H, Tendsto a l (𝓝 1) ∧ ∀ᶠ z in l, a z * x * (a z)⁻¹ = f z := by
  classical
  have local_conjugator (w : D.W) :
      ∃ g : Z → Matrix.GeneralLinearGroup (Fin n) (D.B w), Tendsto g l (𝓝 1) ∧
        ∀ᶠ z in l, g z * D.component w x * (g z)⁻¹ = D.component w (f z) := by
    let M := Matrix (Fin n) (Fin n) (D.B w)
    let : IsModuleTopology (D.B w) M :=
      inferInstanceAs (IsModuleTopology (D.B w) (Fin n → Fin n → D.B w))
    obtain ⟨v, hv⟩ := regularCyclicBasis (D.B w) n (x.val w) (hx w)
    let C (y : D.H) := cyclicBasisMatrix (y.val w) v
    have hC : Continuous C := by
      have hcyc : Continuous (fun A : M => cyclicBasisMatrix A v) :=
        continuous_matrix fun i j => (continuous_apply i).comp
          ((continuous_id.pow (j : ℕ)).matrix_mulVec continuous_const)
      exact hcyc.comp ((continuous_apply w).comp Units.continuous_val)
    have hb : Tendsto (C ∘ f) l (𝓝 (hv.unit : M)) := by
      rw [hv.unit_spec]
      exact hC.continuousAt.tendsto.comp hf
    obtain ⟨b, hb, he⟩ := finiteAlgebra_exists_tendsto_unit (F := D.B w) hb
    refine ⟨fun z => b z * hv.unit⁻¹, ?_, ?_⟩
    · simpa only [mul_inv_cancel] using hb.mul (tendsto_const_nhds (x := hv.unit⁻¹))
    · filter_upwards [he, hchar] with z hz hcp
      change (b z : M) = C (f z) at hz
      have hu : IsUnit (C (f z)) := hz ▸ (b z).isUnit
      have hunit : hu.unit = b z := Units.ext (hu.unit_spec.trans hz.symm)
      have heq : D.component w (f z) * (b z * hv.unit⁻¹) =
          (b z * hv.unit⁻¹) * D.component w x := Units.ext (by
        have h := cyclicBasis_conjugator hu hv (hcp w)
        rw [hunit] at h
        exact h)
      rw [← heq, mul_assoc, mul_inv_cancel, mul_one]
  choose g ht he using local_conjugator
  let e : D.H ≃ₜ* (∀ w, Matrix.GeneralLinearGroup (Fin n) (D.B w)) :=
    ContinuousMulEquiv.piUnits
  refine ⟨fun z => e.symm (fun w => g w z), ?_, ?_⟩
  · have hh : Tendsto (fun z w => g w z) l (𝓝 1) := tendsto_pi_nhds.mpr ht
    have h := e.symm.continuous_toFun.continuousAt.tendsto.comp hh
    change Tendsto (fun z => e.symm (fun w => g w z)) l (𝓝 (e.symm 1)) at h
    rwa [map_one] at h
  · filter_upwards [Filter.eventually_all.mpr he] with z hz
    apply e.injective
    simp only [map_mul, map_inv, e.apply_symm_apply]
    exact funext hz

private def charpolyFibre (x : D.G) : Set D.G :=
  {y | ∀ w, (y.val.val w).charpoly = (x.val.val w).charpoly}

private theorem isClosed_charpolyFibre (x : D.G) : IsClosed (D.charpolyFibre x) := by
  let f (y : D.G) (w : D.W) := charpolyCoeffs n (D.component w y.val)
  have hf : Continuous f := continuous_pi fun w =>
    (continuous_charpolyCoeffs n).comp ((continuous_apply w).comp
      (ContinuousMulEquiv.piUnits.continuous_toFun.comp continuous_subtype_val))
  convert isClosed_singleton.preimage (f := f) hf using 1
  ext y
  change (∀ w, (y.val.val w).charpoly = (x.val.val w).charpoly) ↔ f y = f x
  exact ⟨fun h => funext fun w => funext fun i => congrArg (fun p => p.coeff i.val) (h w),
    fun h w => charpoly_eq_of_coeff_eq _ _ (congrFun (congrFun h w))⟩

private theorem eventually_compactLevel_conjugate {x : D.G}
    (hx : D.IsRegularSemisimple x.val) (y : D.charpolyFibre x) :
    ∀ᶠ z : D.charpolyFibre x in 𝓝 y,
      ∃ k ∈ D.KG.subgroup, k * y.val * k⁻¹ = z.val := by
  classical
  have hy : D.IsRegularSemisimple y.val.val := fun w => y.property w ▸ hx w
  let f (z : D.charpolyFibre x) : D.H := z.val.val
  have hf : Tendsto f (𝓝 y) (𝓝 y.val.val) :=
    (continuous_subtype_val.comp continuous_subtype_val).continuousAt
  obtain ⟨a, ha, he⟩ := D.exists_tendsto_conjugator hy hf
    (Filter.Eventually.of_forall fun z w => (z.property w).trans (y.property w).symm)
  let pH (z : D.charpolyFibre x) := (a z)⁻¹ * D.twist (a z)
  have hpH : Tendsto pH (𝓝 y) (𝓝 1) := by
    have ht := D.continuous_twist.continuousAt.tendsto.comp ha
    change Tendsto (fun z => D.twist (a z)) (𝓝 y) (𝓝 (D.twist 1)) at ht
    rw [map_one] at ht
    simpa only [inv_one, mul_one] using ha.inv.mul ht
  let p (z : D.charpolyFibre x) : selfAdjointCentralizer y.val hy :=
    if h : a z * y.val.val * (a z)⁻¹ = z.val.val then conjugatorParameter y.val hy (a z) h
    else 1
  have hp : Tendsto p (𝓝 y) (𝓝 1) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_subtype_rng.mpr
    refine hpH.congr' ?_
    exact he.mono fun z hz => by
      change pH z = (p z).val.val
      dsimp only [p]
      rw [dite_eq_left hz]
      rfl
  have hK : (D.KH.subgroup : Set D.H) ∈ 𝓝 1 :=
    D.KH.openSubgroup.isOpen.mem_nhds (D.KH.subgroup.one_mem)
  let U : Set (D.linearCentralizer y.val) := Subtype.val ⁻¹' (D.KH.subgroup : Set D.H)
  have hU : U ∈ 𝓝 1 := continuous_subtype_val.continuousAt.tendsto hK
  have hsq := hp.eventually (D.eventually_exists_selfAdjoint_sq y.val hy hU)
  filter_upwards [he, ha.eventually hK, hsq] with z hz haK hs
  obtain ⟨s, hsK, hs⟩ := hs
  let v : D.H := s.val.val
  have hv : D.twist v = v⁻¹ := by
    have e := congrArg Subtype.val s.property
    change (D.twist v)⁻¹ = v at e
    exact inv_eq_iff_eq_inv.mp e
  have hs' : v ^ 2 = pH z := by
    have h := congrArg (fun t : selfAdjointCentralizer y.val hy => t.val.val) hs
    change v ^ 2 = (p z).val.val at h
    dsimp only [p] at h
    rwa [dite_eq_left hz] at h
  let k := a z * v
  have hk : k ∈ D.G := by
    apply (D.mem_G_iff k).mpr
    change D.twist (a z * v) = a z * v
    rw [map_mul, hv]
    calc
      _ = a z * (pH z) * v⁻¹ := by dsimp [pH]; group
      _ = _ := by rw [← hs', pow_two]; group
  refine ⟨⟨k, hk⟩, D.KH.subgroup.mul_mem haK hsK, Subtype.ext ?_⟩
  change k * y.val.val * k⁻¹ = z.val.val
  have hc : Commute v y.val.val := (D.mem_linearCentralizer_iff).mp s.val.property
  calc
    _ = a z * (v * y.val.val * v⁻¹) * (a z)⁻¹ := by dsimp [k]; group
    _ = z.val.val := by rw [hc.eq, mul_assoc y.val.val, mul_inv_cancel, mul_one, hz]

/-- The ordinary unit orbital integral at a regular element has finite double-coset support. -/
theorem finite_regularUnitDoubleCosets (x : D.G) (hx : D.IsRegularSemisimple x.val) :
    Finite (compactOpenTwistedDoubleCosets (MonoidHom.id D.G) x D.KG.openSubgroup) := by
  classical
  let S := D.charpolyFibre x
  let T : Set S := Subtype.val ⁻¹' (D.KG.subgroup : Set D.G)
  let C (y : S) : Set S := {z | ∃ k ∈ D.KG.subgroup, k * y.val * k⁻¹ = z.val}
  have hT : IsCompact T :=
    (D.isClosed_charpolyFibre x).isClosedEmbedding_subtypeVal.isCompact_preimage D.KG.isCompact
  have hC (y : S) : IsOpen (C y) := isOpen_iff_mem_nhds.mpr fun z hz => by
    obtain ⟨a, ha, haz⟩ := hz
    refine (D.eventually_compactLevel_conjugate hx z).mono ?_
    rintro w ⟨b, hb, hbw⟩
    refine ⟨b * a, D.KG.subgroup.mul_mem hb ha, ?_⟩
    calc
      _ = b * (a * y.val * a⁻¹) * b⁻¹ := by group
      _ = _ := by rw [haz, hbw]
  have hcover : T ⊆ ⋃ y : S, C y := fun y _ =>
    Set.mem_iUnion.mpr ⟨y, 1, D.KG.subgroup.one_mem, by simp⟩
  obtain ⟨F, hF⟩ := hT.elim_finite_subcover C hC hcover
  let J := compactOpenTwistedDoubleCosets (MonoidHom.id D.G) x D.KG.openSubgroup
  let point (d : J) : S := ⟨d.val.out⁻¹ * x * d.val.out, fun w => by
    have h := D.component_charpoly_conj d.val.out.val⁻¹ x.val w
    rw [inv_inv] at h
    exact h⟩
  have code_exists (d : J) : ∃ y : (F : Set S), point d ∈ C y.val := by
    have h := hF (show point d ∈ T from d.property)
    obtain ⟨y, hy⟩ := Set.mem_iUnion.mp h
    obtain ⟨hyF, hpy⟩ := Set.mem_iUnion.mp hy
    exact ⟨⟨y, hyF⟩, hpy⟩
  let code (d : J) := (code_exists d).choose
  let := F.finite_toSet.to_subtype
  refine Finite.of_injective code ?_
  intro d e h
  obtain ⟨a, ha, hap⟩ := (code_exists d).choose_spec
  obtain ⟨b, hb, hbp⟩ := (code_exists e).choose_spec
  change a * (code d).val.val * a⁻¹ = (point d).val at hap
  change b * (code e).val.val * b⁻¹ = (point e).val at hbp
  have hcen : (code d).val.val = (code e).val.val := congrArg (fun y => y.val.val) h
  let k := b * a⁻¹
  have hk : k ∈ D.KG.subgroup := D.KG.subgroup.mul_mem hb (D.KG.subgroup.inv_mem ha)
  have heq : k * (point d).val * k⁻¹ = (point e).val := by
    rw [← hap, hcen, ← hbp]
    dsimp [k]
    group
  let c := e.val.out * k * d.val.out⁻¹
  have hcx : c * x = x * c := by
    calc
      _ = e.val.out * (k * (point d).val * k⁻¹) * k * d.val.out⁻¹ := by
        dsimp [c, point]
        group
      _ = _ := by rw [heq]; dsimp [point, c]; group
  have hc : c ∈ D.centralizer x := by
    change c⁻¹ * x * c = x
    rw [mul_assoc, ← hcx, inv_mul_cancel_left]
  have hde : DoubleCoset.mk (D.centralizer x) D.KG.subgroup d.val.out =
      DoubleCoset.mk (D.centralizer x) D.KG.subgroup e.val.out :=
    DoubleCoset.eq.mpr ⟨c, hc, k⁻¹, D.KG.subgroup.inv_mem hk, by dsimp [c]; group⟩
  exact Subtype.ext (by simpa only [DoubleCoset.out_eq'] using hde)

end Langlands.BaseChange.Unitary.UnramifiedUnitaryDatum
