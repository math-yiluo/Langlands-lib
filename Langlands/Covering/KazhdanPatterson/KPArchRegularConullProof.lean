import Langlands.Covering.KazhdanPatterson.KPArchRegularConullStatement
import Langlands.Covering.KazhdanPatterson.KPTraceFiniteCut
import Langlands.Global.LocalModularCharacter.PlaceGlue

/-! # Regular semisimple coordinates almost everywhere on the archimedean cover -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Archimedean KPArchRadial JacquetLanglands BaseChange
open _root_.MeasureTheory NumberField KTheory
open scoped Classical _root_.Topology
attribute [local instance] trivialCoefficientAction

section Scalar

variable {F : Type} [Field F]

private def rowDiscriminant (A : GeneralLinear 2 F) (t : F) : F :=
  (t * A.val 0 0 + A.val 1 1) ^ 2 - 4 * (t * A.val.det)

open _root_.Polynomial in
private theorem finite_row_zeros [CharZero F] (A : GeneralLinear 2 F) :
    Set.Finite {t | rowDiscriminant A t = 0} := by
  let a := A.val 0 0
  let d := A.val 1 1
  let D := A.val.det
  let P : F[X] := (X * C a + C d) ^ 2 - C 4 * (X * C D)
  have he (t : F) : P.eval t = (t * a + d) ^ 2 - 4 * (t * D) := by
    simp [P]
    ring
  have hP : P ≠ 0 := by
    intro h
    have hz (t : F) := (he t).symm.trans (show P.eval t = 0 by rw [h, eval_zero])
    have hd : d = 0 := by simpa using hz 0
    have h1 := hz 1
    have h2 := hz (-1)
    rw [hd] at h1 h2
    apply Matrix.GeneralLinearGroup.det_ne_zero A
    change D = 0
    linear_combination (h2 - h1) / 8
  refine (finite_setOfPred_isRoot hP).subset ?_
  intro t ht
  change P.eval t = 0
  rw [he]
  exact ht

private theorem regular_iff_row (A : GeneralLinear 2 F) :
    IsRegularSemisimple A ↔ rowDiscriminant A 1 ≠ 0 := by
  have he : IsRegularSemisimple A ↔ weylDiscriminant A ≠ 0 := by
    refine ⟨fun h => ?_, kpRegular_of_discriminant⟩
    have h' := det_ordinaryWeylDifferential _ h
    exact h'.2 ▸ h'.1.ne_zero
  rw [he, weylDiscriminant_fin_two, sub_ne_zero, ne_comm, Ne, div_eq_iff A.det_ne_zero,
    rowDiscriminant, one_mul, one_mul, Matrix.trace_fin_two, sub_ne_zero]

private theorem regular_of_row {t : F} (ht : t ≠ 0) :
    ∃ B : GeneralLinear 2 F, ∀ M : GeneralLinear 2 F,
      IsRegularSemisimple (B * M) ↔ rowDiscriminant M t ≠ 0 := by
  let B : GeneralLinear 2 F := Matrix.GeneralLinearGroup.mkOfDetNeZero !![t, 0; 0, 1]
    (by simpa [Matrix.det_fin_two] using ht)
  refine ⟨B, fun M => ?_⟩
  rw [regular_iff_row, rowDiscriminant, rowDiscriminant, Units.val_mul, Matrix.det_mul]
  change ((1 : F) * (!![t, 0; 0, 1] * M.val) 0 0 + (!![t, 0; 0, 1] * M.val) 1 1) ^ 2 -
    4 * (1 * (!![t, 0; 0, 1].det * M.val.det)) ≠ 0 ↔ _
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]

end Scalar

section Projection

variable {F : Type} [NormedField F] {G : Type} [Group G]
    [TopologicalSpace G] (q : G →* GeneralLinear 2 F) (hq : Continuous q)

include hq in
private theorem continuous_row :
    Continuous (fun x : G × F => rowDiscriminant (q x.1) x.2) := by
  have h := Units.continuous_val.comp (hq.comp (continuous_fst (Y := F)))
  exact ((continuous_snd.mul (h.matrix_elem 0 0)).add (h.matrix_elem 1 1) |>.pow 2).sub
    (continuous_const.mul (continuous_snd.mul h.matrix_det))

include hq in
private theorem open_regular_projection : IsOpen {x | IsRegularSemisimple (q x)} := by
  simp_rw [regular_iff_row]
  exact isOpen_ne_fun ((continuous_row q hq).comp (continuous_id.prodMk (continuous_const (y := 1))))
    continuous_const

include hq in
private theorem ae_regular_projection [CharZero F] [ProperSpace F] [(𝓝[≠] (0 : F)).NeBot]
    [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (hs : Function.Surjective q) (μ : Measure G) [μ.IsHaarMeasure] [SFinite μ] :
    ∀ᵐ x ∂μ, IsRegularSemisimple (q x) := by
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  let ν : Measure F := Measure.addHaar
  have hm : MeasurableSet {x : G × F | rowDiscriminant (q x.1) x.2 ≠ 0} :=
    (isOpen_ne_fun (continuous_row q hq) continuous_const).measurableSet
  have hf : ∀ᵐ x ∂μ, ∀ᵐ t ∂ν, rowDiscriminant (q x) t ≠ 0 := by
    refine Filter.Eventually.of_forall fun x => ae_iff.mpr ?_
    simpa only [not_ne_iff] using (finite_row_zeros (q x)).measure_zero ν
  have ht : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, rowDiscriminant (q x) t ≠ 0 :=
    (Measure.ae_ae_comm (p := fun x t => rowDiscriminant (q x) t ≠ 0) hm).mp hf
  obtain ⟨t, ht0, ht⟩ := ((ν.ae_ne 0).and ht).exists
  obtain ⟨B, hB⟩ := regular_of_row ht0
  obtain ⟨g, hg⟩ := hs B
  filter_upwards [(measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae ht] with x hx
  have hx' := (hB _).mpr hx
  rwa [← hg, ← map_mul, mul_inv_cancel_left] at hx'

end Projection

private theorem regular_infinite_projection (K : Type) [Field K] [NumberField K]
    {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [LocallyCompactSpace Γ] [SecondCountableTopology Γ] [T2Space Γ]
    (p : Γ →* InfiniteAdelicGL K 2) (hp : Continuous p) (hsurj : Function.Surjective p) :
    let reg := fun y : Γ => ∀ v, IsRegularSemisimple (infiniteCoordinates K 2 (p y) v)
    IsOpen {y | reg y} ∧
      ∀ [MeasurableSpace Γ] [BorelSpace Γ] (μ : Measure Γ) [μ.IsHaarMeasure], ∀ᵐ y ∂μ, reg y := by
  intro reg
  let e := infiniteCoordinates K 2
  let q (v : NumberField.InfinitePlace K) : Γ →* GeneralLinear 2 v.Completion :=
    (Pi.evalMonoidHom _ v).comp (e.toMonoidHom.comp p)
  have hq (v : NumberField.InfinitePlace K) : Continuous (q v) :=
    (continuous_apply v).comp (e.continuous.comp hp)
  have hs (v : NumberField.InfinitePlace K) : Function.Surjective (q v) := by
    intro A
    obtain ⟨y, hy⟩ := hsurj (e.symm (Function.update 1 v A))
    refine ⟨y, ?_⟩
    change e (p y) v = A
    rw [hy, e.apply_symm_apply, Function.update_self]
  constructor
  · change IsOpen {x : Γ | ∀ v, IsRegularSemisimple (q v x)}
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun v => open_regular_projection (G := Γ) (F := v.Completion) (q v) (hq v)
  · intro _ _ μ _
    refine ae_all_iff.mpr fun v => ?_
    obtain ⟨_, _⟩ := exists_normedSpace_real_infiniteCompletion v
    have : ProperSpace v.Completion := FiniteDimensional.proper_real _
    have : CharZero v.Completion := charZero_of_injective_algebraMap (algebraMap K v.Completion).injective
    exact ae_regular_projection (G := Γ) (F := v.Completion) (q v) (hq v) (hs v) μ

/-- The regular semisimple locus in the projected infinite coordinates is
open and has full measure for every Borel Haar measure on the pure cover. -/
theorem kpArchRegularConull : KPArchRegularConullStatement := by
  intro K _ _ n _ hζ C
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  have := C.datum.adelic_isTopologicalGroup C.levels
  intro Γ p reg
  obtain ⟨hp, ht, hc, -, -⟩ := kpPureArchimedeanCover K n 2 _ C.datum C.levels C.proj
  have : LocallyCompactSpace (InfiniteAdelicGL K 2) :=
    (infiniteAdelicGLRealReductive K 2).locallyCompactSpace
  have : LocallyCompactSpace Γ := hp.locallyCompactSpace
  exact regular_infinite_projection K p hp.isLocalHomeomorph.continuous hp.surjective

end Langlands.KazhdanPatterson
