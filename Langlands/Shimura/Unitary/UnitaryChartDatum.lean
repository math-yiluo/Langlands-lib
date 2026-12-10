import Langlands.BaseChange.Unitary.UnramifiedUnitaryDatum
import Langlands.Global.FiniteCompletionLocalField
import Langlands.Shimura.Unitary.FiniteModels
import Langlands.Shimura.Unitary.KottwitzFixedPlaceNorm
import Langlands.Shimura.Unitary.UnitaryChartCentralizerTopology
import Langlands.Shimura.Unitary.UnitaryChartRegularConjugacy
import Langlands.Shimura.Unitary.UnitaryRegularFundamentalLemma
import Mathlib.FieldTheory.Fixed

/-! # The unramified unitary datum of a chart -/

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Topology
open scoped NumberField Matrix TensorProduct Valued WithZero CategoryTheory.MonObj
  Langlands.Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false

namespace Langlands.Shimura.UnitaryFundamentalLemma

open KottwitzLocal KottwitzUnramified Langlands.Global Langlands.Global.AdelicFunctoriality
  Langlands.BaseChange.Unitary

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n p : ℕ} [Fact p.Prime] {D : CentralSimpleUnitaryData E K A n}

local notation "P" => rationalPrimePlace p
local notation "ChartPlaces" => FinitePlacesAbove K P
local notation "barₚ" => placeConj (E := E) P
local notation "L" => fun w : ChartPlaces => adicCompletion K (Subtype.val w)

private def completionData (w : ChartPlaces) : LocalFieldData (L w) where
  topology := inferInstance
  valuativeRel := FiniteCompletion.valuativeRel w.1
  localField := FiniteCompletion.isNonarchimedeanLocalField w.1

omit [IsTotallyComplex K] in
private theorem completionData_discreteValuation (w : ChartPlaces) :
    (completionData w).discreteValuation = (Valued.v : Valuation (L w) ℤᵐ⁰) := by
  let : TopologicalSpace (L w) := (completionData w).topology
  let : ValuativeRel (L w) := (completionData w).valuativeRel
  let : IsNonarchimedeanLocalField (L w) := (completionData w).localField
  apply LocalField.valuation_eq_of_isEquiv_of_surjective
  · intro x y
    change FML.normalizedMultiplicativeValuation (L w) x ≤
      FML.normalizedMultiplicativeValuation (L w) y ↔ Valued.v x ≤ Valued.v y
    simp only [FML.normalizedMultiplicativeValuation, Valuation.map_apply]
    change (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (L w)) _ ≤
      (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (L w)) _ ↔ Valued.v x ≤ Valued.v y
    exact (OrderIsoClass.map_le_map_iff _).trans
      ((Valuation.vle_iff_le (ValuativeRel.valuation (L w))).symm.trans
        (FiniteCompletion.valuativeRel_vle w.1 x y))
  · exact FML.normalizedMultiplicativeValuation_surjective (L w)
  · exact w.1.valuedAdicCompletion_surjective K

variable (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)

/-- The coefficient maps specified by the chart are completed CM conjugation. -/
theorem chart_conj_eq_completedConj (w : ChartPlaces) :
    c.conj w = (completedConj (E := E) w).toRingHom := by
  let : DecidableEq ChartPlaces := Classical.decEq ChartPlaces
  apply RingHom.ext
  intro a
  change c.conj w a = completedConj (E := E) w a
  let t : ∀ v : ChartPlaces, L v := Function.update (fun _ => 0) (barₚ w) a
  let q := PlaceTensor.placeTensorEquiv (K := K) P A
  let y := q.symm (fun v => t v ⊗ₜ[K] (1 : A))
  let X := chartEquiv c.charts y
  have hy (v : ChartPlaces) : q y v = t v ⊗ₜ[K] (1 : A) :=
    congrFun (q.apply_symm_apply _) v
  have hX (v : ChartPlaces) : X v = algebraMap (L v) (Matrix (Fin n) (Fin n) (L v)) (t v) := by
    change c.charts v (q y v) = _
    rw [hy]
    exact (c.charts v).commutes (t v)
  have hY : transportedInvolution D.toSecondKindInvolution c.charts X w =
      algebraMap (L w) (Matrix (Fin n) (Fin n) (L w))
        (completedConj (E := E) w (t (barₚ w))) := by
    unfold transportedInvolution
    rw [show (chartEquiv c.charts).symm X = y from (chartEquiv c.charts).symm_apply_apply y]
    change c.charts w (q (D.rationalInvolution.baseChange _ y) w) = _
    rw [placeTensorEquiv_involution, hy, tensorConj_tmul, AlgebraInvolution.apply_one]
    exact (c.charts w).commutes _
  let i : Fin n := ⟨0, by have := D.rank_gt_one; omega⟩
  have h := c.involution_eq X w i i
  rw [hY, hX] at h
  have ht : t (barₚ w) = a := Function.update_self _ _ _
  simpa [Matrix.algebraMap_matrix_apply, ht] using h.symm

omit [NumberField E] in
private theorem completedConj_cast (w v : ChartPlaces) (h : barₚ w = v) :
    ((RingEquiv.cast (R := L) h.symm).trans (completedConj (E := E) w)) =
      completedConjTo w v h := by
  subst v
  rfl

omit [NumberField E] in
private theorem completedConj_unramifiedQuadratic (hp : IsUnramifiedAt P K)
    (w : ChartPlaces) (h : barₚ w = w) :
    IsUnramifiedQuadratic (completionData w) (completedConjTo w w h) := by
  let s := completedConjTo w w h
  let T := Subgroup.zpowers s
  obtain ⟨a, ha⟩ := exists_fixedPlaceConj_ne w h
  have hs : s ≠ 1 := fun e => ha (DFunLike.congr_fun e a)
  have hs2 : s ^ 2 = 1 := by
    apply RingEquiv.ext
    intro x
    exact fixedPlaceConj_involutive w h x
  have hcard : Nat.card T = 2 := (Nat.card_zpowers s).trans (orderOf_eq_prime hs2 hs)
  let : Finite T := Nat.finite_of_card_ne_zero (by rw [hcard]; decide)
  let : Fintype T := Fintype.ofFinite T
  have hf : FixedPoints.subfield T (L w) = fixedField s := by
    ext x
    change (∀ g : T, g • x = x) ↔ s x = x
    exact ⟨fun hx => hx ⟨s, Subgroup.mem_zpowers s⟩,
      fun hx g => smul_eq_self_of_mem_zpowers g.property hx⟩
  refine ⟨?_, ?_⟩
  · rw [← hf, FixedPoints.finrank_eq_card, ← Nat.card_eq_fintype_card, hcard]
  · obtain ⟨x, hx⟩ := (P).valuedAdicCompletion_surjective ℚ (WithZero.exp (-1))
    let y := FiniteExtension.completionMap P w.1 x
    have hy : s y = y := completedConjTo_completionMap P w w h
      (fun a => DFunLike.congr_fun (RingHom.ext_rat
        ((cmConjugation E K).toRingEquiv.toRingHom.comp (algebraMap ℚ K)) _) a) x
    refine ⟨⟨y, hy⟩, ?_⟩
    rw [completionData_discreteValuation]
    change Valued.v (FiniteExtension.completionMap P w.1 x) = WithZero.exp (-1)
    rw [FiniteExtension.valuation_completionMap, hp w, pow_one, hx]

private def chartConjEquiv (w : ChartPlaces) : L (barₚ w) ≃+* L w :=
  RingEquiv.ofBijective (c.conj w) (by
    rw [chart_conj_eq_completedConj c]
    exact (completedConj (E := E) w).bijective)

private theorem chartConjEquiv_eq (w : ChartPlaces) :
    chartConjEquiv c w = completedConj (E := E) w := by
  apply RingEquiv.ext
  intro a
  change c.conj w a = completedConj (E := E) w a
  exact DFunLike.congr_fun (chart_conj_eq_completedConj c w) a

open FiniteUnitary

/-- The local unramified matrix datum of a chart at an unramified rational prime. -/
abbrev chartUnitaryDatum (hp : IsUnramifiedAt P K) : UnramifiedUnitaryDatum n where
  W := ChartPlaces
  finite := inferInstance
  bar := barₚ
  bar_involutive := placeConj_placeConj P
  B := L
  field := fun _ => inferInstance
  charZero := fun w => Algebra.charZero_of_charZero K (L w)
  localData := completionData
  c := chartConjEquiv c
  continuous_c w := by
    rw [chartConjEquiv_eq]
    exact continuous_completedConjTo w (barₚ w) rfl
  continuous_c_symm w := by
    rw [chartConjEquiv_eq]
    exact continuous_finiteCompletionEquiv_symm (cmConjugation E K).toRingEquiv w.1
  c_involutive x w := by
    simp only [chartConjEquiv_eq]
    exact completedConj_cycle x w
  unramified w h := by
    rw [chartConjEquiv_eq, completedConj_cast]
    exact completedConj_unramifiedQuadratic hp w h
  J w := maxWittUnit (C := (completionData w).Integers) n
  J_hermitian w i j := by
    change chartConjEquiv c w
      ((if j.rev = i then 1 else 0 : (completionData (barₚ w)).Integers) : L (barₚ w)) =
      ((if i.rev = j then 1 else 0 : (completionData w).Integers) : L w)
    have h : j.rev = i ↔ i.rev = j := by
      constructor <;> intro h <;> simpa using (congrArg Fin.rev h).symm
    simp only [h]
    split_ifs <;> simp

variable (hp : IsUnramifiedAt (rationalPrimePlace p) K)

private theorem chartUnitaryDatum_form (w : ChartPlaces) :
    ((chartUnitaryDatum c hp).form w).val = maxWittGram (L w) n ∧
      (((chartUnitaryDatum c hp).form w)⁻¹).val = maxWittGram (L w) n := by
  have h : ((chartUnitaryDatum c hp).form w).val = maxWittGram (L w) n := by
    apply Matrix.ext
    intro i j
    change ((if i.rev = j then 1 else 0 : (completionData w).Integers) : L w) =
      if i.rev = j then 1 else 0
    split_ifs <;> rfl
  exact ⟨h, h⟩

/-- The adjoint of the local datum is the involution transported through the chart. -/
theorem chartUnitaryDatum_involution (x : MatrixProduct K P n) :
    (chartUnitaryDatum c hp).involution x =
      transportedInvolution D.toSecondKindInvolution c.charts x := by
  let T := chartUnitaryDatum c hp
  funext w i j
  change T.involution x w i j = _
  rw [T.involution_apply, (chartUnitaryDatum_form c hp w).1,
    (chartUnitaryDatum_form c hp w).2, c.involution_eq, Matrix.mul_apply]
  have hleft (k : Fin n) :
      (maxWittGram (L w) n * T.conjugateTranspose x w) i k =
        c.conj w (x (barₚ w) k i.rev) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i.rev]
    · simp [maxWittGram]
      rfl
    · intro l _ hl
      simp [maxWittGram, Ne.symm hl]
    · simp
  simp_rw [hleft]
  rw [Finset.sum_eq_single j.rev]
  · simp [maxWittGram]
  · intro k _ hk
    have hrev : k.rev ≠ j := fun h => hk (by simpa using congrArg Fin.rev h)
    simp [maxWittGram, hrev]
  · simp

/-- The matrix coordinates give the same topology and group law on the two linear groups. -/
def chartDatumLinearEquiv : (chartUnitaryDatum c hp).H ≃ₜ* LinearPoints K n p :=
  { MulEquiv.refl (LinearPoints K n p) with
    continuous_toFun := continuous_id
    continuous_invFun := continuous_id }

@[simp] theorem chartDatumLinearEquiv_apply (x : (chartUnitaryDatum c hp).H) :
    chartDatumLinearEquiv c hp x = x := rfl

@[simp] theorem chartDatumLinearEquiv_symm_apply (x : LinearPoints K n p) :
    (chartDatumLinearEquiv c hp).symm x = x := rfl

@[simp] theorem chartDatumLinearEquiv_twist (x : (chartUnitaryDatum c hp).H) :
    chartDatumLinearEquiv c hp ((chartUnitaryDatum c hp).twist x) =
      chartTwist c (chartDatumLinearEquiv c hp x) := by
  apply Units.ext
  exact chartUnitaryDatum_involution c hp (x⁻¹ : (chartUnitaryDatum c hp).H).val

@[simp] theorem chartDatumLinearEquiv_norm (x : (chartUnitaryDatum c hp).H) :
    chartDatumLinearEquiv c hp ((chartUnitaryDatum c hp).norm x) =
      twistedNorm c (chartDatumLinearEquiv c hp x) := by
  change chartDatumLinearEquiv c hp (x * (chartUnitaryDatum c hp).twist x) =
    chartDatumLinearEquiv c hp x * chartTwist c (chartDatumLinearEquiv c hp x)
  rw [map_mul, chartDatumLinearEquiv_twist]

omit [IsTotallyComplex K] in
private theorem completionData_mem_integers (w : ChartPlaces) (x : L w) :
    x ∈ (completionData w).Integers ↔ x ∈ w.1.adicCompletionIntegers K := by
  let : ValuativeRel (L w) := (completionData w).valuativeRel
  change ValuativeRel.valuation (L w) x ≤ 1 ↔ Valued.v x ≤ 1
  rw [← (ValuativeRel.valuation (L w)).map_one, ← (Valued.v : Valuation (L w) ℤᵐ⁰).map_one]
  exact (Valuation.vle_iff_le (ValuativeRel.valuation (L w))).symm.trans
    (FiniteCompletion.valuativeRel_vle w.1 x 1)

/-- The hyperspecial linear level is given by the same integral matrices in both groups. -/
theorem chartDatumLinearEquiv_mem_KH (x : (chartUnitaryDatum c hp).H) :
    x ∈ (chartUnitaryDatum c hp).KH.subgroup ↔
      chartDatumLinearEquiv c hp x ∈ linearLevel K n p := by
  let T := chartUnitaryDatum c hp
  have h (y : T.R) : y ∈ T.order ↔ y ∈ integralMatrices K P n :=
    forall_congr' fun w => forall_congr' fun i => forall_congr' fun j =>
      completionData_mem_integers w (y w i j)
  exact and_congr (h x.val) (h (x⁻¹ : T.H).val)

/-- The chart restricts to a topological group isomorphism onto the local unitary group. -/
def chartDatumUnitaryEquiv : UnitaryPoints p D ≃ₜ* (chartUnitaryDatum c hp).G := by
  let T := chartUnitaryDatum c hp
  let s := D.rationalInvolution.baseChange (BaseField p)
  let e := chartLinearEquiv c
  have he : s.unitary.map e.symm.toMonoidHom = T.G := by
    apply SetLike.ext
    intro y
    rw [Subgroup.mem_map_equiv, T.mem_G_iff]
    change e y = s.inverseUnits (e y) ↔ T.twist y = y
    have htw : T.twist y = chartTwist c y := chartDatumLinearEquiv_twist c hp y
    calc
      e y = s.inverseUnits (e y) ↔ e y = e (chartTwist c y) := by
        change linearUnit c y = s.inverseUnits (linearUnit c y) ↔
          linearUnit c y = linearUnit c (chartTwist c y)
        rw [linearUnit_chartTwist]
      _ ↔ y = chartTwist c y := e.injective.eq_iff
      _ ↔ T.twist y = y := by rw [htw, eq_comm]
  let f := (D.unitaryLocalPointsEquiv (P)).trans
    ((e.symm.subgroupMap s.unitary).trans (MulEquiv.subgroupCongr he))
  have hf (x : UnitaryPoints p D) : (f x : T.H) = chartUnit c x := rfl
  refine { f with continuous_toFun := ?_, continuous_invFun := ?_ }
  · apply IsEmbedding.subtypeVal.continuous_iff.mpr
    change Continuous (fun x => (f x : T.H))
    simpa only [hf] using (chartUnit_isEmbedding c).continuous
  · apply (chartUnit_isEmbedding c).continuous_iff.mpr
    have hcomp : chartUnit c ∘ f.symm = fun y : T.G => (y : T.H) := by
      funext y
      exact (hf (f.symm y)).symm.trans (congrArg Subtype.val (f.apply_symm_apply y))
    change Continuous (chartUnit c ∘ f.symm)
    rw [hcomp]
    exact continuous_subtype_val

@[simp] theorem chartDatumUnitaryEquiv_chartUnit (x : UnitaryPoints p D) :
    chartDatumLinearEquiv c hp ((chartDatumUnitaryEquiv c hp x).val) = chartUnit c x := rfl

/-- Integrality of a unitary point and its inverse gives the unitary level of the local datum. -/
theorem chartDatumUnitaryEquiv_mem_KG (x : UnitaryPoints p D) :
    x ∈ CentralSimpleUnitaryData.unitaryLevel c ↔
      chartDatumUnitaryEquiv c hp x ∈ (chartUnitaryDatum c hp).KG.subgroup := by
  change chartUnit c x ∈ linearLevel K n p ↔
    (chartDatumUnitaryEquiv c hp x).val ∈ (chartUnitaryDatum c hp).KH.subgroup
  exact (chartDatumLinearEquiv_mem_KH c hp (chartDatumUnitaryEquiv c hp x).val).symm

/-- Regular semisimplicity is measured by the same characteristic polynomials. -/
theorem chartDatumUnitaryEquiv_regular_iff (x : UnitaryPoints p D) :
    IsUnitaryRegularSemisimple c x ↔
      (chartUnitaryDatum c hp).IsRegularSemisimple (chartDatumUnitaryEquiv c hp x).val :=
  Iff.rfl

end Langlands.Shimura.UnitaryFundamentalLemma
