import Langlands.BaseChange.Unitary.SimilitudeRegularLeviFibreOfInputs
import Langlands.BaseChange.Unitary.SimilitudeRegularClassDescription.TwistedClasses
import Langlands.BaseChange.Unitary.SimilitudeMatrixModel
import Langlands.BaseChange.Unitary.SimilitudeChartNormFibre
import Langlands.BaseChange.Unitary.RegularUnitIntegrability
import Langlands.Representation.CuspidalSupport.FiniteBlockShapes
import Langlands.TraceFormula.SingleOrbitGeometricTrace
import Batteries.Tactic.OpenPrivate

/-! # The rational class comparison for regular Levi descent -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open Langlands.GeneralLinear Langlands.GeneralLinear.BruhatNormalForm
open Langlands.Shimura Langlands.TraceFormula

open private ordinaryFibre twistedFibre leviOrdinaryFibre leviTwistedFibre
  from Langlands.BaseChange.Unitary.SimilitudeGlobalComparison
open private coefficientAction_eq_zero from Langlands.BaseChange.Unitary.SimilitudeConstantTermDescent

namespace Langlands.BaseChange.Unitary

section Ambient

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ}
  (C : SimilitudeModel S n) (P : StandardLeviShape C.unitary)

private theorem mem_ambientStandardLevi_iff (h : C.H) :
    h ∈ C.ambientStandardLevi P ↔
      ∀ w, MulEquiv.piUnits h w ∈ (P.blocks w).leviSubgroup (C.unitary.B w) := by
  simp [SimilitudeModel.ambientStandardLevi, Subgroup.mem_pi]

private theorem mem_ambientStandardLevi_iff_entry (h : C.H) :
    h ∈ C.ambientStandardLevi P ↔
      ∀ w i j, (P.blocks w).coordinateBlock i ≠ (P.blocks w).coordinateBlock j →
        h.val w i j = 0 := by
  rw [mem_ambientStandardLevi_iff]
  refine forall_congr' fun w => ?_
  let B := P.blocks w
  rw [mem_leviSubgroup_iff_offBlock_eq_zero]
  constructor
  · intro hb i j hij
    obtain ⟨⟨k, a⟩, rfl⟩ := B.indexEquiv.surjective i
    obtain ⟨⟨l, b⟩, rfl⟩ := B.indexEquiv.surjective j
    apply hb k l a b
    simpa only [B, BlockShape.coordinateBlock, Equiv.symm_apply_apply] using hij
  · intro hb k l a b hkl
    apply hb (B.index k a) (B.index l b)
    change B.coordinateBlock (B.indexEquiv ⟨k, a⟩) ≠ B.coordinateBlock (B.indexEquiv ⟨l, b⟩)
    simpa only [BlockShape.coordinateBlock, Equiv.symm_apply_apply] using hkl

private abbrev blockScalarUnit : C.H := MulEquiv.piUnits.symm (C.blockScalar P)

private theorem mem_ambientStandardLevi_iff_commute (h : C.H) :
    h ∈ C.ambientStandardLevi P ↔ Commute (blockScalarUnit C P) h := by
  rw [mem_ambientStandardLevi_iff_entry]
  have hcomm : Commute (blockScalarUnit C P) h ↔
      ∀ w, C.blockScalar P w * MulEquiv.piUnits h w =
        MulEquiv.piUnits h w * C.blockScalar P w := by
    simp only [Commute, SemiconjBy, ← MulEquiv.piUnits.injective.eq_iff, map_mul,
      MulEquiv.apply_symm_apply, funext_iff, Pi.mul_apply]
  rw [hcomm]
  refine forall_congr' fun w => ?_
  constructor
  · intro hh
    exact comm_diagonalUnits_of_eq_zero _ fun i j hij =>
      hh i j ((C.blockScalar_ne_iff P w i j).mp hij)
  · intro hh i j hij
    exact eq_zero_of_comm_diagonalUnits _ hh ((C.blockScalar_ne_iff P w i j).mpr hij)

private theorem regularCommutant_mem_ambientLevi (m : C.standardLevi P)
    (hm : C.IsRegularSemisimple m.val) {h : C.H} (hh : Commute h (C.matrixUnit m.val)) :
    h ∈ C.ambientStandardLevi P := by
  have ht : C.matrixUnit m.val ∈ C.ambientStandardLevi P := m.property
  have hs := (mem_ambientStandardLevi_iff_commute C P _).mp ht
  exact (mem_ambientStandardLevi_iff_commute C P _).mpr
    (Commute.units_of_val (C.unitary.commute_of_commute_regular hm hs.units_val hh.units_val))

private theorem exists_similitude_of_equal_frameGram (h k : C.H)
    (hGram : C.frameGram k = C.frameGram h) :
    ∃ g : C.G, C.matrixUnit g = h * k⁻¹ := by
  let y := h * k⁻¹
  have he : C.adjoint.units h * h = C.adjoint.units k * k := hGram.symm
  have hy : C.adjoint.units y * y = 1 := by
    calc
      C.adjoint.units y * y = (C.adjoint.units k)⁻¹ * (C.adjoint.units h * h) * k⁻¹ := by
        simp only [y, C.adjoint.units_mul, C.adjoint.units_inv]
        group
      _ = 1 := by rw [he]; group
  have hy' : y * C.adjoint.units y = AlgebraInvolution.scalarUnits (1 : Sˣ) := by
    rw [map_one]
    exact mul_eq_one_comm.mp hy
  exact ⟨C.ofSimilitude y 1 hy', rfl⟩

private theorem conjugator_mem_standardLevi (m : C.standardLevi P)
    (hm : C.IsRegularSemisimple m.val) {h k : C.H}
    (hh : h ∈ C.ambientStandardLevi P) (hk : k ∈ C.ambientStandardLevi P)
    (g : C.G) (hg : MulAut.conj (C.matrixUnit g)⁻¹ (MulAut.conj h (C.matrixUnit m.val)) =
      MulAut.conj k (C.matrixUnit m.val)) : g ∈ C.standardLevi P := by
  let a := k⁻¹ * (C.matrixUnit g)⁻¹ * h
  have ha : MulAut.conj a (C.matrixUnit m.val) = C.matrixUnit m.val := by
    dsimp only [a]
    rw [map_mul, map_mul, MulAut.mul_apply, MulAut.mul_apply, hg, map_inv, MulAut.inv_apply_self]
  have hac : Commute a (C.matrixUnit m.val) := by
    rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at ha
    exact ha
  have haP := regularCommutant_mem_ambientLevi C P m hm hac
  change C.matrixUnit g ∈ C.ambientStandardLevi P
  rw [show C.matrixUnit g = h * a⁻¹ * k⁻¹ by dsimp [a]; group]
  exact (C.ambientStandardLevi P).mul_mem
    ((C.ambientStandardLevi P).mul_mem hh ((C.ambientStandardLevi P).inv_mem haP))
    ((C.ambientStandardLevi P).inv_mem hk)

end Ambient

section Comparison

variable {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (E : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n)
  (P : StandardLeviShape E.base.unitary)

omit [NeZero n] in
private theorem baseChange_mem_upperLevi (m : E.base.standardLevi P) :
    E.baseChange m.val ∈ E.upper.standardLevi (E.upperLeviShape P) := by
  rw [E.upper.mem_standardLevi_iff_offBlock_eq_zero]
  have hm := (E.base.mem_standardLevi_iff_offBlock_eq_zero P m.val).mp m.property
  intro w i j hij
  rw [E.baseChange_matrixUnit]
  change E.coefficientExtend (fun k => (E.base.matrixUnit m.val).val k i j) w = 0
  rw [E.coefficientExtend_apply, hm (E.componentSource w) i j hij, map_zero]

omit [NeZero n] in
private theorem ambientAction_mem_upperLevi {x : E.upper.H}
    (hx : x ∈ E.upper.ambientStandardLevi (E.upperLeviShape P)) :
    E.ambientAction x ∈ E.upper.ambientStandardLevi (E.upperLeviShape P) := by
  rw [mem_ambientStandardLevi_iff_entry] at hx ⊢
  intro w i j hij
  change E.coefficientAction (fun k => x.val k i j) w = 0
  apply coefficientAction_eq_zero E _ w
  intro k hk
  apply hx k i j
  change (P.blocks (E.componentSource k)).coordinateBlock i ≠
    (P.blocks (E.componentSource k)).coordinateBlock j
  rw [hk]
  exact hij

omit [NeZero n] in
private theorem ordinary_lift (hGram : E.base.SimilitudeBlockGramRealization)
    (m : E.base.standardLevi P) (hm : E.base.IsRegularSemisimple m.val)
    (y : ordinaryFibre E m.val) (a : E.base.H)
    (ha : E.base.IsRegularGram m.val a) (hp : E.base.PresentsOrdinaryClass m.val y.val a) :
    ∃ z : leviOrdinaryFibre E P m,
      IsTwistedConjugate ⊤ (MonoidHom.id E.base.G) z.val.val y.val := by
  obtain ⟨h, hha, hy⟩ := hp
  have haP := regularCommutant_mem_ambientLevi E.base P m hm
    (E.base.commute_of_inRegularAlgebra hm ha.1)
  obtain ⟨k, hk, hkh⟩ := hGram P h (hha ▸ haP)
  obtain ⟨g, hg⟩ := exists_similitude_of_equal_frameGram E.base h k hkh
  let z := twistedConj (MonoidHom.id E.base.G) g y.val
  have hz : E.base.matrixUnit z = MulAut.conj k (E.base.matrixUnit m.val) := by
    dsimp [z]
    simp only [map_mul, map_inv, hg, ← hy, MulAut.conj_apply]
    group
  have hzP : z ∈ E.base.standardLevi P := by
    change E.base.matrixUnit z ∈ E.base.ambientStandardLevi P
    rw [hz, MulAut.conj_apply]
    exact (E.base.ambientStandardLevi P).mul_mem
      ((E.base.ambientStandardLevi P).mul_mem hk m.property)
      ((E.base.ambientStandardLevi P).inv_mem hk)
  have hzμ : E.base.multiplier m.val = E.base.multiplier z := by
    rw [y.property.1]
    simp only [z, twistedConj_apply, MonoidHom.id_apply, map_mul, map_inv]
    rw [mul_comm (E.base.multiplier g)⁻¹ (E.base.multiplier y.val),
      mul_assoc, inv_mul_cancel, mul_one]
  refine ⟨⟨⟨z, hzP⟩, hzμ, k, (mem_ambientStandardLevi_iff E.base P k).mp hk, hz.symm⟩, ?_⟩
  exact IsTwistedConjugate.symm ⟨g, Subgroup.mem_top g, rfl⟩

private theorem twisted_lift (hGram : E.upper.SimilitudeBlockGramRealization)
    (m : E.base.standardLevi P) (hm : E.base.IsRegularSemisimple m.val)
    (y : twistedFibre E m.val) (a b : E.upper.H) (c : E.extension.Lˣ)
    (ha : E.IsTwistedClassParameter m.val a b c) (hp : E.PresentsTwistedClass y.val a b c) :
    ∃ z : leviTwistedFibre E P m,
      IsTwistedConjugate ⊤ E.action.toMonoidHom z.val.val y.val := by
  obtain ⟨h, hha, hy, _⟩ := hp
  let PL := E.upperLeviShape P
  let mL : E.upper.standardLevi PL := ⟨E.baseChange m.val, baseChange_mem_upperLevi E P m⟩
  have hmL := E.regular_baseChange hm
  have haP := regularCommutant_mem_ambientLevi E.upper PL mL hmL
    (E.upper.commute_of_inRegularAlgebra hmL ha.1.1)
  have hbP := regularCommutant_mem_ambientLevi E.upper PL mL hmL
    (E.upper.commute_of_inRegularAlgebra hmL ha.2.1)
  obtain ⟨k, hk, hkh⟩ := hGram PL h (hha ▸ haP)
  obtain ⟨g, hg⟩ := exists_similitude_of_equal_frameGram E.upper h k hkh
  let z := twistedConj E.action.toMonoidHom g y.val
  have hz : E.upper.matrixUnit z = k * b * (E.ambientAction k)⁻¹ := by
    change E.upper.matrixUnit (g⁻¹ * y.val * E.action g) = _
    rw [map_mul, map_mul, map_inv, E.action_matrixUnit, hg, map_mul, map_inv, ← hy]
    group
  have hzP : z ∈ E.upper.standardLevi PL := by
    change E.upper.matrixUnit z ∈ E.upper.ambientStandardLevi PL
    rw [hz]
    exact (E.upper.ambientStandardLevi PL).mul_mem
      ((E.upper.ambientStandardLevi PL).mul_mem hk hbP)
      ((E.upper.ambientStandardLevi PL).inv_mem (ambientAction_mem_upperLevi E P hk))
  have hzNorm : MulAut.conj k (E.upper.matrixUnit mL.val) = E.upper.matrixUnit (E.norm z) := by
    rw [E.norm_matrixUnit, hz,
      show k * b * (E.ambientAction k)⁻¹ = (k⁻¹)⁻¹ * b * E.ambientAction k⁻¹ by simp,
      E.orderedNorm_twistedConj_period, ha.2.2.1, MulAut.conj_apply, inv_inv]
  have hzμ := (E.isNormOf_twistedConj y.property g).1
  refine ⟨⟨⟨z, hzP⟩, hzμ, k, (mem_ambientStandardLevi_iff E.upper PL k).mp hk, hzNorm⟩, ?_⟩
  exact IsTwistedConjugate.symm ⟨g, Subgroup.mem_top g, rfl⟩

set_option maxHeartbeats 5000000 in
private theorem compare_fibres (hClass : UnramifiedSimilitudeRegularClassDescription E)
    (hBase : E.base.SimilitudeBlockGramRealization) (hUpper : E.upper.SimilitudeBlockGramRealization)
    (m : E.base.standardLevi P) (hm : E.base.IsRegularSemisimple m.val) :
    SimilitudeRegularLeviFibreComparison E P m := by
  obtain ⟨_, _, _, _, hOrd, _, _, hTwist, _, _, _, _⟩ := hClass m.val hm
  refine ⟨fun y => ⟨y.property.1, y.property.2.choose, y.property.2.choose_spec.2⟩,
    fun y => ⟨y.property.1, y.property.2.choose, y.property.2.choose_spec.2⟩, ?_, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨a, ha, hp⟩ := hOrd y
    exact ordinary_lift E P hBase m hm y a ha hp
  · intro y
    obtain ⟨a, b, c, ha, hp⟩ := hTwist y
    exact twisted_lift E P hUpper m hm y a b c ha hp
  · intro y z
    constructor
    · rintro ⟨g, -, hg⟩
      obtain ⟨_, h, hh, hy⟩ := y.property
      obtain ⟨_, k, hk, hz⟩ := z.property
      have hgc : MulAut.conj (E.base.matrixUnit g)⁻¹ (MulAut.conj h (E.base.matrixUnit m.val)) =
          MulAut.conj k (E.base.matrixUnit m.val) := by
        rw [hy, hz, MulAut.conj_apply, inv_inv, ← hg]
        simp only [MonoidHom.id_apply, map_mul, map_inv]
      have hgP := conjugator_mem_standardLevi E.base P m hm
        ((mem_ambientStandardLevi_iff E.base P h).mpr hh)
        ((mem_ambientStandardLevi_iff E.base P k).mpr hk) g hgc
      exact ⟨⟨g, hgP⟩, Subgroup.mem_top _, Subtype.ext hg⟩
    · rintro ⟨g, -, hg⟩
      exact ⟨g.val, Subgroup.mem_top _, congrArg Subtype.val hg⟩
  · intro y z
    constructor
    · rintro ⟨g, -, hg⟩
      let PL := E.upperLeviShape P
      let mL : E.upper.standardLevi PL :=
        ⟨E.baseChange m.val, baseChange_mem_upperLevi E P m⟩
      have hmL := E.regular_baseChange hm
      obtain ⟨_, h, hh, hy⟩ := y.property
      obtain ⟨_, k, hk, hz⟩ := z.property
      have hN : E.norm z.val.val = g⁻¹ * E.norm y.val.val * g := by
        calc
          E.norm z.val.val = E.norm (twistedConj E.action g y.val.val) :=
            congrArg E.norm hg.symm
          _ = g⁻¹ * E.norm y.val.val * g := by
            unfold UnramifiedSimilitudeDatum.norm
            rw [twistedConj_apply, orderedNorm_twistedConj, E.action_period, MulAut.one_apply]
      have hgc : MulAut.conj (E.upper.matrixUnit g)⁻¹ (MulAut.conj h (E.upper.matrixUnit mL.val)) =
          MulAut.conj k (E.upper.matrixUnit mL.val) := by
        change MulAut.conj (E.upper.matrixUnit g)⁻¹
          (MulAut.conj h (E.upper.matrixUnit (E.baseChange m.val))) = _
        rw [hy, hz, hN]
        simp only [MulAut.conj_inv_apply, map_mul, map_inv]
      have hgP := conjugator_mem_standardLevi E.upper PL mL hmL
        ((mem_ambientStandardLevi_iff E.upper PL h).mpr hh)
        ((mem_ambientStandardLevi_iff E.upper PL k).mpr hk) g hgc
      exact ⟨⟨g, hgP⟩, Subgroup.mem_top _, Subtype.ext hg⟩
    · rintro ⟨g, -, hg⟩
      exact ⟨g.val, Subgroup.mem_top _, congrArg Subtype.val hg⟩

set_option maxHeartbeats 5000000 in
/-- Choose an inclusion-minimal proper standard Levi that contains a rational
conjugate of the regular element and compare the two fibres in that Levi. -/
theorem similitudeRegularLeviFibreReductionOfInputs : SimilitudeRegularLeviFibreReductionOfInputs E := by
  classical
  intro hBase hUpper hClass x hx hell
  let C := E.base
  let A : Set (StandardLeviShape C.unitary) :=
    {Q | C.standardLevi Q ≠ ⊤ ∧ ∃ g : C.G, MulAut.conj g x ∈ C.standardLevi Q}
  have hA : A.Nonempty := by
    unfold SimilitudeModel.IsElliptic at hell
    push Not at hell
    exact hell
  let : Finite (StandardLeviShape C.unitary) :=
    Finite.of_injective (fun Q => Q.blocks) (by
      rintro ⟨B, hB⟩ ⟨B', hB'⟩ h
      cases h
      rfl)
  obtain ⟨Q, hmin⟩ := (Set.toFinite A).exists_minimalFor C.standardLevi A hA
  obtain ⟨hQ, g, hg⟩ := hmin.prop
  let m : C.standardLevi Q := ⟨MulAut.conj g x, hg⟩
  refine ⟨Q, m, g, hQ, rfl, ?_, ?_⟩
  · intro R hR h hh
    have hRA : R ∈ A := by
      refine ⟨fun htop => not_lt_of_ge le_top (htop ▸ hR), h.val * g, ?_⟩
      rw [map_mul, MulAut.mul_apply]
      exact hh
    exact hR.not_ge (hmin.le_of_le hRA hR.le)
  · have hm : C.IsRegularSemisimple m.val := by
      change C.unitary.IsRegularSemisimple (C.matrixUnit (g * x * g⁻¹))
      rw [map_mul, map_mul, map_inv]
      exact C.unitary.isRegularSemisimple_conj hx (C.matrixUnit g)
    exact compare_fibres E Q hClass hBase hUpper m hm

end Comparison

end Langlands.BaseChange.Unitary
