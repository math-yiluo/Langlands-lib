import Langlands.BaseChange.Unitary.UnramifiedSimilitude
import Langlands.TraceFormula.TwistedOrbitalConjugation

/-! # Regular conjugacy and centralizers for unitary similitudes -/

noncomputable section

set_option autoImplicit false

open Langlands.Shimura Langlands.TraceFormula Topology

namespace Langlands.BaseChange.Unitary

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

/-- The characteristic polynomial is separable in each coefficient field. -/
abbrev IsRegularSemisimple (γ : C.G) : Prop := C.unitary.IsRegularSemisimple (C.matrixUnit γ)

/-- Stable conjugacy is ambient conjugacy with the same multiplier. -/
def IsStablyConjugate (γ x : C.G) : Prop :=
  C.multiplier γ = C.multiplier x ∧
    ∃ h : C.H, (MulAut.conj h) (C.matrixUnit γ) = C.matrixUnit x

/-- The ordinary centralizer in the similitude group. -/
abbrev centralizer (γ : C.G) : Subgroup C.G := Subgroup.centralizer {γ}

theorem isClosed_centralizer [IsTopologicalRing S] [T2Space S] (γ : C.G) :
    IsClosed (C.centralizer γ : Set C.G) := by
  have he : (C.centralizer γ : Set C.G) = {x | x * γ = γ * x} := by
    ext x
    exact Subgroup.mem_centralizer_singleton_iff
  rw [he]
  exact isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)

private abbrev scalarUnit : Sˣ →* C.H := AlgebraInvolution.scalarUnits

private theorem mem_similitudes_iff_twist (y : C.H) (s : Sˣ) :
    (y, s) ∈ C.adjoint.similitudes ↔ y = C.scalarUnit s * C.unitary.twist y := Iff.rfl

private theorem matrixUnit_twist (g : C.G) :
    C.scalarUnit (C.multiplier g) * C.unitary.twist (C.matrixUnit g) = C.matrixUnit g :=
  ((C.mem_similitudes_iff_twist _ _).mp g.property).symm

private theorem twist_conj_of_commute {γ x : C.G} (hγ : C.IsRegularSemisimple γ)
    (h : C.H) (hh : (MulAut.conj h) (C.matrixUnit γ) = C.matrixUnit x)
    (hν : C.multiplier γ = C.multiplier x) {y : C.H} (hy : Commute y (C.matrixUnit γ)) :
    C.unitary.twist ((MulAut.conj h) y) = (MulAut.conj h) (C.unitary.twist y) := by
  let θ := C.unitary.twist
  let c := C.scalarUnit (C.multiplier γ)
  have he : θ ((MulAut.conj h) (C.matrixUnit γ)) = (MulAut.conj h) (θ (C.matrixUnit γ)) := by
    apply mul_left_cancel (a := c)
    calc
      c * θ ((MulAut.conj h) (C.matrixUnit γ)) = C.matrixUnit x := by
        rw [hh]
        simpa only [c, θ, hν] using C.matrixUnit_twist x
      _ = (MulAut.conj h) (c * θ (C.matrixUnit γ)) := by rw [C.matrixUnit_twist, hh]
      _ = c * (MulAut.conj h) (θ (C.matrixUnit γ)) := by
        simp only [map_mul, MulAut.conj_apply]
        have hc := AlgebraInvolution.scalarUnits_commute (A := C.unitary.R) (C.multiplier γ) h
        change Commute c h at hc
        rw [← hc.eq]
        group
  change θ ((MulAut.conj h) y) = (MulAut.conj h) (θ y)
  simp only [MulAut.conj_apply, map_mul, map_inv] at he ⊢
  let a := h⁻¹ * θ h
  have haθ : Commute a (θ (C.matrixUnit γ)) := by
    calc
      a * θ (C.matrixUnit γ) = h⁻¹ * (θ h * θ (C.matrixUnit γ) * (θ h)⁻¹) * θ h := by
        dsimp [a]
        group
      _ = θ (C.matrixUnit γ) * a := by rw [he]; dsimp [a]; group
  have hc (z : C.H) (hz : Commute z (θ (C.matrixUnit γ))) : Commute z (C.matrixUnit γ) := by
    rw [← C.matrixUnit_twist γ]
    exact (AlgebraInvolution.scalarUnits_commute (C.multiplier γ) z).symm.mul_right hz
  have ha := hc a haθ
  have hyθ := hc (θ y) (hy.map θ)
  have hcomm := Commute.units_of_val (C.unitary.commute_of_commute_regular hγ ha.units_val hyθ.units_val)
  calc
    _ = h * (a * θ y) * (θ h)⁻¹ := by dsimp [a]; group
    _ = _ := by rw [hcomm.eq]; dsimp [a]; group

variable [IsTopologicalRing S] [T2Space S] [NeZero n]

theorem mem_centralizer_iff {γ x : C.G} :
    x ∈ C.centralizer γ ↔ Commute (C.matrixUnit x) (C.matrixUnit γ) := by
  rw [Subgroup.mem_centralizer_singleton_iff]
  exact ⟨fun h => (show Commute x γ from h).map C.matrixUnit,
    fun h => C.matrixUnit_injective (by simpa only [map_mul] using h.eq)⟩

/-- An ambient stable conjugator identifies the ordinary regular centralizers and preserves
all their multipliers. -/
def centralizerConj {γ x : C.G} (hγ : C.IsRegularSemisimple γ) (h : C.H)
    (hh : (MulAut.conj h) (C.matrixUnit γ) = C.matrixUnit x)
    (hν : C.multiplier γ = C.multiplier x) : C.centralizer γ ≃ₜ* C.centralizer x := by
  let e := MulAut.conj h
  have hcomm (y : C.H) : Commute (e y) (C.matrixUnit x) ↔ Commute y (C.matrixUnit γ) :=
    hh ▸ Commute.conj_iff h
  have hmem (y : C.H) (s : Sˣ) (hy : Commute y (C.matrixUnit γ)) :
      (e y, s) ∈ C.adjoint.similitudes ↔ (y, s) ∈ C.adjoint.similitudes := by
    rw [C.mem_similitudes_iff_twist, C.mem_similitudes_iff_twist,
      C.twist_conj_of_commute hγ h hh hν hy]
    have he : e (C.scalarUnit s) = C.scalarUnit s := by
      change h * C.scalarUnit s * h⁻¹ = _
      rw [← (AlgebraInvolution.scalarUnits_commute (A := C.unitary.R) s h).eq,
        mul_assoc, mul_inv_cancel, mul_one]
    have hp : e (C.scalarUnit s * C.unitary.twist y) = C.scalarUnit s * e (C.unitary.twist y) := by
      rw [map_mul, he]
    rw [← hp]
    exact e.injective.eq_iff
  let forward (z : C.centralizer γ) : C.centralizer x :=
    have hz := C.mem_centralizer_iff.mp z.property
    ⟨⟨(e (C.matrixUnit z.val), C.multiplier z.val), (hmem _ _ hz).mpr z.val.property⟩,
      C.mem_centralizer_iff.mpr ((hcomm _).mpr hz)⟩
  let backward (z : C.centralizer x) : C.centralizer γ :=
    have hz : Commute (e.symm (C.matrixUnit z.val)) (C.matrixUnit γ) := (hcomm _).mp
      (by simpa only [MulEquiv.apply_symm_apply] using C.mem_centralizer_iff.mp z.property)
    ⟨⟨(e.symm (C.matrixUnit z.val), C.multiplier z.val), (hmem _ _ hz).mp
      (by rw [MulEquiv.apply_symm_apply]; exact z.val.property)⟩,
      C.mem_centralizer_iff.mpr hz⟩
  refine
    { toFun := forward
      invFun := backward
      left_inv := fun z => Subtype.ext (C.matrixUnit_injective (e.symm_apply_apply _))
      right_inv := fun z => Subtype.ext (C.matrixUnit_injective (e.apply_symm_apply _))
      map_mul' := fun a b => Subtype.ext (C.matrixUnit_injective (by
        change e (C.matrixUnit (a.val * b.val)) = e (C.matrixUnit a.val) * e (C.matrixUnit b.val)
        rw [map_mul, map_mul]))
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · apply Continuous.subtype_mk
    apply C.isClosedEmbedding_matrixUnit.isEmbedding.continuous_iff.mpr
    exact (continuous_const.mul (C.continuous_matrixUnit.comp continuous_subtype_val)).mul continuous_const
  · apply Continuous.subtype_mk
    apply C.isClosedEmbedding_matrixUnit.isEmbedding.continuous_iff.mpr
    exact (continuous_const.mul (C.continuous_matrixUnit.comp continuous_subtype_val)).mul continuous_const

@[simp] theorem centralizerConj_matrixUnit {γ x : C.G} (hγ : C.IsRegularSemisimple γ) (h : C.H)
    (hh : (MulAut.conj h) (C.matrixUnit γ) = C.matrixUnit x)
    (hν : C.multiplier γ = C.multiplier x) (z : C.centralizer γ) :
    C.matrixUnit (C.centralizerConj hγ h hh hν z).val = (MulAut.conj h) (C.matrixUnit z.val) :=
  rfl

end SimilitudeModel

namespace UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (D : UnramifiedSimilitudeDatum F n)

/-- The ordered upper norm matches the base matrix up to ambient conjugation,
with the base multiplier given by the scalar norm. -/
def IsNormOf (γ : D.base.G) (δ : D.upper.G) : Prop :=
  D.base.multiplier γ = D.scalarNorm (D.upper.multiplier δ) ∧
    ∃ h : D.upper.H, (MulAut.conj h) (D.upper.matrixUnit (D.baseChange γ)) =
      D.upper.matrixUnit (D.norm δ)

/-- Stabilizer under `x⁻¹ * δ * σ(x)` in the upper similitude group. -/
abbrev normTwistedCentralizer (δ : D.upper.G) : Subgroup D.upper.G :=
  twistedCentralizer D.action δ

omit [NeZero n] in
theorem regular_baseChange {γ : D.base.G} (hγ : D.base.IsRegularSemisimple γ) :
    D.upper.IsRegularSemisimple (D.baseChange γ) := by
  intro k
  have hmap : (D.upper.matrixUnit (D.baseChange γ)).val k =
      ((D.base.matrixUnit γ).val (D.componentSource k)).map (D.componentExtend k) := by
    ext i j
    exact D.coefficientExtend_apply _ k
  rw [hmap, Matrix.charpoly_map]
  exact (hγ (D.componentSource k)).map

private theorem mem_twisted_iff_ambient {δ x : D.upper.G} :
    x ∈ D.normTwistedCentralizer δ ↔
      D.upper.matrixUnit x ∈ twistedCentralizer D.ambientAction (D.upper.matrixUnit δ) := by
  rw [normTwistedCentralizer, mem_twistedCentralizer, mem_twistedCentralizer]
  exact D.upper.matrixUnit_injective.eq_iff.symm.trans (by simp only [map_mul, map_inv, action_matrixUnit])

omit [NeZero n] in
private theorem mem_twisted_ambient_exact {γ : D.upper.H}
    (hg : D.upper.unitary.IsRegularSemisimple γ) (hf : D.ambientAction γ = γ)
    {δ x : D.upper.H} (hn : orderedNorm D.ambientAction D.degree δ = γ) :
    x ∈ twistedCentralizer D.ambientAction δ ↔ Commute x γ ∧ D.ambientAction x = x := by
  have hd : Commute δ γ := by
    have he := apply_orderedNorm D.ambientAction D.degree δ
    rw [hn, hf, D.ambientAction_period] at he
    exact eq_inv_mul_iff_mul_eq.mp (by simpa only [mul_assoc, MulAut.one_apply] using he)
  rw [mem_twistedCentralizer]
  constructor
  · intro hx
    have he := orderedNorm_twistedConj D.ambientAction D.degree x δ
    rw [hx, hn, D.ambientAction_period] at he
    have hc : Commute x γ := eq_inv_mul_iff_mul_eq.mp (by simpa only [mul_assoc, MulAut.one_apply] using he)
    have hxd := Commute.units_of_val (D.upper.unitary.commute_of_commute_regular hg hc.units_val hd.units_val)
    refine ⟨hc, mul_left_cancel (a := δ) ?_⟩
    calc
      δ * D.ambientAction x = x * δ := by
        simpa only [mul_assoc, mul_inv_cancel_left] using congrArg (x * ·) hx
      _ = δ * x := hxd.eq
  · rintro ⟨hx, hfix⟩
    have hxd := Commute.units_of_val (D.upper.unitary.commute_of_commute_regular hg hx.units_val hd.units_val)
    rw [hfix, mul_assoc, ← hxd.eq, inv_mul_cancel_left]

private theorem mem_twisted_ambient_aligned {γ : D.base.G} {δ : D.upper.G}
    (hγ : D.base.IsRegularSemisimple γ) (h : D.upper.H)
    (hh : (MulAut.conj h) (D.upper.matrixUnit (D.baseChange γ)) = D.upper.matrixUnit (D.norm δ))
    (x : D.upper.G) :
    x ∈ D.normTwistedCentralizer δ ↔
      Commute ((MulAut.conj h).symm (D.upper.matrixUnit x)) (D.upper.matrixUnit (D.baseChange γ)) ∧
      D.ambientAction ((MulAut.conj h).symm (D.upper.matrixUnit x)) =
        (MulAut.conj h).symm (D.upper.matrixUnit x) := by
  have hn : orderedNorm D.ambientAction D.degree
      (twistedConj D.ambientAction h (D.upper.matrixUnit δ)) = D.upper.matrixUnit (D.baseChange γ) := by
    rw [twistedConj_apply, orderedNorm_twistedConj, D.ambientAction_period, MulAut.one_apply,
      ← D.norm_matrixUnit, ← hh, MulAut.conj_apply]
    group
  have hf : D.ambientAction (D.upper.matrixUnit (D.baseChange γ)) = D.upper.matrixUnit (D.baseChange γ) :=
    (D.action_matrixUnit (D.baseChange γ)).symm.trans (congrArg D.upper.matrixUnit (D.action_baseChange γ))
  rw [D.mem_twisted_iff_ambient, ← conj_mem_twistedCentralizer_iff D.ambientAction h
    (D.upper.matrixUnit δ) (D.upper.matrixUnit x), ← MulAut.conj_symm_apply]
  exact D.mem_twisted_ambient_exact (D.regular_baseChange hγ) hf hn

set_option maxHeartbeats 800000 in
/-- Extending scalars and conjugating by a norm conjugator identifies the ordinary
regular centralizer with the twisted centralizer of the upper element. -/
def twistedCentralizerConj {γ : D.base.G} {δ : D.upper.G}
    (hγ : D.base.IsRegularSemisimple γ) (h : D.upper.H)
    (hh : (MulAut.conj h) (D.upper.matrixUnit (D.baseChange γ)) = D.upper.matrixUnit (D.norm δ))
    (hν : D.base.multiplier γ = D.scalarNorm (D.upper.multiplier δ)) :
    D.base.centralizer γ ≃ₜ* D.normTwistedCentralizer δ := by
  have hν' : D.upper.multiplier (D.baseChange γ) = D.upper.multiplier (D.norm δ) := by
    rw [D.norm_multiplier]
    exact congrArg (Units.map (algebraMap F D.extension.L).toMonoidHom) hν
  let c := D.upper.centralizerConj (D.regular_baseChange hγ) h hh hν'
  let e := MulAut.conj h
  let b : D.base.centralizer γ →* D.upper.centralizer (D.baseChange γ) :=
    (D.baseChange.comp (D.base.centralizer γ).subtype).codRestrict
      (D.upper.centralizer (D.baseChange γ)) fun x => by
        have hx : x.val * γ = γ * x.val := Subgroup.mem_centralizer_singleton_iff.mp x.property
        apply Subgroup.mem_centralizer_singleton_iff.mpr
        change D.baseChange x.val * D.baseChange γ = D.baseChange γ * D.baseChange x.val
        rw [← D.baseChange.map_mul, ← D.baseChange.map_mul, hx]
  let f := (D.upper.centralizer (D.norm δ)).subtype.comp (c.toMonoidHom.comp b)
  have hf (x : D.base.centralizer γ) :
      D.upper.matrixUnit (f x) = e (D.upper.matrixUnit (D.baseChange x.val)) := rfl
  let g := f.codRestrict (D.normTwistedCentralizer δ) fun x => by
    apply (D.mem_twisted_ambient_aligned hγ h hh _).mpr
    rw [hf, MulEquiv.symm_apply_apply]
    rw [D.baseChange_matrixUnit, D.baseChange_matrixUnit]
    refine ⟨(D.base.mem_centralizer_iff.mp x.property).map D.ambientExtend, ?_⟩
    rw [← D.baseChange_matrixUnit]
    rw [← D.action_matrixUnit, D.action_baseChange]
  let i : D.base.centralizer γ → D.upper.H :=
    e ∘ D.ambientExtend ∘ D.base.matrixUnit ∘ Subtype.val
  let eh : D.upper.H ≃ₜ D.upper.H :=
    { toEquiv := e.toEquiv
      continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
      continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const }
  have hi : IsEmbedding i := eh.isEmbedding.comp
    (D.isClosedEmbedding_ambientExtend.isEmbedding.comp
      (D.base.isClosedEmbedding_matrixUnit.isEmbedding.comp IsEmbedding.subtypeVal))
  have hg : IsEmbedding g :=
    (D.upper.isClosedEmbedding_matrixUnit.isEmbedding.comp IsEmbedding.subtypeVal).of_comp_iff.mp hi
  have hsurj : Function.Surjective g := by
    intro x
    obtain ⟨hc, hfix⟩ := (D.mem_twisted_ambient_aligned hγ h hh _).mp x.property
    have hcn : Commute (D.upper.matrixUnit x.val) (D.upper.matrixUnit (D.norm δ)) := by
      rw [← hh]
      change Commute (e.symm (D.upper.matrixUnit x.val)) (D.upper.matrixUnit (D.baseChange γ)) at hc
      simpa only [MulEquiv.apply_symm_apply] using hc.map e
    let z : D.upper.centralizer (D.norm δ) := ⟨x.val, D.upper.mem_centralizer_iff.mpr hcn⟩
    let y : D.upper.centralizer (D.baseChange γ) := c.symm.toFun z
    have hy : D.upper.matrixUnit y.val = e.symm (D.upper.matrixUnit x.val) := by
      apply e.injective
      rw [MulEquiv.apply_symm_apply]
      change D.upper.matrixUnit (c.toFun (c.symm.toFun z)).val = D.upper.matrixUnit z.val
      exact congrArg (fun z : D.upper.centralizer (D.norm δ) => D.upper.matrixUnit z.val)
        (c.apply_symm_apply z)
    have hyfix : D.action y.val = y.val := D.upper.matrixUnit_injective (by
      rw [D.action_matrixUnit, hy]
      exact hfix)
    obtain ⟨a, ha⟩ := (D.action_fixed _).mp hyfix
    have hac : a ∈ D.base.centralizer γ := by
      apply Subgroup.mem_centralizer_singleton_iff.mpr
      apply D.isClosedEmbedding_baseChange.injective
      change D.baseChange (a * γ) = D.baseChange (γ * a)
      rw [D.baseChange.map_mul, D.baseChange.map_mul, ha]
      exact Subgroup.mem_centralizer_singleton_iff.mp y.property
    refine ⟨⟨a, hac⟩, Subtype.ext (D.upper.matrixUnit_injective ?_)⟩
    change D.upper.matrixUnit (f ⟨a, hac⟩) = D.upper.matrixUnit x.val
    rw [hf]
    change e (D.upper.matrixUnit (D.baseChange a)) = _
    rw [ha, hy, MulEquiv.apply_symm_apply]
  let equiv : D.base.centralizer γ ≃* D.normTwistedCentralizer δ :=
    { toEquiv := Equiv.ofBijective g.toFun ⟨hg.injective, hsurj⟩
      map_mul' := g.map_mul }
  let home := equiv.toEquiv.toHomeomorphOfIsInducing hg.isInducing
  exact ⟨equiv, home.continuous_toFun, home.continuous_invFun⟩

@[simp] theorem twistedCentralizerConj_matrixUnit {γ : D.base.G} {δ : D.upper.G}
    (hγ : D.base.IsRegularSemisimple γ) (h : D.upper.H)
    (hh : (MulAut.conj h) (D.upper.matrixUnit (D.baseChange γ)) = D.upper.matrixUnit (D.norm δ))
    (hν : D.base.multiplier γ = D.scalarNorm (D.upper.multiplier δ)) (x : D.base.centralizer γ) :
    D.upper.matrixUnit (D.twistedCentralizerConj hγ h hh hν x).val =
      (MulAut.conj h) (D.ambientExtend (D.base.matrixUnit x.val)) := rfl

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary
