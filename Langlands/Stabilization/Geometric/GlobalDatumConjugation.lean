import Langlands.Endoscopy.Data.LocalizationOut
import Mathlib.LinearAlgebra.Semisimple

/-! # Conjugation of ordinary global endoscopic data -/

noncomputable section
open scoped Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v t

namespace Langlands.Endoscopy.Data.GlobalStandardEndoscopicDatum

open Generic Parameter

variable {W : Type u} [Group W] [TopologicalSpace W] {L : MatrixLGroup W}
    {ι : Type t} {V : ι → Type v} [∀ i, Group (V i)] [∀ i, TopologicalSpace (V i)]
    {f : ∀ i, V i →ₜ* W}

private theorem component {n : ℕ} {s t : Set (ComplexGL n)} (x : ComplexGL n)
    (h : (1 : ComplexGL n) ∈ s) (hm : ∀ y ∈ s, MulAut.conj x y ∈ t)
    {y : ComplexGL n} (hy : y ∈ connectedComponentIn s 1) :
    MulAut.conj x y ∈ connectedComponentIn t 1 := by
  have hc : Continuous (MulAut.conj x) := (continuous_const.mul continuous_id).mul continuous_const
  have he := hc.continuousOn.image_connectedComponentIn_subset h ⟨y,hy,rfl⟩
  rw [map_one] at he
  exact connectedComponentIn_mono 1 (Set.image_subset_iff.mpr hm) he

omit [TopologicalSpace W] in
private theorem conj_mem (x : L.dual) {y : ComplexGL L.n} (h : y ∈ L.dual) :
    MulAut.conj x.val y ∈ L.dual :=
  L.dual.mul_mem (L.dual.mul_mem x.property h) (L.dual.inv_mem x.property)

omit [TopologicalSpace W] in
private theorem inl_conj {n : ℕ} (x y : ComplexGL n) :
    MonoidHom.inl _ W (MulAut.conj x y) = MulAut.conj (MonoidHom.inl _ W x) (MonoidHom.inl _ W y) := by
  simp only [MulAut.conj_apply,map_mul,map_inv]

omit [TopologicalSpace W] in
private theorem inl_fixed (x : L.dual) {y : ComplexGL L.n} (h : y ∈ center L) :
    MulAut.conj (MonoidHom.inl _ W x.val) (MonoidHom.inl _ W y) = MonoidHom.inl _ W y := by
  rw [← inl_conj,MulAut.conj_apply,Subgroup.mem_centralizer_iff.mp h.2 _ x.property,
    mul_inv_cancel_right]

private theorem pair_continuous {n : ℕ} (x : ComplexGL n) :
    Continuous (MulAut.conj (MonoidHom.inl _ W x)) := by
  have h : MulAut.conj (MonoidHom.inl _ W x) =
      (fun y : ComplexGL n × W => (x * y.1 * x⁻¹, y.2)) := by
    ext y <;> simp [MulAut.conj_apply]
  rw [h]
  exact ((continuous_const.mul continuous_fst).mul continuous_const).prodMk continuous_snd

omit [TopologicalSpace W] in
private theorem pair_mem (x : L.dual) {y : ComplexGL L.n × W} (h : y ∈ L.group) :
    MulAut.conj (MonoidHom.inl _ W x.val) y ∈ L.group :=
  L.group.mul_mem (L.group.mul_mem x.property h) (L.group.inv_mem x.property)

omit [TopologicalSpace W] in
private theorem centralizer (x : L.dual) (s : ComplexGL L.n) {y : ComplexGL L.n}
    (h : y ∈ connectedComponentIn {g | g ∈ L.dual ∧ s*g = g*s} 1) :
    MulAut.conj x.val y ∈ connectedComponentIn
      {g | g ∈ L.dual ∧ MulAut.conj x.val s*g = g*MulAut.conj x.val s} 1 := by
  refine component (s := {g | g ∈ L.dual ∧ s*g = g*s}) x.val ⟨L.dual.one_mem,by simp⟩ ?_ h
  rintro z ⟨hz,he⟩
  exact ⟨conj_mem x hz,by simpa only [map_mul] using congrArg (MulAut.conj x.val) he⟩

variable (D : GlobalStandardEndoscopicDatum L f) (x : L.dual)

private abbrev subgroup : Subgroup (ComplexGL L.n × W) := D.datum.group
private abbrev elt : ComplexGL L.n := D.datum.s

private theorem conjugate_dual :
    {g | MonoidHom.inl (ComplexGL L.n) W g ∈
      ConjAct.toConjAct (MonoidHom.inl _ W x.val) • subgroup D} =
    connectedComponentIn {g | g ∈ L.dual ∧
      MulAut.conj x.val (elt D) * g = g * MulAut.conj x.val (elt D)} 1 := by
  have hd : {g | MonoidHom.inl (ComplexGL L.n) W g ∈ subgroup D} =
      connectedComponentIn {g | g ∈ L.dual ∧ elt D * g = g * elt D} 1 := D.datum.dual_eq
  ext y
  constructor
  · intro h
    have hm : MonoidHom.inl _ W (MulAut.conj x.val⁻¹ y) ∈ subgroup D := by
      rw [inl_conj,map_inv]
      exact (Subgroup.mem_pointwise_smul_iff_inv_smul_mem).mp h
    change MulAut.conj x.val⁻¹ y ∈ {g | MonoidHom.inl _ W g ∈ subgroup D} at hm
    rw [hd] at hm
    have he := centralizer x (elt D) hm
    rwa [map_inv, MulAut.apply_inv_self] at he
  · intro h
    have he := centralizer (L := L) x⁻¹ (MulAut.conj x.val (elt D)) h
    rw [Subgroup.coe_inv,map_inv,MulAut.inv_apply_self,← hd] at he
    change MonoidHom.inl _ W y ∈ ConjAct.toConjAct (MonoidHom.inl _ W x.val) • subgroup D
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem,← map_inv,← map_inv]
    change MulAut.conj (MonoidHom.inl _ W x.val⁻¹) (MonoidHom.inl _ W y) ∈ subgroup D
    rw [← inl_conj,map_inv]
    exact he

/-- Transport by a dual element keeps the cocycle itself and hence all
its local coboundary witnesses. -/
def conjugate : GlobalStandardEndoscopicDatum L f where
  isCocycle := D.isCocycle
  cocycle := D.cocycle
  locallyCohomologous := D.locallyCohomologous
  datum := {
    group := ConjAct.toConjAct (MonoidHom.inl _ W x.val) • subgroup D
    le := by
      rintro _ ⟨y,hy,rfl⟩
      exact pair_mem x (D.datum.le hy)
    isClosed := by
      let c : L.group → L.group := fun y => ⟨_,pair_mem (L := L) x⁻¹ y.property⟩
      have hc : Continuous c := ((pair_continuous (W := W) x.val⁻¹).comp continuous_subtype_val).subtype_mk _
      have ht := D.datum.isClosed.preimage hc
      convert ht using 1 <;> try rfl
      ext y
      change (show ComplexGL L.n × W from y.val) ∈
        ConjAct.toConjAct (MonoidHom.inl _ W x.val) • subgroup D ↔ (c y).val ∈ subgroup D
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem,← map_inv,← map_inv]
      rfl
    s := MulAut.conj x.val D.datum.s
    s_mem := by
      have h : D.datum.s ∈ L.dual := by simpa [MatrixLGroup.untwisted] using D.datum.s_mem
      simpa [MatrixLGroup.untwisted] using conj_mem x h
    semisimple := by
      let e := Matrix.toLin'OfInv x.val.inv_val x.val.val_inv
      apply (LinearEquiv.isSemisimple_iff _ _ e ?_).mp D.datum.semisimple
      change x.val.val.toLin' ∘ₗ (elt D).val.toLin' =
        (x.val.val * (elt D).val * (x.val⁻¹).val).toLin' ∘ₗ x.val.val.toLin'
      rw [← Matrix.toLin'_mul,← Matrix.toLin'_mul,mul_assoc (x.val.val * _),Units.inv_mul,mul_one]
    dual_eq := conjugate_dual D x
    split := by
      obtain ⟨s,hs,hm⟩ := D.datum.split
      refine ⟨(MulAut.conj (MonoidHom.inl _ W x.val)).toMonoidHom.comp s,
        (pair_continuous _).comp hs,fun w => ⟨⟨_,(hm w).1,rfl⟩,?_⟩⟩
      change (MulAut.conj (MonoidHom.inl _ W x.val) (s w)).2 = w
      simp [MulAut.conj_apply,(hm w).2]
    cocycle := D.datum.cocycle
    isCocycle := D.datum.isCocycle
    cohomologous := D.datum.cohomologous
    conj := by
      rintro _ ⟨y,hy,rfl⟩
      let a := MulAut.conj (MonoidHom.inl _ W x.val)
      have he := congrArg a (D.datum.conj y hy)
      have ha : (a y).2 = y.2 := by simp [a,MulAut.conj_apply]
      change MonoidHom.inl _ W (MulAut.conj x.val (elt D)) * a y *
        (MonoidHom.inl _ W (MulAut.conj x.val (elt D)))⁻¹ =
        MonoidHom.inl (ComplexGL L.n) W (D.datum.cocycle (a y).2) * a y
      rw [ha,inl_conj,← inl_fixed (W := W) x (D.datum.isCocycle.2.1 y.2)]
      rw [map_mul,map_mul,map_inv,map_mul] at he
      exact he }
  cocycle_eq := D.cocycle_eq

theorem equivalent_conjugate : D.IsEquivalence (conjugate D x) x.val :=
  ⟨x.property,rfl,1,(center L).one_mem,(one_mul _).symm⟩

private def fixed (H : Subgroup (ComplexGL L.n × W)) : Set (ComplexGL L.n) :=
  {y | MonoidHom.inl _ W y ∈ H ∧ ∀ z ∈ H, MonoidHom.inl _ W y * z = z * MonoidHom.inl _ W y}

omit [TopologicalSpace W] in
private theorem fixed_map {H K : Subgroup (ComplexGL L.n × W)}
    (h : ConjAct.toConjAct (MonoidHom.inl _ W x.val) • H = K)
    (y : ComplexGL L.n) (hy : y ∈ fixed (L := L) H) :
    MulAut.conj x.val y ∈ fixed (L := L) K := by
  subst K
  unfold fixed
  simp only [Set.mem_ofPred_eq,inl_conj]
  refine ⟨⟨_,hy.1,rfl⟩,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  have he := congrArg (MulAut.conj (MonoidHom.inl _ W x.val)) (hy.2 z hz)
  rw [map_mul,map_mul] at he
  exact he

theorem elliptic_conjugate (hd : D.datum.IsElliptic) : (conjugate D x).datum.IsElliptic := by
  intro y hy
  have h : ConjAct.toConjAct (MonoidHom.inl _ W (x⁻¹).val) • subgroup (conjugate D x) =
      subgroup D := (equivalent_conjugate D x).symm.2.1
  have he := component (s := fixed (L := L) (subgroup (conjugate D x))) x.val⁻¹
    ⟨by rw [map_one]; exact Subgroup.one_mem _,fun z _ => by rw [map_one,one_mul,mul_one]⟩
    (fixed_map (L := L) x⁻¹ h) hy
  have hz : MulAut.conj x.val⁻¹ y ∈ center L := hd he
  have hx := Subgroup.mem_centralizer_iff.mp hz.2 x.val x.property
  have hfix : MulAut.conj x.val (MulAut.conj x.val⁻¹ y) = MulAut.conj x.val⁻¹ y := by
    rw [MulAut.conj_apply,hx,mul_inv_cancel_right]
  rw [map_inv,MulAut.apply_inv_self] at hfix
  rw [map_inv] at hz
  exact hfix.symm ▸ hz

end Langlands.Endoscopy.Data.GlobalStandardEndoscopicDatum
