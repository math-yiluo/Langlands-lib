import Langlands.Stabilization.Local.Weighted.EndoscopicConjugacyStatement

/-! # The change of endoscopic parameter under conjugation -/

open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter Langlands.Stabilization.Coefficient
open scoped Pointwise

namespace Langlands.Stabilization.Local.Weighted

universe u

variable {W : Type*} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {a : W → ComplexGL L.n} {D D' : EndoscopicDatum L a} {x z : ComplexGL L.n}

private theorem inverse_transport
    (hx : ConjAct.toConjAct (MonoidHom.inl (ComplexGL L.n) W x) • D.group = D'.group) :
    ConjAct.toConjAct (MonoidHom.inl (ComplexGL L.n) W x⁻¹) • D'.group = D.group := by
  rw [map_inv, map_inv, inv_smul_eq_iff, hx]

private theorem inverse_conj_mem
    (hx : ConjAct.toConjAct (MonoidHom.inl (ComplexGL L.n) W x) • D.group = D'.group)
    {y : ComplexGL L.n × W} (hy : y ∈ D'.group) :
    MonoidHom.inl (ComplexGL L.n) W x⁻¹ * y * MonoidHom.inl (ComplexGL L.n) W x ∈ D.group := by
  have h := Subgroup.smul_mem_pointwise_smul y
    (ConjAct.toConjAct (MonoidHom.inl (ComplexGL L.n) W x⁻¹)) D'.group hy
  rw [inverse_transport hx, ConjAct.toConjAct_smul, ← map_inv, inv_inv] at h
  exact h

private theorem shift_commutes {G : Type*} [Group G] (s c y x z : G)
    (h : s * y * s⁻¹ = c * y) (h' : s * (x⁻¹ * y * x) * s⁻¹ = c * (x⁻¹ * y * x))
    (hx : x * c = c * x) (hz : z * c = c * z) (hs : x * s * x⁻¹ = z * s) :
    y * z = z * y := by
  apply mul_left_cancel (a := c)
  calc
    c * (y * z) = x * (c * (x⁻¹ * y * x)) * x⁻¹ * z := by rw [← mul_assoc x c, hx]; group
    _ = (x * s * x⁻¹) * y * (x * s * x⁻¹)⁻¹ * z := by rw [← h']; group
    _ = z * (s * y * s⁻¹) := by rw [hs]; group
    _ = c * (z * y) := by rw [h, ← mul_assoc, hz, mul_assoc]

/-- MW II.1.13(1): if `x` normalizes the extension group, commutes with the cocycle values and
shifts `D.s` by a central `z`, then `z` lies in the Galois-fixed dual center. -/
theorem fixed_shift_of_normalizer
    (hn : ConjAct.toConjAct (MonoidHom.inl (ComplexGL L.n) W x) • D.group = D.group)
    (hc : ∀ w, x * D.cocycle w = D.cocycle w * x)
    (hz : z ∈ center L.toMatrixLGroup) (hs : x * D.s * x⁻¹ = z * D.s) : z ∈ fixedG L := by
  have hcomm (y : ComplexGL L.n × W) (hy : y ∈ D.group) :
      Commute y (MonoidHom.inl (ComplexGL L.n) W z) := by
    have hy' := inverse_conj_mem hn hy
    have h := congrArg Prod.fst (D.conj y hy)
    have h' := congrArg Prod.fst (D.conj _ hy')
    change D.s * (x⁻¹ * y.1 * x) * D.s⁻¹ = D.cocycle (1 * y.2 * 1) * (x⁻¹ * y.1 * x) at h'
    rw [one_mul, mul_one] at h'
    apply Prod.ext
    · exact shift_commutes D.s (D.cocycle y.2) y.1 x z h h' (hc _)
        (Subgroup.mem_centralizer_iff.mp (D.isCocycle.2.1 y.2).2 z hz.1) hs
    · exact mul_one _ |>.trans (one_mul _).symm
  refine ⟨hz.1, Subgroup.mem_centralizer_iff.mpr fun y hy => ?_⟩
  obtain ⟨c, -, sec⟩ := D.split
  obtain ⟨ht, hw⟩ := sec y.2
  let g := y.1 * (c y.2).1⁻¹
  have hg : MonoidHom.inl (ComplexGL L.n) W g = y * (c y.2)⁻¹ := by
    apply Prod.ext
    · rfl
    · simp [hw]
  have hd : g ∈ L.dual := by
    change MonoidHom.inl (ComplexGL L.n) W g ∈ L.group
    rw [hg]
    exact L.group.mul_mem hy (L.group.inv_mem (D.le ht))
  have hgz := congrArg (MonoidHom.inl (ComplexGL L.n) W)
    (Subgroup.mem_centralizer_iff.mp hz.2 g hd)
  rw [map_mul _ g z, map_mul _ z g] at hgz
  have hp := Commute.mul_left hgz (hcomm _ ht)
  rw [hg, inv_mul_cancel_right] at hp
  exact hp

private theorem conjugate_fixed_mem
    (hx : ConjAct.toConjAct (MonoidHom.inl (ComplexGL L.n) W x) • D.group = D'.group)
    {z : ComplexGL L.n} (hz : z ∈ fixedH D) : x * z * x⁻¹ ∈ fixedH D' := by
  constructor
  · have h := Subgroup.smul_mem_pointwise_smul (MonoidHom.inl (ComplexGL L.n) W z)
      (ConjAct.toConjAct (MonoidHom.inl (ComplexGL L.n) W x)) D.group hz.1
    rw [hx, ConjAct.toConjAct_smul, ← map_inv, ← map_mul, ← map_mul] at h
    exact h
  refine Subgroup.mem_centralizer_iff.mpr fun y hy => ?_
  have h := Subgroup.mem_centralizer_iff.mp hz.2 _ (inverse_conj_mem hx hy)
  rw [map_inv] at h
  let X := MonoidHom.inl (ComplexGL L.n) W x
  let Z := MonoidHom.inl (ComplexGL L.n) W z
  change X⁻¹ * y * X * Z = Z * (X⁻¹ * y * X) at h
  rw [map_mul, map_mul, map_inv]
  change y * (X * Z * X⁻¹) = X * Z * X⁻¹ * y
  calc
    _ = X * (X⁻¹ * y * X * Z) * X⁻¹ := by group
    _ = _ := by rw [h]; group

private theorem fixed_image
    (hx : ConjAct.toConjAct (MonoidHom.inl (ComplexGL L.n) W x) • D.group = D'.group) :
    ConjAct.toConjAct x • fixedH D = fixedH D' := by
  ext z
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, ConjAct.toConjAct_smul, inv_inv]
  refine ⟨fun hz => ?_, fun hz => conjugate_fixed_mem (inverse_transport hx) hz⟩
  simpa [mul_assoc] using conjugate_fixed_mem hx hz

omit [TopologicalSpace W] in
private theorem center_image (hx : x ∈ L.dual) :
    ConjAct.toConjAct x • center L.toMatrixLGroup = center L.toMatrixLGroup := by
  ext z
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, ConjAct.toConjAct_smul, inv_inv]
  constructor
  · intro hz
    have h := Subgroup.mem_centralizer_iff.mp hz.2 x hx
    have he : z = x⁻¹ * z * x := by
      calc
        _ = x * (x⁻¹ * z * x) * x⁻¹ := by group
        _ = _ := by rw [h]; group
    exact he.symm ▸ hz
  · intro hz
    rw [Subgroup.mem_centralizer_iff.mp hz.2 _ (L.dual.inv_mem hx), inv_mul_cancel_right]
    exact hz

private theorem elliptic_iff_component :
    D.IsElliptic ↔ connectedComponentIn (fixedH D : Set (ComplexGL L.n)) 1 ⊆
      (center L.toMatrixLGroup : Set (ComplexGL L.n)) := by
  have h : (fixedH D : Set (ComplexGL L.n)) = {z | z ∈ D.dual ∧ ∀ y ∈ D.group,
      MonoidHom.inl (ComplexGL L.n) W z * y = y * MonoidHom.inl (ComplexGL L.n) W z} := by
    ext z
    exact and_congr_right fun _ => Subgroup.mem_centralizer_iff.trans
      (forall_congr' fun _ => forall_congr' fun _ => eq_comm)
  rw [h]
  rfl

private theorem elliptic_of_conjugate (hd : x ∈ L.dual)
    (hx : ConjAct.toConjAct (MonoidHom.inl (ComplexGL L.n) W x) • D.group = D'.group)
    (he : D'.IsElliptic) : D.IsElliptic := by
  rw [elliptic_iff_component] at he ⊢
  intro z hz
  let f := fun y : ComplexGL L.n => x * y * x⁻¹
  have hc : Continuous f := (continuous_const.mul continuous_id).mul continuous_const
  have hf : f '' (fixedH D : Set (ComplexGL L.n)) ⊆ (fixedH D' : Set (ComplexGL L.n)) := by
    rintro _ ⟨y, hy, rfl⟩
    exact conjugate_fixed_mem hx hy
  have h := hc.continuousOn.image_connectedComponentIn_subset (fixedH D).one_mem
    (Set.mem_image_of_mem f hz)
  rw [show f 1 = 1 by simp [f]] at h
  have hm := he (connectedComponentIn_mono 1 hf h)
  have h' := Subgroup.smul_mem_pointwise_smul (f z) (ConjAct.toConjAct x⁻¹)
    (center L.toMatrixLGroup) hm
  rw [center_image (L.dual.inv_mem hd), ConjAct.toConjAct_smul, inv_inv] at h'
  simpa [f, mul_assoc] using h'

/-- The dual-group calculations of MW II.1.13. -/
theorem endoscopicConjugacyLaws : EndoscopicConjugacyLaws.{u} := by
  intro W _ _ L a D x
  constructor
  · intro hn hc z hz hs
    have hfix := fixed_shift_of_normalizer hn hc hz hs
    refine ⟨hfix, ?_⟩
    intro α hα N _ hN
    let b : fixedG L := ⟨z, hfix⟩
    refine ⟨(QuotientGroup.congr N N α hN).toEquiv.trans
      (Equiv.mulRight (QuotientGroup.mk b)), fun t => ⟨α t * b, ?_, ?_⟩⟩
    · rfl
    · change x * (t.val * D.s) * x⁻¹ = ((α t).val * z) * D.s
      rw [hα, mul_assoc _ z D.s, ← hs]
      group
  · intro D' hx
    have he : D.IsElliptic ↔ D'.IsElliptic :=
      ⟨elliptic_of_conjugate (L.dual.inv_mem hx.1) (inverse_transport hx.2.1),
        elliptic_of_conjugate hx.1 hx.2.1⟩
    have hi := Subgroup.relIndex_pointwise_smul (ConjAct.toConjAct x)
      (center L.toMatrixLGroup) (fixedH D)
    rw [center_image hx.1, fixed_image hx.2.1] at hi
    have hm : matrixCenterIndex D = matrixCenterIndex D' := hi.symm
    exact ⟨he, hm, fun m => by rw [hm, he]⟩

end Langlands.Stabilization.Local.Weighted
