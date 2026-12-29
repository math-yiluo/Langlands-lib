import Langlands.Endoscopy.MW.ProductLevi
import Langlands.Endoscopy.MW.DualTorusCentralizerProof

/-! # The product datum contains the original Levi and detects its ellipticity -/

noncomputable section
namespace Langlands.Endoscopy.MW
open Parameter Generic Data

universe u
variable {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {a : W → ComplexGL L.n} {M : DualSubgroup L} {D : EndoscopicDatum M.model a}
  {E : EndoscopicDatum L a}

namespace ProductLevi

private theorem lift {S : Subgroup (ComplexGL L.n × W)} (D : EndoscopicDatum M.model a)
    (hle : D.group ≤ S) {x : ComplexGL L.n × W} (hx : x ∈ S) :
    ∃ g : ComplexGL L.n, (g, (1 : W)) ∈ S ∧ ∃ d ∈ D.group, x = (g, (1 : W)) * d := by
  obtain ⟨c, _, h⟩ := D.split
  obtain ⟨hd, hw⟩ := h x.2
  have e : ((x * (c x.2)⁻¹).1, (1 : W)) = x * (c x.2)⁻¹ := by
    apply Prod.ext
    · rfl
    · simp [hw]
  exact ⟨_, e.symm ▸ S.mul_mem hx (S.inv_mem (hle hd)), _, hd, by rw [e, inv_mul_cancel_right]⟩

private theorem product_le (he : (E.group : Set _) = dualProduct L E.s D.group) :
    D.group ≤ E.group := by
  intro d hd
  change d ∈ (E.group : Set (ComplexGL L.n × W))
  rw [he]
  refine ⟨1, mem_connectedComponentIn ⟨L.dual.one_mem, by simp⟩, d, hd, ?_⟩
  exact (one_mul d).symm

private theorem commute {x : ComplexGL L.n} (hx : x ∈ M.model.dual)
    (hs : E.s * D.s⁻¹ ∈ center M.model.toMatrixLGroup) (he : E.s * x = x * E.s) :
    D.s * x = x * D.s := by
  have e := Subgroup.mem_centralizer_iff.mp hs.2 x hx
  rw [← mul_assoc, ← he, mul_assoc, mul_assoc] at e
  have h : Commute D.s⁻¹ x := mul_left_cancel e.symm
  exact (inv_inv D.s) ▸ h.inv_left.eq

private theorem dual_intersection (hle : D.group ≤ E.group)
    (hs : E.s * D.s⁻¹ ∈ center M.model.toMatrixLGroup)
    (hc : IsConnected ((E.dual ⊓ M.model.dual : Subgroup (ComplexGL L.n)) : Set (ComplexGL L.n))) :
    D.dual = E.dual ⊓ M.model.dual := by
  apply le_antisymm
  · exact fun _ h => ⟨hle h, D.le h⟩
  · change _ ⊆ {g | MonoidHom.inl (ComplexGL L.n) W g ∈ D.group}
    rw [D.dual_eq]
    exact hc.isPreconnected.subset_connectedComponentIn ⟨E.dual.one_mem, M.model.dual.one_mem⟩
      (fun _ h => ⟨h.2, commute h.2 hs (E.commute_s_of_mem_dual h.1)⟩)

private theorem group_intersection (hle : D.group ≤ E.group)
    (h : D.dual = E.dual ⊓ M.model.dual) : D.group = E.group ⊓ M.group := by
  have hsub := le_inf hle D.le
  refine le_antisymm hsub ?_
  intro x hx
  obtain ⟨g, hg, d, hd, rfl⟩ := lift D hsub hx
  have hm : g ∈ D.dual := by rw [h]; exact hg
  exact D.group.mul_mem hm hd

private theorem mem_fixed {x : ComplexGL L.n} (hx : x ∈ fixedCenterComponent D.group) :
    x ∈ D.dual ∧ ∀ y ∈ D.group, y.1 * x = x * y.1 :=
  connectedComponentIn_subset
    {g | (g, (1 : W)) ∈ D.group ∧ ∀ y ∈ D.group, y.1 * g = g * y.1} 1 hx

private theorem joint_subset (D : EndoscopicDatum M.model a) :
    connectedComponentIn (M.jointCenter : Set (ComplexGL L.n)) 1 ⊆ fixedCenterComponent D.group := by
  have h : connectedComponentIn (M.jointCenter : Set (ComplexGL L.n)) 1 ⊆
      (D.dual : Set (ComplexGL L.n)) := by
    change _ ⊆ {g | MonoidHom.inl (ComplexGL L.n) W g ∈ D.group}
    rw [D.dual_eq]
    refine connectedComponentIn_mono 1 fun g hg => ⟨hg.1.1.1, ?_⟩
    have he := Subgroup.mem_centralizer_iff.mp hg.1.1.2 _ D.s_mem
    have ht : Commute g M.model.twist := Subgroup.mem_centralizer_singleton_iff.mp hg.2
    rw [mul_assoc, ← ht.inv_right.eq, ← mul_assoc, ← mul_assoc] at he
    exact mul_right_cancel he
  have ho : (1 : ComplexGL L.n) ∈ M.jointCenter := M.jointCenter.one_mem
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn ho) ?_
  intro g hg
  have hm : g ∈ M.jointCenter := connectedComponentIn_subset _ 1 hg
  exact ⟨h hg, fun y hy => Subgroup.mem_centralizer_iff.mp hm.1.2 _ ⟨y, D.le hy, rfl⟩⟩

private theorem elliptic_iff_center (D : EndoscopicDatum M.model a) :
    D.IsElliptic ↔ fixedCenterComponent D.group ⊆ center M.model.toMatrixLGroup := by
  have he : {g | g ∈ D.dual ∧ ∀ y ∈ D.group,
      MonoidHom.inl (ComplexGL L.n) W g * y = y * MonoidHom.inl (ComplexGL L.n) W g} =
      {g | (g, (1 : W)) ∈ D.group ∧ ∀ y ∈ D.group, y.1 * g = g * y.1} := by
    ext g
    constructor
    · rintro ⟨hg, h⟩
      exact ⟨hg, fun y hy => congrArg Prod.fst (h y hy).symm⟩
    · rintro ⟨hg, h⟩
      refine ⟨hg, fun y hy => Prod.ext (h y hy).symm ?_⟩
      simp
  unfold EndoscopicDatum.IsElliptic
  rw [he]
  rfl

private theorem elliptic_iff_joint (D : EndoscopicDatum M.model a) :
    D.IsElliptic ↔ fixedCenterComponent D.group =
      connectedComponentIn (M.jointCenter : Set (ComplexGL L.n)) 1 := by
  rw [elliptic_iff_center]
  constructor
  · intro h
    refine Set.Subset.antisymm ?_ (joint_subset D)
    have ho : (1 : ComplexGL L.n) ∈ fixedCenterComponent D.group :=
      mem_connectedComponentIn ⟨D.group.one_mem, fun y _ => by simp⟩
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn ho ?_
    intro g hg
    have hm := mem_fixed (D := D) hg
    have hz := h hg
    refine ⟨⟨hz, Subgroup.mem_centralizer_iff.mpr ?_⟩, Subgroup.mem_centralizer_singleton_iff.mpr ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨v, hv, d, hd, rfl⟩ := lift D D.le hx
      change v * d.1 * g = g * (v * d.1)
      rw [mul_assoc, hm.2 _ hd, ← mul_assoc, Subgroup.mem_centralizer_iff.mp hz.2 v hv, mul_assoc]
    · have he := Subgroup.mem_centralizer_iff.mp hz.2 _ D.s_mem
      rw [mul_assoc, ← mul_assoc g, ← D.commute_s_of_mem_dual hm.1, mul_assoc] at he
      have ht : Commute M.model.twist⁻¹ g := mul_left_cancel he
      exact (show Commute g M.model.twist by simpa using ht.symm.inv_right).eq
  · intro h g hg
    rw [h] at hg
    have hm : g ∈ M.jointCenter := connectedComponentIn_subset _ 1 hg
    exact hm.1.1

private theorem levi (hle : D.group ≤ E.group) {A : Set (ComplexGL L.n)}
    (hdual : D.dual = E.dual ⊓ Subgroup.centralizer A)
    (hA : A ⊆ fixedCenterComponent D.group) : ∃ C : DatumLevi E, C.group = D.group := by
  have hc : IsConnected {g | (g, (1 : W)) ∈ D.group} := by
    change IsConnected {g | MonoidHom.inl (ComplexGL L.n) W g ∈ D.group}
    rw [D.dual_eq]
    exact ⟨⟨1, mem_connectedComponentIn ⟨M.model.dual.one_mem, by simp⟩⟩,
      isPreconnected_connectedComponentIn⟩
  refine ⟨⟨D.group, hle, D.split, hc, ?_⟩, rfl⟩
  intro g
  constructor
  · intro hg
    refine ⟨hle hg, Subgroup.mem_centralizer_iff.mpr ?_⟩
    intro y hy
    exact ((mem_fixed (D := D) hy).2 _ hg).symm
  · rintro ⟨hg, hz⟩
    change g ∈ D.dual
    rw [hdual]
    exact ⟨hg, Subgroup.centralizer_le hA hz⟩

private theorem reverse (hM : M.IsJointLevi) (C : DatumLevi E) (he : C.group = D.group) :
    C.reverseGroup ≤ M.group ∧ (D.IsElliptic ↔ C.reverseGroup = M.group) := by
  have hle : D.group ≤ C.reverseGroup := by
    intro x hx
    rw [← he] at hx
    exact ⟨E.le (C.le hx), Subgroup.mem_centralizer_iff.mpr fun g hg => by
      rw [he] at hx hg
      exact ((mem_fixed (D := D) hg).2 x hx).symm⟩
  have hsub : C.reverseGroup ≤ M.group := by
    intro x hx
    obtain ⟨g, hg, d, hd, rfl⟩ := lift D hle hx
    have hgd : g ∈ M.model.dual := by
      rw [show M.model.dual = _ from hM]
      have hc : g ∈ Subgroup.centralizer (fixedCenterComponent C.group) := hg.2
      rw [he] at hc
      exact ⟨hg.1, Subgroup.centralizer_le (joint_subset D) hc⟩
    exact M.group.mul_mem hgd (D.le hd)
  refine ⟨hsub, ?_, ?_⟩
  · intro h
    refine le_antisymm hsub fun x hx => ⟨M.le hx, ?_⟩
    change x.1 ∈ Subgroup.centralizer (fixedCenterComponent C.group)
    rw [he, (elliptic_iff_joint D).mp h]
    apply Subgroup.mem_centralizer_iff.mpr
    intro g hg
    have hm : g ∈ M.jointCenter := connectedComponentIn_subset _ 1 hg
    exact (Subgroup.mem_centralizer_iff.mp hm.1.2 _ ⟨x, hx, rfl⟩).symm
  · intro h
    refine (elliptic_iff_center D).mpr fun g hg =>
      ⟨D.le (mem_fixed (D := D) hg).1, Subgroup.mem_centralizer_iff.mpr ?_⟩
    intro x hx
    have hm : (x, (1 : W)) ∈ C.reverseGroup := by rw [h]; exact hx
    rw [← he] at hg
    exact (Subgroup.mem_centralizer_iff.mp hm.2 _ hg).symm

end ProductLevi

open ProductLevi DualTorusCentralizer
open scoped CategoryTheory.MonObj

theorem productLevi : ProductLeviStatement.{u} := by
  intro W _ _ L a M D E hs he H _ _ _ ρ _ hρ T i hi A hA hM
  have : AlgebraicGeometry.IsAffineHom T.X.hom := hi.1.isAffineHom
  have : AlgebraicGeometry.IsAffine T.X.left := AlgebraicGeometry.isAffine_of_isAffineHom T.X.hom
  have : AlgebraicGeometry.Smooth T.X.hom := hi.1.smooth
  have : ConnectedSpace T.X.left := hi.1.connectedSpace
  have hcon : IsConnected A :=
    Langlands.Stabilization.Elliptic.DualModelConstruction.isConnected_range_rationalMatrix
      (ρ.restrict i)
  have ho : 1 ∈ A := ⟨1, map_one _⟩
  have hj : M.IsJointLevi := by
    refine joint_of_connected M hcon ho (fun _ hg => (hA hg).1.1.1) hM ?_ ?_
    · intro x hx
      exact Subgroup.mem_centralizer_iff.mpr fun g hg =>
        (Subgroup.mem_centralizer_iff.mp (hA hg).1.2 _ ⟨x, hx, rfl⟩).symm
    · exact Subgroup.mem_centralizer_iff.mpr fun _ hg =>
        Subgroup.mem_centralizer_singleton_iff.mp (hA hg).2
  have hi' : E.dual ⊓ M.model.dual = E.dual ⊓ Subgroup.centralizer A := by
    rw [hM, ← inf_assoc, inf_eq_left.mpr E.dual_le]
  have hc : IsConnected ((E.dual ⊓ M.model.dual : Subgroup (ComplexGL L.n)) : Set (ComplexGL L.n)) := by
    rw [hi', ← hρ]
    exact connected ρ hi
  have hle := product_le he
  have hd := dual_intersection hle hs hc
  have hda := hd.trans hi'
  refine ⟨hj, hda, hd, group_intersection hle hd, elliptic_iff_joint D, ?_⟩
  obtain ⟨C, hC⟩ := levi hle hda ((hcon.isPreconnected.subset_connectedComponentIn ho hA).trans
    (joint_subset D))
  exact ⟨C, hC, ProductLevi.reverse hj C hC⟩

end Langlands.Endoscopy.MW
