import Langlands.Endoscopy.Global.AuxiliaryDualBranch

/-! # Combining the two maps in a single model -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Multiplicative Topology
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open Langlands.Stabilization.Elliptic Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.Data Langlands.Endoscopy.TwistedTransferFactor

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace Langlands.Endoscopy.Global.AuxiliaryDualFibre

open ZDual AuxiliaryFibreProduct

variable {F : Type} [Field F] [NumberField F] {S : Setting F} {D : S.Datum}
    {R : Realization D} {z z' u : ZExtension R.group.G}
    {L : MatrixLGroup (Field.absoluteGaloisGroup F)} {M : DualModel F u.H L}
    {A : Lift R z} {I : MatrixInclusion R u M}
    {P : CentralDualProjection S.projection.toMonoidHom M u.i}
    {t : Field.absoluteGaloisGroup F →* ComplexGL L.n} {q : u.H ⟶ z.H}

private theorem Branch.composite (l : Branch A I P t q)
    (N : DualModel F u.H L) (h : Displays M N (reference R u) 1) :
    OnTori u.p N R.dualModel (l.j.comp A.embedding) := by
  obtain ⟨E, f, hf⟩ := h
  refine ⟨withCover (reference R u) f, I.torus, I.r, I.square, fun x hx => ?_⟩
  let y := torusPoint R.dualModel I.torus x
  let w := dualPullback (reference R u) I.torus
    ((CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map I.r) x
  change (l.j (A.embedding (original R y))).val.1 = N.embed (withCover (reference R u) f) w
  rw [l.aligned, hf, Subgroup.coe_one, one_mul, inv_one, mul_one]
  exact I.on_torus x y.property

private theorem Branch.generate (l : Branch A I P t q) :
    ∀ x ∈ (L.weilPullback S.projection.toMonoidHom).dual,
      ∃ c ∈ center (L.weilPullback S.projection.toMonoidHom), ∃ h : D.datum.group,
        h.val.2 = 1 ∧ x = c * (l.j (A.embedding h)).val.1 := by
  rw [dual_weilPullback, center_weilPullback]
  intro x hx
  obtain ⟨c, y, he⟩ := I.generate x hx
  refine ⟨c.val, c.property, original R y, ?_, ?_⟩
  · exact ((sourceEquiv R).symm y).property
  · rw [l.aligned]
    exact he

set_option maxHeartbeats 3000000 in
private theorem combine {B : Lift R z'} {N : DualModel F (fibre z z').H L}
    {J : MatrixInclusion R (fibre z z') N}
    {Q : CentralDualProjection S.projection.toMonoidHom N (fibre z z').i}
    (ht : IsSplittingSection N t) (l : Branch A J Q t (left z z'))
    (r : Branch B J Q t (right z z')) : Nonempty (Common A B) := by
  obtain ⟨a, ha⟩ := splitting_coordinate N t ht
  let a₀ := reference R (fibre z z')
  obtain ⟨c, hc⟩ := realize_list N [(a₀, 1), (l.a, l.v), (r.a, r.v), (a, l.d), (a, r.d)]
  let N' := rechart N c
  have hl := ha N' l.d (hc _ _ (by simp))
  have hr := ha N' r.d (hc _ _ (by simp))
  let Q' := rechartProjection Q c (turn t l.d) hl l.normalized
  refine ⟨commonOfOnTori A B N' Q' l.j r.j (l.on_tori N' (hc _ _ (by simp)))
    (r.on_tori N' (hc _ _ (by simp))) (l.composite N' (hc a₀ 1 (by simp)))
    l.continuous r.continuous l.lies_over r.lies_over l.injective r.injective
    (l.split N' Q' rfl hl) (r.split N' Q' rfl hr) ?_ l.generate⟩
  intro x hx
  obtain ⟨y, rfl⟩ := original_surj (R := R) x hx
  exact (l.aligned y).trans (r.aligned y).symm

/-- Reduction of the common realization to uniqueness and pinning for matrix inclusions. -/
theorem of_matrix (rigid : Rigidity) (pinned : PinnedExtension) : AuxiliaryDualFibreStatement := by
  intro F _ _ S D R z z' _ _ A B
  let u := fibre z z'
  obtain ⟨L, M, I, P, hP⟩ := projection R u (zExtensionQuasiSplit F _ u R.quasiSplit)
  obtain ⟨t, ht, hn⟩ := P.natural
  have sq := AuxiliaryFibreProduct.isPullback z z'
  obtain ⟨l⟩ := branch rigid pinned A I P hP t ht hn (left z z') (right z z') sq (left_comp z z')
  obtain ⟨r⟩ := branch rigid pinned B I P hP t ht hn (right z z') (left z z') sq.flip (right_comp z z')
  exact combine ht l r

end Langlands.Endoscopy.Global.AuxiliaryDualFibre
