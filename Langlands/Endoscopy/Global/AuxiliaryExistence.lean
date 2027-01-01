import Langlands.Endoscopy.Global.AuxiliaryFamily
import Langlands.Endoscopy.Global.AuxiliaryCharacter
import Langlands.Endoscopy.Global.AuxiliaryDualModelsProof
import Langlands.Endoscopy.TwistedTransferFactor.ZPairMatrixProof
import Langlands.Endoscopy.TwistedTransferFactor.ZParameterProof

/-! # Realizing auxiliary data and attaching the character of the kernel -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open Langlands.Stabilization.Geometric Langlands.Stabilization.Elliptic
open Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data
open Langlands.Endoscopy.TwistedTransferFactor
open Langlands.Endoscopy.TwistedTransferFactor.CentreLattice
open Langlands.Endoscopy.TransferFactor (dualAct)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Global.Realization

variable {F : Type} [Field F] [NumberField F]
  {S : Setting F} {D : S.Datum} {R : Realization D}

namespace AuxiliaryFamily

section Splitting

attribute [local instance] pointsTopology

/-- Apply the matrix z-pair lemma. The character module of the new centre is
finite free since the source of the z-extension has simply connected derived group. -/
theorem hom_of_splitting {z : ZExtension R.group.G} {J : MatrixLGroup S.W}
    (d : ZPair.DualRealization D.datum (AlgebraicClosure F) z J)
    (P : Subgroup D.datum.group) (hq : IsQuotientMap (fun x : P => ZPair.source D.datum x))
    (hp : ZPair.PreservesPinning d P)
    {Γ : Type} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ] [Finite Γ]
    (σ : S.W →* Γ) (hc : Continuous σ) (ho : Function.Surjective σ)
    [MulDistribMulAction Γ (Points (ZPair.New (AlgebraicClosure F) z))]
    [ContinuousSMul Γ (Points (ZPair.New (AlgebraicClosure F) z))]
    (ha : ∀ w x, d.s w * d.new x = d.new (σ w • x) * d.s w)
    (N : Type) [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    (T : ZPair.SplittingTorus d P σ N)
    (lift : ∀ [Module.Free ℤ (ZPair.New (AlgebraicClosure F) z)]
      [Module.Finite ℤ (ZPair.New (AlgebraicClosure F) z)],
      InducedCentre.HasLift σ (Points (ZPair.New (AlgebraicClosure F) z))) :
    Nonempty (ZPair.Hom d) := by
  have h := zCentreLattice.{0,0} F (AlgebraicClosure F) R.group.G z
  let : Module.Free ℤ (ZPair.New (AlgebraicClosure F) z) := h.2.1
  let : Module.Finite ℤ (ZPair.New (AlgebraicClosure F) z) := h.1
  exact (zPairMatrix.{0,0,0,0} D.datum F (AlgebraicClosure F) R.group.G z J d).2
    P hq hp σ hc ho ha N T lift

end Splitting

section Inertia

variable {z : ZExtension R.group.G} {J : MatrixLGroup S.W}
  {d : ZPair.DualRealization D.datum (AlgebraicClosure F) z J}

/-- A lift centralizing the old dual group centralizes its image in the new one. -/
private theorem commute_image (f : ZPair.Hom d) (x : D.datum.group)
    (hx : ∀ y ∈ D.datum.dual, x.val.1 * y * x.val.1⁻¹ = y)
    (h : (ZPair.source D.datum).ker) : Commute (f.ξ x) (d.i h) := by
  have hh : h.val.val.2 = 1 := h.property
  have hy : h.val.val.1 ∈ D.datum.dual := by
    change (h.val.val.1, (1 : S.W)) ∈ D.datum.group
    rw [← hh]
    exact h.val.property
  have he : x * h.val = h.val * x := by
    apply Subtype.ext
    apply Prod.ext
    · exact mul_inv_eq_iff_eq_mul.mp (hx _ hy)
    · change x.val.2 * h.val.val.2 = h.val.val.2 * x.val.2
      rw [hh, mul_one, one_mul]
  rw [← f.isMap.restrict h]
  exact (map_mul f.ξ x h.val).symm.trans ((congrArg f.ξ he).trans (map_mul f.ξ h.val x))

/-- The action on the new centre is dual to the action on the fundamental
group. Together with the old dual group this centre generates the new dual group. -/
theorem inertia_lift (f : ZPair.Hom d)
    (hs : ZPair.RespectsGalois d S.projection.toMonoidHom)
    (v : FinitePlace F) (hD : S.IsUnramifiedAt D v)
    (hπ : ∀ σ ∈ inertia v, ∀ a : ZPair.New (AlgebraicClosure F) z,
      ZPair.newAction (AlgebraicClosure F) z ((S.G.localization (.inr v)).closure.res σ) a = a)
    (w : S.Wv (.inr v)) (hw : w ∈ S.weilInertia v) :
    ∃ x : D.datum.group, x.val.2 = S.localization (.inr v) w ∧
      ∀ y ∈ J.dual, (f.ξ x).val.1 * y * (f.ξ x).val.1⁻¹ = y := by
  obtain ⟨g, hg, hg'⟩ := hD w hw
  let x : D.datum.group := ⟨(g, S.localization (.inr v) w), hg⟩
  refine ⟨x, rfl, ?_⟩
  intro y hy
  let k : (ZPair.target J).ker := ⟨⟨(y, 1), hy⟩, rfl⟩
  obtain ⟨t, h, hk⟩ := d.generate k
  have ht : dualAct S.projection.toMonoidHom (ZPair.newAction (AlgebraicClosure F) z)
      (ZPair.source D.datum x) t = t := by
    apply MonoidHom.ext
    intro a
    have hi : S.localProjection (.inr v) w ∈ inertia v := hw
    have he := hπ _ ((inertia v).inv_mem hi) a.toAdd
    rw [map_inv, ← S.commutes] at he
    exact congrArg (fun b => t (Multiplicative.ofAdd b)) he
  have hc : Commute (f.ξ x) (d.new t) :=
    mul_inv_eq_iff_eq_mul.mp ((f.conj_new hs x t).trans (congrArg d.new ht))
  have hcomm : Commute (f.ξ x) k.val := by
    rw [hk]
    exact hc.mul_right (commute_image (R := R) f x hg' h)
  exact congrArg (fun b : J.group => b.val.1) (mul_inv_eq_iff_eq_mul.mpr hcomm.eq)

end Inertia

section Realize

variable {L : MatrixLGroup (Field.absoluteGaloisGroup F)}

/-- Compatibility on a pair of maximal tori, expressed on the kernel of the
Weil projection of the endoscopic extension. -/
def Compatible {z : ZExtension R.group.G} (m : DualModel F z.H L)
    (d : ZPair.DualRealization D.datum (AlgebraicClosure F) z
      (L.weilPullback S.projection.toMonoidHom)) : Prop :=
  ∃ (a : Choice F z.H) (b : Choice F R.group.G) (r : a.torus ⟶ b.torus),
    CommGroupScheme.groupHom r ≫ b.inclusion = a.inclusion ≫ z.p ∧
    ∀ (t : TorusDualPoints b) (ht : (R.dualModel.embed b t, (1 : S.W)) ∈ D.datum.group),
      (d.i ⟨⟨_, ht⟩, rfl⟩).val.1 = m.embed a (dualPullback a b
        ((CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map r) t)

set_option maxHeartbeats 1200000 in
/-- Install the matrix embedding on the family, then attach the character.
One choice works simultaneously at all places satisfying the local hypotheses. -/
theorem realize (A : R.AuxiliaryFamily)
    (hA : IsQuasiSplit A.z.H)
    (m : DualModel F A.z.H L)
    (d : ZPair.DualRealization D.datum (AlgebraicClosure F) A.z
      (L.weilPullback S.projection.toMonoidHom))
    (hd : Compatible (R := R) m d) (hs : ZPair.RespectsGalois d S.projection.toMonoidHom)
    (f : ZPair.Hom d) (p : CentralDualProjection S.projection.toMonoidHom m A.z.i)
    {M : S.WeilModel} {pair : GlobalTorusPairingFamily F S.W} (hn : M.Normalized pair) :
    ∃ B : R.QuasiSplitAuxiliary, Nonempty (QuasiSplitAuxiliary.Attached pair B) ∧
      ∀ v : FinitePlace F, A.IsGoodAt v → S.IsUnramifiedAt D v →
        (∀ σ ∈ inertia v, ∀ a : ZPair.New (AlgebraicClosure F) A.z,
          ZPair.newAction (AlgebraicClosure F) A.z
            ((S.G.localization (.inr v)).closure.res σ) a = a) → B.IsUnramifiedAt v := by
  obtain ⟨⟨dm, hdm⟩, localModels⟩ := auxiliaryDualModels F A.H A.index hA L m
  subst m
  have hclosed := (zPairMatrix.{0,0,0,0} D.datum F (AlgebraicClosure F) R.group.G A.z
    (L.weilPullback S.projection.toMonoidHom) d).1 f
  let B : R.QuasiSplitAuxiliary := {
    base := A.base
    baseIndex := A.extension.index A.index
    baseIso := A.baseIso
    H := A.H
    extension := A.extension
    index := A.index
    index_base := rfl
    simplyConnected := A.simplyConnected
    quasiSplit := hA
    galoisL := L
    dualModel := dm
    baseClosure := A.baseClosure
    closure := A.closure
    localDualModel := fun v => by
      rw [← A.closure v]
      exact (localModels v).some
    embedding := (L.weilPullback S.projection.toMonoidHom).group.subtype.comp f.ξ
    continuous := continuous_subtype_val.comp f.isMap.continuous
    lies_over := f.isMap.over
    mem := fun x => (f.ξ x).property
    injective := fun _ _ e => hclosed.injective (Subtype.ext e)
    dual := by
      obtain ⟨a, b, r, hr, ht⟩ := hd
      refine ⟨a, b, r, hr, ?_⟩
      intro t ht'
      let k : (ZPair.source D.datum).ker := ⟨⟨_, ht'⟩, rfl⟩
      exact (congrArg (fun u : (L.weilPullback S.projection.toMonoidHom).group => u.val.1)
        (f.isMap.restrict k)).trans (ht t ht')
    kernelCharacter := ⟨1, fun _ => rfl⟩ }
  obtain ⟨χ, hχ⟩ := QuasiSplitAuxiliary.exists_attached B p hn
  refine ⟨{ B with kernelCharacter := χ }, hχ, ?_⟩
  rintro v ⟨hG, hZ, hK, hq⟩ hD hπ
  refine ⟨hG, hZ, hK, hq, ?_⟩
  intro w hw
  obtain ⟨x, hx, hy⟩ := inertia_lift (R := R) f hs v hD hπ w hw
  rw [dual_weilPullback] at hy
  exact ⟨x, hx, hy⟩

end Realize

end AuxiliaryFamily
end Langlands.Endoscopy.Global.Realization
