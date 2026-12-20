import Langlands.Endoscopy.Weighted.InducedDiagram
import Langlands.GroupScheme.SplitExistence.IntegralBase

/-! # Induced root data on the reachable subsystems

Every reachable node of the stable recursion of a `RootInduction` is a set of
roots closed under its own reflections and stable under the endoscopic action.
On such a set the original roots, coroots and pairing form a reduced root
datum on the original character and cocharacter lattices, the action restricts
to it, and the endoscopic Levi roots cut out a Levi subset. -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard CentralProjection Multiplicative

universe a b c

namespace InducedDiagramProof

variable {D : BasedDatum.{a,b,c}} {Γ : Type*} [Group Γ]

/-- A set of roots stable under the reflections in its members and under `ρ`. -/
structure IsClosedStable (ρ : Γ →* D.datum.Aut) (R : Set D.I) : Prop where
  reflect : ∀ i ∈ R, ∀ j ∈ R, D.datum.reflectionPerm i j ∈ R
  stable : ∀ g i, (ρ g).indexEquiv i ∈ R ↔ i ∈ R

/-- The coroot reflection formula: a dual point trivial on two coroots is
trivial on the reflected coroot. -/
theorem coroot_reflect (z : DualTorus D) {i j : D.I} (hi : z (ofAdd (D.datum.coroot i)) = 1)
    (hj : z (ofAdd (D.datum.coroot j)) = 1) :
    z (ofAdd (D.datum.coroot (D.datum.reflectionPerm i j))) = 1 := by
  rw [← D.datum.reflectionPerm_coroot, ofAdd_sub, ofAdd_zsmul, map_div, map_zpow,
    hi, hj, one_zpow, div_one]

/-- Evaluation of a fixed dual point is invariant under the action on coroots. -/
theorem coroot_act (ρ : Γ →* D.datum.Aut) {z : DualTorus D}
    (hz : z ∈ (originalSystem D ρ).fixed) (g : Γ) (i : D.I) :
    z (ofAdd (D.datum.coroot ((ρ g).indexEquiv i))) = z (ofAdd (D.datum.coroot i)) := by
  have hz' : dualAction D (ρ g) z = z := hz g
  have he := DFunLike.congr_fun hz' (ofAdd (D.datum.coroot ((ρ g).indexEquiv i)))
  have hc : (ρ g).coweightEquiv (D.datum.coroot ((ρ g).indexEquiv i)) = D.datum.coroot i := by
    change (ρ g).coweightMap _ = _
    rw [RootPairing.Hom.coroot_coweightMap_apply, _root_.Equiv.symm_apply_apply]
  rw [dualAction_apply, hc] at he
  exact he.symm

/-- The roots whose coroots are trivial on a fixed dual point. -/
theorem isClosedStable_ker (ρ : Γ →* D.datum.Aut) {z : DualTorus D}
    (hz : z ∈ (originalSystem D ρ).fixed) :
    IsClosedStable ρ {i | z (ofAdd (D.datum.coroot i)) = 1} where
  reflect _ hi _ hj := coroot_reflect z hi hj
  stable g i := by
    change z _ = 1 ↔ z _ = 1
    rw [coroot_act ρ hz g i]

/-- Both conditions pass to intersections. -/
theorem IsClosedStable.inter {ρ : Γ →* D.datum.Aut} {R R' : Set D.I}
    (h : IsClosedStable ρ R) (h' : IsClosedStable ρ R') : IsClosedStable ρ (R ∩ R') where
  reflect i hi j hj := ⟨h.reflect i hi.1 j hj.1, h'.reflect i hi.2 j hj.2⟩
  stable g i := by
    simp only [Set.mem_inter_iff]
    exact and_congr (h.stable g i) (h'.stable g i)

/-- Every reachable node is closed under its reflections and stable under `ρ`. -/
theorem row_closed {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I} (E : RootInduction ρ σ S M)
    (i : E.Row) : IsClosedStable ρ i.val.val := by
  obtain ⟨R, h⟩ := i
  change IsClosedStable ρ R.val
  induction h with
  | initial h =>
    obtain ⟨q, rfl⟩ := h
    exact isClosedStable_ker ρ (E.rep_mem q.val).1
  | @step R _ s ih =>
    exact ih.inter (isClosedStable_ker ρ ((originalSystem D ρ).rep R s.val.val).property.1)

/-- The Levi roots of the ordinary induction are stable under the endoscopic action. -/
theorem levi_stable {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I} (E : RootInduction ρ σ S M)
    (g : Γ) (i : D.I) : (ρ g).indexEquiv i ∈ M ↔ i ∈ M := by
  obtain ⟨y, hy⟩ := E.levi.1
  have hrefl : ∀ a ∈ Subgroup.closure (RootPairing.Equiv.reflection D.datum '' M),
      ∀ i, a.indexEquiv i ∈ M ↔ i ∈ M := by
    intro a ha
    induction ha using Subgroup.closure_induction with
    | mem a ha =>
      obtain ⟨k, hk, rfl⟩ := ha
      intro i
      have hk' : D.datum.toLinearMap (D.datum.root k) y = 0 := by
        rw [hy] at hk
        exact hk
      have hm (j : D.I) : j ∈ M ↔ D.datum.toLinearMap (D.datum.root j) y = 0 := by
        rw [hy]
        rfl
      change D.datum.reflectionPerm k i ∈ M ↔ i ∈ M
      rw [hm, hm, D.datum.root_reflectionPerm, D.datum.reflection_apply, map_sub, map_smul,
        LinearMap.sub_apply, LinearMap.smul_apply, hk', smul_zero, sub_zero]
    | one => exact fun _ => Iff.rfl
    | mul a b _ _ ha hb => exact fun i => (ha (b.indexEquiv i)).trans (hb i)
    | inv a _ ha =>
      intro i
      have h := ha (a.indexEquiv.symm i)
      rw [_root_.Equiv.apply_symm_apply] at h
      exact h.symm
  have hσ : ∀ i, (σ g).indexEquiv i ∈ M ↔ i ∈ M := fun i =>
    (Set.ext_iff.mp (E.levi.2 g) _).symm.trans (σ g).indexEquiv.injective.mem_set_image
  have hρ : ρ g = (ρ g * (σ g)⁻¹) * σ g := by rw [inv_mul_cancel_right]
  rw [hρ]
  exact (hrefl _ (E.twist g) ((σ g).indexEquiv i)).trans (hσ i)

/-- The endoscopic Levi roots are stable under the endoscopic action. -/
theorem endoscopic_stable {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I} (E : RootInduction ρ σ S M)
    (g : Γ) (i : D.I) : (ρ g).indexEquiv i ∈ S ↔ i ∈ S := by
  rw [E.roots, E.roots, levi_stable E g i, coroot_act ρ E.fixed g i]

/-- The roots of a reflection-closed set with the original roots, coroots and
pairing on the original lattices. -/
def subDatum (R : Set D.I) (h : ∀ i ∈ R, ∀ j ∈ R, D.datum.reflectionPerm i j ∈ R) :
    RootDatum R D.X D.Y where
  toLinearMap := D.datum.toLinearMap
  root := (Function.Embedding.subtype _).trans D.datum.root
  coroot := (Function.Embedding.subtype _).trans D.datum.coroot
  root_coroot_two i := D.datum.root_coroot_two i.val
  reflectionPerm i :=
    { toFun := fun j => ⟨D.datum.reflectionPerm i.val j.val, h _ i.2 _ j.2⟩
      invFun := fun j => ⟨D.datum.reflectionPerm i.val j.val, h _ i.2 _ j.2⟩
      left_inv := fun j => Subtype.ext (D.datum.reflectionPerm_self i.val j.val)
      right_inv := fun j => Subtype.ext (D.datum.reflectionPerm_self i.val j.val) }
  reflectionPerm_root i j := D.datum.reflectionPerm_root i.val j.val
  reflectionPerm_coroot i j := D.datum.reflectionPerm_coroot i.val j.val

instance subDatum_isReduced (R : Set D.I)
    (h : ∀ i ∈ R, ∀ j ∈ R, D.datum.reflectionPerm i j ∈ R) : (subDatum R h).IsReduced where
  eq_or_eq_neg i j := D.reduced.eq_or_eq_neg i.val j.val

/-- The subsystem as a based root datum on the original lattices. The base is
any base supplied by `nonempty_base_int`; nothing below depends on the choice. -/
def subBased (R : Set D.I) (h : ∀ i ∈ R, ∀ j ∈ R, D.datum.reflectionPerm i j ∈ R) :
    BasedDatum.{a,b,c} where
  I := R
  X := D.X
  Y := D.Y
  datum := subDatum R h
  base := (GroupScheme.SplitExistence.nonempty_base_int (subDatum R h)).some

/-- Restriction of an automorphism preserving `R`, keeping both lattice maps. -/
def subAut (R : Set D.I) (h : ∀ i ∈ R, ∀ j ∈ R, D.datum.reflectionPerm i j ∈ R)
    (g : D.datum.Aut) (hg : ∀ i, g.indexEquiv i ∈ R ↔ i ∈ R) : (subBased R h).datum.Aut where
  weightMap := g.weightMap
  coweightMap := g.coweightMap
  indexEquiv := g.indexEquiv.subtypeEquiv fun i => (hg i).symm
  weight_coweight_transpose := g.weight_coweight_transpose
  root_weightMap := funext fun i => RootPairing.Hom.root_weightMap_apply _ _ i.val g.toHom
  coroot_coweightMap := funext fun i =>
    RootPairing.Hom.coroot_coweightMap_apply _ _ i.val g.toHom
  bijective_weightMap := g.bijective_weightMap
  bijective_coweightMap := g.bijective_coweightMap

/-- The restricted action on the subsystem. -/
def subAction (ρ : Γ →* D.datum.Aut) (R : Set D.I)
    (h : ∀ i ∈ R, ∀ j ∈ R, D.datum.reflectionPerm i j ∈ R)
    (hs : ∀ g i, (ρ g).indexEquiv i ∈ R ↔ i ∈ R) : Γ →* (subBased R h).datum.Aut where
  toFun g := subAut R h (ρ g) (hs g)
  map_one' := by
    apply RootPairing.Equiv.weightHom_injective (subBased R h).datum
    ext x
    change (ρ 1).weightMap x = x
    rw [map_one]
    rfl
  map_mul' g g' := by
    apply RootPairing.Equiv.weightHom_injective (subBased R h).datum
    ext x
    change (ρ (g * g')).weightMap x = (ρ g).weightMap ((ρ g').weightMap x)
    rw [map_mul]
    rfl

/-- The reflections of the subsystem in the roots of `S` are those of `D`. -/
theorem leviWeyl_sub (R : Set D.I) (h : ∀ i ∈ R, ∀ j ∈ R, D.datum.reflectionPerm i j ∈ R)
    (S : Set D.I) (hS : S ⊆ R) :
    leviWeyl (subBased R h) {i | i.val ∈ S} = leviWeyl D S := by
  show Subgroup.closure ((subDatum R h).reflection '' {i | i.val ∈ S}) =
    Subgroup.closure (D.datum.reflection '' S)
  congr 1
  ext w
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i.val, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, hS hi⟩, hi, rfl⟩

/-- The identity of the character lattice restricts the parameters. -/
def subRestriction (ρ : Γ →* D.datum.Aut) (R : Set D.I)
    (h : ∀ i ∈ R, ∀ j ∈ R, D.datum.reflectionPerm i j ∈ R)
    (hs : ∀ g i, (ρ g).indexEquiv i ∈ R ↔ i ∈ R) (S : Set D.I) (hS : S ⊆ R) :
    ParameterRestriction ρ (subAction ρ R h hs) S {i | i.val ∈ S} where
  e := LinearEquiv.refl ℤ D.X
  root i := ⟨i.val, rfl⟩
  forward w hw := ⟨w, by rw [leviWeyl_sub R h S hS]; exact hw, fun _ => rfl⟩
  backward v hv := ⟨v, by rw [← leviWeyl_sub R h S hS]; exact hv, fun _ => rfl⟩
  action _ := ⟨1, Subgroup.one_mem _, fun _ => rfl⟩

/-- The endoscopic Levi roots cut out a Levi subset of every reachable subsystem. -/
theorem subLevi {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I} (E : RootInduction ρ σ S M)
    (i : E.Row) :
    IsLevi (subBased i.val.val (row_closed E i).reflect)
      (subAction ρ i.val.val (row_closed E i).reflect (row_closed E i).stable)
      {j | j.val ∈ S} := by
  obtain ⟨y, hy⟩ := E.levi.1
  refine ⟨⟨y, ?_⟩, fun γ => ?_⟩
  · ext j
    have hm : j.val ∈ M ↔ D.datum.toLinearMap (D.datum.root j.val) y = 0 :=
      Set.ext_iff.mp hy j.val
    have hr := (Set.ext_iff.mp (E.row_inter i) j.val).symm
    change j.val ∈ S ↔ D.datum.toLinearMap (D.datum.root j.val) y = 0
    exact hr.trans ⟨fun h => hm.mp h.2, fun h => ⟨j.property, hm.mpr h⟩⟩
  · ext j
    rw [_root_.Equiv.image_eq_preimage_symm]
    change ((ρ γ).indexEquiv.symm j.val) ∈ S ↔ j.val ∈ S
    have h := endoscopic_stable E γ ((ρ γ).indexEquiv.symm j.val)
    rw [_root_.Equiv.apply_symm_apply] at h
    exact h.symm

/-- The induced datum at a reachable node. -/
def induced {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I} (E : RootInduction ρ σ S M)
    (i : E.Row) : InducedDatum ρ i.val where
  H := subBased i.val.val (row_closed E i).reflect
  η := subAction ρ i.val.val (row_closed E i).reflect (row_closed E i).stable
  T := {j | j.val ∈ S}
  restrict := subRestriction ρ i.val.val (row_closed E i).reflect (row_closed E i).stable S
    i.val.property
  index := _root_.Equiv.refl _
  root _ := rfl
  pairing _ _ := rfl
  action _ _ := rfl
  roots _ := Iff.rfl
  levi := subLevi E i

end InducedDiagramProof

/-- Every reachable subsystem of the stable recursion carries an induced root
datum on the common lattices. -/
theorem inducedDiagram {D : BasedDatum.{a,b,c}} {Γ : Type*} [Group Γ] [Finite Γ]
    {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I} (E : RootInduction ρ σ S M) :
    InducedDiagramStatement E :=
  ⟨InducedDiagramProof.induced E⟩

end Langlands.Endoscopy.Weighted
