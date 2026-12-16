import Langlands.Ngo.Endoscopy.Roots
import Langlands.Ngo.Endoscopy.WeylInclusion
import Langlands.Endoscopy.DualTorus
import Langlands.Endoscopy.DualRootDatum
import Mathlib.GroupTheory.SemidirectProduct

/-! # The extended Weyl stabilizer of a complex dual torus point -/

noncomputable section

namespace Langlands.Ngo

open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard Multiplicative SemidirectProduct

universe u v w

variable (D : BasedDatum) (κ : DualTorus D)

theorem kappaRootSubdatum : IsRootSubdatum D.datum (kappaRootDatum D κ) :=
  ⟨rfl, fun j => ⟨j.val, rfl, rfl⟩⟩

/-- The inclusion of the endoscopic Weyl group in the ambient Weyl group. -/
abbrev kappaWeyl := weylInclusion (kappaRootSubdatum D κ)

theorem kappaWeyl_range : (kappaWeyl D κ).range = Subgroup.closure
    (RootPairing.weylGroup.ofIdx D.datum '' {i : D.I | κ (ofAdd (D.datum.coroot i)) = 1}) := by
  rw [Set.image_eq_range]
  exact weylInclusion_range (kappaRootSubdatum D κ) Subtype.val (fun _ => rfl) (fun _ => rfl)

/-- Based automorphisms act on the Weyl group by conjugation. -/
def outerWeylAction : basedAutomorphisms D.datum D.base →* MulAut D.datum.weylGroup :=
  (weylConj D.datum).comp (basedAutomorphisms D.datum D.base).subtype

/-- The extension by the full group of based automorphisms. -/
abbrev ExtendedWeyl := D.datum.weylGroup ⋊[outerWeylAction D] basedAutomorphisms D.datum D.base

/-- Action of the extended Weyl group on the root datum. -/
def extendedAut : ExtendedWeyl D →* D.datum.Aut :=
  lift D.datum.weylGroup.subtype (basedAutomorphisms D.datum D.base).subtype
    (fun _ => MonoidHom.ext fun _ => rfl)

theorem extendedAut_apply (g : ExtendedWeyl D) :
    extendedAut D g = g.left.val * g.right.val := rfl

/-- The subgroup fixing the given torus point. -/
def kappaStabilizer : Subgroup (ExtendedWeyl D) where
  carrier g := dualAction D (extendedAut D g) κ = κ
  one_mem' := by
    change dualAction D (extendedAut D 1) κ = κ
    rw [map_one, map_one]
    rfl
  mul_mem' {a b} ha hb := by
    change dualAction D (extendedAut D (a * b)) κ = κ
    change dualAction D (extendedAut D a) κ = κ at ha
    change dualAction D (extendedAut D b) κ = κ at hb
    rw [map_mul, map_mul, MulAut.mul_apply, hb, ha]
  inv_mem' {a} ha := by
    change dualAction D (extendedAut D a⁻¹) κ = κ
    change dualAction D (extendedAut D a) κ = κ at ha
    rw [map_inv, map_inv]
    change (dualAction D (extendedAut D a)).symm κ = κ
    apply (dualAction D (extendedAut D a)).injective
    rw [MulEquiv.apply_symm_apply, ha]

theorem mem_kappaStabilizer (g : ExtendedWeyl D) :
    g ∈ kappaStabilizer D κ ↔ dualAction D (extendedAut D g) κ = κ := Iff.rfl

private theorem eval_coroot (g : kappaStabilizer D κ) (i : D.I) :
    κ (ofAdd (D.datum.coroot i)) =
      κ (ofAdd (D.datum.coroot ((extendedAut D g.val).indexEquiv i))) := by
  let a := extendedAut D g.val
  have ha : dualAction D a κ = κ := g.property
  have he := DFunLike.congr_fun ha (ofAdd (D.datum.coroot (a.indexEquiv i)))
  have hc : a.coweightEquiv (D.datum.coroot (a.indexEquiv i)) = D.datum.coroot i := by
    change a.coweightMap _ = _
    rw [RootPairing.Hom.coroot_coweightMap_apply, Equiv.symm_apply_apply]
  rw [dualAction_apply, hc] at he
  exact he

private def restrictedAut (g : kappaStabilizer D κ) : (kappaRootDatum D κ).Aut :=
  let a := extendedAut D g.val
  { weightMap := a.weightMap
    coweightMap := a.coweightMap
    indexEquiv := a.indexEquiv.subtypeEquiv (fun i => by
      exact iff_of_eq (congrArg (· = 1) (eval_coroot D κ g i)))
    weight_coweight_transpose := a.weight_coweight_transpose
    root_weightMap := funext fun i => RootPairing.Hom.root_weightMap_apply _ _ i.val a.toHom
    coroot_coweightMap := funext fun i => RootPairing.Hom.coroot_coweightMap_apply _ _ i.val a.toHom
    bijective_weightMap := a.bijective_weightMap
    bijective_coweightMap := a.bijective_coweightMap }

/-- The action of the full stabilizer on the subsystem, keeping both lattice maps. -/
def restrictKappa : kappaStabilizer D κ →* (kappaRootDatum D κ).Aut where
  toFun := restrictedAut D κ
  map_one' := by
    apply RootPairing.Equiv.weightHom_injective (kappaRootDatum D κ)
    ext x
    change (extendedAut D 1).weightMap x = x
    rw [map_one]
    rfl
  map_mul' g h := by
    apply RootPairing.Equiv.weightHom_injective (kappaRootDatum D κ)
    ext x
    change (extendedAut D (g.val * h.val)).weightMap x =
      (extendedAut D g.val).weightMap ((extendedAut D h.val).weightMap x)
    rw [map_mul]
    rfl

variable (b : (kappaRootDatum D κ).Base)

/-- The subgroup of the stabilizer preserving the chosen simple roots of the subsystem. -/
def KappaPi0 : Subgroup (kappaStabilizer D κ) :=
  (basedAutomorphisms (kappaRootDatum D κ) b).comap (restrictKappa D κ)

/-- Inclusion of the base-preserving subgroup, retaining the Weyl coordinate. -/
def kappaTheta : KappaPi0 D κ b →* ExtendedWeyl D :=
  (kappaStabilizer D κ).subtype.comp (KappaPi0 D κ b).subtype

/-- The ambient based component. -/
def kappaOG : KappaPi0 D κ b →* basedAutomorphisms D.datum D.base :=
  rightHom.comp (kappaTheta D κ b)

/-- The induced based action on the endoscopic datum. -/
def kappaOH : KappaPi0 D κ b →* basedAutomorphisms (kappaRootDatum D κ) b :=
  ((restrictKappa D κ).comp (KappaPi0 D κ b).subtype).codRestrict _ (fun p => p.property)

theorem kappaOH_weight (p : KappaPi0 D κ b) :
    (kappaOH D κ b p).val.weightEquiv = (extendedAut D (kappaTheta D κ b p)).weightEquiv := by
  ext
  rfl

theorem kappaOH_coweight (p : KappaPi0 D κ b) :
    (kappaOH D κ b p).val.coweightEquiv = (extendedAut D (kappaTheta D κ b p)).coweightEquiv := by
  ext
  rfl

/-- Conjugation on the smaller Weyl group by the induced based action. -/
def kappaAction : KappaPi0 D κ b →* MulAut (kappaRootDatum D κ).weylGroup :=
  (outerWeylAction (kappaDatum D κ b)).comp (kappaOH D κ b)

private theorem kappa_invariant (u : (kappaRootDatum D κ).Aut)
    (hu : u ∈ (kappaRootDatum D κ).weylGroup) :
    ∀ y : D.Y, κ (ofAdd (u.coweightEquiv y)) = κ (ofAdd y) := by
  induction hu using RootPairing.weylGroup.induction with
  | mem i =>
    intro y
    change κ (ofAdd (y - D.datum.toLinearMap (D.datum.root i.val) y • D.datum.coroot i.val)) = _
    rw [ofAdd_sub, ofAdd_zsmul, map_div, map_zpow, i.property, one_zpow, div_one]
  | one => exact fun _ => rfl
  | mul a c _ _ ha hc =>
    intro y
    exact (hc (a.coweightEquiv y)).trans (ha y)

theorem kappaWeyl_fixed (u : (kappaRootDatum D κ).weylGroup) :
    inl (kappaWeyl D κ u) ∈ kappaStabilizer D κ := by
  rw [mem_kappaStabilizer, extendedAut, lift_inl]
  apply MonoidHom.ext
  intro y
  change dualAction D (kappaWeyl D κ u).val κ (ofAdd y.toAdd) = _
  rw [dualAction_apply, kappaWeyl, weylInclusion_coweight]
  exact kappa_invariant D κ u.val u.property y.toAdd

/-- Lift of the smaller Weyl group to the stabilizer. -/
def kappaWeylLift : (kappaRootDatum D κ).weylGroup →* kappaStabilizer D κ :=
  (inl.comp (kappaWeyl D κ)).codRestrict _ (kappaWeyl_fixed D κ)

theorem kappaWeyl_conj (p : KappaPi0 D κ b) (u : (kappaRootDatum D κ).weylGroup) :
    kappaWeyl D κ (kappaAction D κ b p u) =
    weylConj D.datum (extendedAut D (kappaTheta D κ b p)) (kappaWeyl D κ u) :=
  weylInclusion_conj (kappaRootSubdatum D κ) _ (kappaOH D κ b p).val
    (kappaOH_weight D κ b p).symm u

theorem weylConj_extendedAut (g : ExtendedWeyl D) (v : D.datum.weylGroup) :
    weylConj D.datum (extendedAut D g) v = g.left * outerWeylAction D g.right v * g.left⁻¹ := by
  apply Subtype.ext
  change (g.left.val * g.right.val) * v.val * (g.left.val * g.right.val)⁻¹ =
    g.left.val * (g.right.val * v.val * g.right.val⁻¹) * g.left.val⁻¹
  group

private theorem kappaWeylLift_conj (p : KappaPi0 D κ b) (u : (kappaRootDatum D κ).weylGroup) :
    kappaWeylLift D κ (kappaAction D κ b p u) = p.val * kappaWeylLift D κ u * p.val⁻¹ := by
  apply Subtype.ext
  let g := kappaTheta D κ b p
  change inl (kappaWeyl D κ (kappaAction D κ b p u)) = g * inl (kappaWeyl D κ u) * g⁻¹
  rw [kappaWeyl_conj, weylConj_extendedAut, map_mul, map_mul, map_inv, inl_aut, map_inv]
  change inl g.left * (inr g.right * inl (kappaWeyl D κ u) * (inr g.right)⁻¹) *
    (inl g.left)⁻¹ = _
  conv_rhs => rw [← inl_left_mul_inr_right g]
  group

/-- Multiplication of the endoscopic reflections and the based complement. -/
def kappaProduct :
    (kappaRootDatum D κ).weylGroup ⋊[kappaAction D κ b] KappaPi0 D κ b →* kappaStabilizer D κ :=
  lift (kappaWeylLift D κ) (KappaPi0 D κ b).subtype
    (fun p => MonoidHom.ext (kappaWeylLift_conj D κ b p))

theorem kappaProduct_apply (z) :
    (kappaProduct D κ b z).val = inl (kappaWeyl D κ z.left) * kappaTheta D κ b z.right := rfl

/-- The complement is characterized by preservation of the induced positive system.
Multiplication with the reflection subgroup identifies the semidirect product with
all extended Weyl elements fixing the torus point. -/
def KappaWeylStatement : Prop :=
  ∀ (D : BasedDatum.{u,v,w}) (κ : DualTorus D) (b : (kappaRootDatum D κ).Base),
    IsKappaBase D κ b →
    (∀ g : kappaStabilizer D κ, g ∈ KappaPi0 D κ b ↔
      ∀ i : KappaRoot D κ, D.base.flip.IsPos i.val ↔
        D.base.flip.IsPos ((extendedAut D g.val).indexEquiv i.val)) ∧
    Function.Bijective (kappaProduct D κ b)

end Langlands.Ngo
