import Langlands.Endoscopy.Weighted.KostantCorrectionTransport
import Langlands.GroupScheme.Rational.CrossTorusRootTransport
import Langlands.GroupScheme.Rational.MaximalSplitGeneratedCell
import Langlands.GroupScheme.Rational.RelativeTitsNondegeneracy
import Langlands.GroupScheme.Rational.RootSubgroupStability

/-! # Negative root groups in adjacent chambers -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry Opposite Langlands.GroupScheme Langlands.Ngo
open Langlands.GroupScheme.LocalSplitCell
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Endoscopy.Weighted.KostantTransition

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 150000

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G} {c : p.base.support → ℤ}
  (r : KostantRootMaps p c) (a : p.base.support)

local instance : p.rootDatum.IsReduced := p.isReduced
local notation "X" => characterLattice p.torus

/-- Height for the negative chamber, scaled by the pinning's positive scale. -/
def depth (p : SplitPinning G) : characterLattice p.torus →ₗ[ℤ] ℤ :=
  (latticePairing p.torus).flip (-p.positiveCocharacter)

/-- Sum of the two adjacent height functions. -/
def wall : X →ₗ[ℤ] ℤ := depth p + (depth p).comp (p.rootDatum.reflection a).toLinearMap

private theorem depth_neg_iff (i : p.rootIndex) :
    0 < depth p (-p.rootDatum.root i) ↔ p.base.IsPos i := by
  change 0 < latticePairing p.torus (-p.rootDatum.root i) (-p.positiveCocharacter) ↔ _
  rw [map_neg, map_neg, LinearMap.neg_apply, neg_neg,
    p.latticePairing_root_positiveCocharacter_pos_iff]

theorem simple_depth : 0 < depth p (-p.rootDatum.root a) :=
  (depth_neg_iff (p := p) a.val).mpr (p.base.isPos_of_mem_support a.property)

theorem wall_zero : wall a (-p.rootDatum.root a) = 0 := by
  change depth p _ + depth p (p.rootDatum.reflection a (-p.rootDatum.root a)) = 0
  rw [map_neg, map_neg, RootPairing.reflection_apply_self, neg_neg, neg_add_cancel]

private theorem reflected_depth (i : p.rootIndex) (hi : p.base.IsPos i) (hne : i ≠ a.val) :
    0 < depth p (p.rootDatum.reflection a (-p.rootDatum.root i)) := by
  rw [map_neg, ← RootPairing.root_reflectionPerm, depth_neg_iff]
  exact hi.reflectionPerm a.property hne

theorem wall_other (b : p.base.support) (hb : b ≠ a) : 0 < wall a (-p.rootDatum.root b) :=
  add_pos (simple_depth b) (reflected_depth a b (p.base.isPos_of_mem_support b.property)
    (fun h => hb (Subtype.ext h)))

private theorem positive_reflection (α : X) (hr : α ∈ roots p.inclusion)
    (hd : 0 < depth p α) (hw : 0 < wall a α) : 0 < depth p (p.rootDatum.reflection a α) := by
  rw [← p.isRootDatum.2.1] at hr
  obtain ⟨i, hi⟩ := hr
  have he : α = -p.rootDatum.root (p.rootDatum.reflectionPerm i i) := by
    rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, neg_neg, hi]
  rw [he] at hd hw ⊢
  apply reflected_depth a _ ((depth_neg_iff _).mp hd)
  intro h
  rw [h, wall_zero] at hw
  exact lt_irrefl _ hw

private theorem negative {α : X} (hd : 0 < depth p α) {g : Lie.AffinePoints G k}
    (hg : g ∈ (RelativeRoot.subgroup p.inclusion α).carrier _) : g ∈ kostantUMinus p := by
  rw [kostantUMinus, SplitPinning.positiveGm, ← groupHom_neg_comp_eq_oppositeCocharacter]
  exact RelativeRoot.subgroup_le_dynamicUnipotent p.inclusion (-p.positiveCocharacter)
    (a := α) hd _ hg

theorem positive_point (t : k) : simpleRootPoint (r.pos a) t ∈ kostantUPlus p := by
  have h := (p.latticePairing_root_positiveCocharacter_pos_iff a).mpr
    (p.base.isPos_of_mem_support a.property)
  apply RelativeRoot.subgroup_le_dynamicUnipotent p.inclusion p.positiveCocharacter h _
  apply MaximalSplitSubgroup.range_le_subgroup_of_isTorusEquivariant _ _ _ (r.pos_weight a) _
  exact SubgroupFunctor.mem_range.mpr ⟨_, rfl⟩

theorem negative_point (t : k) : simpleRootPoint (r.neg a) t ∈ kostantUMinus p := by
  apply negative (simple_depth a)
  apply MaximalSplitSubgroup.range_le_subgroup_of_isTorusEquivariant _ _ _ (r.neg_weight a) _
  exact SubgroupFunctor.mem_range.mpr ⟨_, rfl⟩

/-- Intersection with the conjugate by `m` of the negative unipotent subgroup. -/
def common (p : SplitPinning G) (m : Lie.AffinePoints G k) : Subgroup (Lie.AffinePoints G k) :=
  kostantUMinus p ⊓ (kostantUMinus p).comap (MulAut.conj m⁻¹).toMonoidHom

theorem mem_common {g m : Lie.AffinePoints G k} : g ∈ common p m ↔
    g ∈ kostantUMinus p ∧ m⁻¹ * g * m ∈ kostantUMinus p := by
  change g ∈ kostantUMinus p ∧ m⁻¹ * g * (m⁻¹)⁻¹ ∈ kostantUMinus p ↔ _
  rw [inv_inv]

theorem root_common (hc : GoodCharacteristic k p.base) (t : kˣ) (α : X)
    (hr : α ∈ roots p.inclusion) (hd : 0 < depth p α) (hw : 0 < wall a α)
    {g : Lie.AffinePoints G k} (hg : g ∈ (RelativeRoot.subgroup p.inclusion α).carrier _) :
    g ∈ common p ((cartanCoroot p a t ≫ p.inclusion.hom.hom) * r.simpleLift a) := by
  refine mem_common.mpr ⟨negative hd hg, negative (positive_reflection a α hr hd hw) ?_⟩
  let x := cartanCoroot p a t ≫ p.inclusion.hom.hom
  have hx : x ∈ (SubgroupFunctor.range p.inclusion).carrier _ :=
    SubgroupFunctor.mem_range.mpr ⟨_, rfl⟩
  have hxg := RelativeRoot.subgroup_isNormalizedBy_range p.inclusion α _ _ _
    (Subgroup.inv_mem _ hx) hg
  rw [inv_inv] at hxg
  let σ := latticeReflectionIso (p.rootDatum.root a) (p.rootDatum.coroot a) (pairing_two a)
  let n := weylPoint (r.pos a) (r.neg a)
  have h := RelativeRoot.comp_mem_subgroup_of_transport σ.symm (G.innerIso n⁻¹).hom
    (normalizes r a).inv α hxg
  rw [GroupScheme.comp_innerIso_hom, G.constantPoint_inv, inv_inv] at h
  have he : p.rootDatum.reflection a α = characterLattice.congr σ.symm α := reflected_character a α
  rw [he, simple_eq r a hc, mul_inv_rev]
  simpa only [mul_assoc, x, n] using h

end Langlands.Endoscopy.Weighted.KostantTransition
