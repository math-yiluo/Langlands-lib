import Langlands.Endoscopy.Weighted.PinnedCell
import Langlands.Endoscopy.Weighted.KostantRootAction
import Langlands.Ngo.PrincipalGradingProof
import Langlands.Ngo.ToralInertia
import Langlands.GroupScheme.Rational.RelativeTitsNondegeneracy

/-! # Unit-scaled root pairs and the negative unipotent orbit -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Ngo
open Langlands.GroupScheme.Lie Langlands.GroupScheme.LocalSplitCell
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Endoscopy.Weighted.PinnedOrbit

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 120000

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G} {c : p.base.support → ℤ}

local notation "L" => Additive (lieKernel G k)

/-- A root supplies a reflection of order two. This leaves the torus case unrestricted. -/
theorem two_ne_zero (hw : IsUnit (Nat.card p.rootDatum.weylGroup : k)) (a : p.rootIndex) :
    (2 : k) ≠ 0 := by
  have hd := orderOf_dvd_natCard (RootPairing.weylGroup.ofIdx p.rootDatum a)
  rw [orderOf_eq_prime (ToralWeyl.reflection_sq p.rootDatum a)
    (ToralWeyl.reflection_ne p.rootDatum a)] at hd
  exact (isUnit_of_dvd_unit (by simpa using (Nat.cast_dvd_cast hd :
    (↑(2 : ℕ) : k) ∣ (Nat.card p.rootDatum.weylGroup : k))) hw : IsUnit (2 : k)).ne_zero

/-- The simple coroot tangent in the ambient Lie algebra. -/
def corootH (p : SplitPinning G) (a : p.base.support) : L :=
  cocharacterLieVector (CommGroupScheme.groupHom (p.rootDatum.coroot a) ≫ p.inclusion)

theorem corootH_eq (a : p.base.support) : corootH p a =
    toralVector p (cocharacterTangent (p.rootDatum.coroot a)) := by
  apply Additive.toMul.injective
  apply Subtype.ext
  exact (Category.assoc (gmInfinitesimal (k := k) 1).val
    (CommGroupScheme.groupHom (p.rootDatum.coroot a)).hom.hom p.inclusion.hom.hom).symm

theorem toral_bracket (ξ : lieKernel p.torus.toGrp k) {α : characterLattice p.torus}
    {w : L} (hw : w ∈ weightSpace p.inclusion α) :
    ⁅toralVector p ξ, w⁆ = (characterValue α ξ.val : DualNumber k).snd • w := by
  let := p.isConnectedReductive.smooth
  let C := finiteCoordinates G
  apply (C.equiv (.of k k)).injective
  rw [← adjointDifferentialLieHom_apply_bracket C, map_smul]
  exact adjointDifferentialFamily_targetMap_of_mem_weightSpace C p.inclusion hw ξ

theorem coroot_bracket (a : p.base.support) {w : L}
    (hw : w ∈ weightSpace p.inclusion (p.rootDatum.root a)) :
    ⁅corootH p a, w⁆ = (2 : k) • w := by
  rw [corootH_eq, toral_bracket _ hw, characterValue_cocharacterTangent_snd,
    ← p.isRootDatum.1, p.rootDatum.root_coroot_two, Int.cast_ofNat]

private theorem corootH_ne_zero (hw : IsUnit (Nat.card p.rootDatum.weylGroup : k))
    (a : p.base.support) : corootH p a ≠ 0 := by
  intro he
  have hb := coroot_bracket a (p.pinning.rootVector_mem a)
  rw [he, zero_lie] at hb
  apply p.pinning.rootVector_ne_zero a
  rw [← inv_smul_smul₀ (two_ne_zero hw a) (p.pinning.rootVector a), ← hb, smul_zero]

section Rescaling

variable {T : CommGroupScheme (Spec (CommRingCat.of k))} {i : T.toGrp ⟶ G}
  {xp xm : Ga k ⟶ G}

omit [IsAffineHom G.X.hom] in
private theorem equivariant_scale {χ : characterLattice T}
    (h : VectorGroup.IsTorusEquivariant i xp χ) (s : k) :
    VectorGroup.IsTorusEquivariant i (scaleHom s ≫ xp) χ := by
  intro Z t x
  change _ * rootPoint (scaleHom s ≫ xp) Z x * _ =
    rootPoint (scaleHom s ≫ xp) Z (VectorGroup.charValue χ Z t * x)
  rw [rootPoint_scaleHom, rootPoint_scaleHom, mul_left_comm (baseScalar Z s)
    (VectorGroup.charValue χ Z t)]
  exact h Z t _

omit [IsAffineHom G.X.hom] in
/-- Reciprocal rescaling preserves the product of the two additive coordinates. -/
private theorem relation_scale {ν : cocharacterLattice T} {Z : Over (Spec (CommRingCat.of k))}
    (h : RootCell.RelationOver i ν xp xm Z) {s : k} (hs : s ≠ 0) :
    RootCell.RelationOver i ν (scaleHom s⁻¹ ≫ xp) (scaleHom s ≫ xm) Z := by
  intro a b a' b' u hu ha hb
  have cr (t : k) (x : Z ⟶ (Ga k).X) :
      RootCell.crd (x ≫ (scaleHom t).hom.hom) = baseScalar Z t * RootCell.crd x := by
    rw [comp_scaleHom, RootCell.crd, VectorGroup.coordinates_scalarPoint]
  simp only [RootCell.RelationAt, Grp.comp_hom_hom, ← Category.assoc a, ← Category.assoc b,
    ← Category.assoc a', ← Category.assoc b']
  refine h _ _ _ _ u ?_ ?_ ?_
  · rw [cr, cr, mul_mul_mul_comm, ← map_mul, inv_mul_cancel₀ hs, map_one, one_mul, hu]
  · rw [cr, cr, ha, mul_left_comm]
  · rw [cr, cr, hb, mul_left_comm]

end Rescaling

local instance : IsAffineHom (Ga k).X.hom := VectorGroup.isAffineHom_groupScheme _ 1

/-- Normalize linked pairs independently using the nonzero coroot bracket. -/
theorem rootMaps (hw : IsUnit (Nat.card p.rootDatum.weylGroup : k))
    (hc : ∀ a, IsUnit (c a : k)) : Nonempty (KostantRootMaps p c) := by
  classical
  have := p.isConnectedReductive.smooth
  choose xp xm hp hm hrel using fun a : p.base.support => p.hasRootRankOneRelations a
  have hex (a : p.base.support) : ∃ d : k,
      d • p.pinning.rootVector a = targetMapLinear (xp a) k (gaEpsilon k) := by
    obtain ⟨d, hd⟩ := (p.pinning.trivialization a).surjective
      ⟨_, LinkedRoots.tangent_mem (hp a)⟩
    exact ⟨d, (p.pinning.trivialization_apply_val a d).symm.trans (congrArg Subtype.val hd)⟩
  choose d hd using hex
  let s (a : p.base.support) := (c a : k) * d a
  have hs : ∀ a, s a ≠ 0 := by
    intro a
    refine mul_ne_zero (hc a).ne_zero ?_
    intro hzero
    apply corootH_ne_zero hw a
    have he := LinkedRoots.bracket_eq (hrel a)
    rw [← hd, hzero, zero_smul, zero_lie] at he
    exact he.symm
  refine ⟨?_⟩
  refine ⟨fun a => scaleHom (s a)⁻¹ ≫ xp a, fun a => scaleHom (s a) ≫ xm a,
    fun a => equivariant_scale (hp a) _, fun a => equivariant_scale (hm a) _,
    fun a Z => relation_scale (hrel a Z) (hs a), ?_⟩
  intro a
  rw [targetMap_scaleHom_comp_gaEpsilon, ← hd, smul_comm (c a : k), ← mul_smul (c a : k) (d a)]
  exact inv_smul_smul₀ (hs a) _

variable (p)

/-- Negative grades strictly below degree `-n`. -/
private def deeper (n : ℕ) : Submodule k L :=
  ⨆ i : {i : ℤ // (n : ℤ) < i}, principalGrade p (-i.val)

private theorem below {n : ℕ} {i : ℤ} (hi : (n : ℤ) < i) :
    principalGrade p (-i) ≤ deeper p n :=
  le_iSup (fun j : {j : ℤ // (n : ℤ) < j} => principalGrade p (-j.val)) ⟨i, hi⟩

private theorem deeper_le (n : ℕ) : deeper p n ≤ deeper p 0 := by
  refine iSup_le fun i => below p ?_
  have := i.2
  omega

private theorem peel (n : ℕ) :
    deeper p n ≤ principalGrade p (-((n + 1 : ℕ) : ℤ)) ⊔ deeper p (n + 1) := by
  refine iSup_le fun i => ?_
  have := i.2
  rcases (show i.val = ((n + 1 : ℕ) : ℤ) ∨ ((n + 1 : ℕ) : ℤ) < i.val by omega) with h | h
  · rw [h]; exact le_sup_left
  · exact (below p h).trans le_sup_right

local notation "X" => characterLattice p.torus

private def ht : X →ₗ[ℤ] ℤ := (latticePairing p.torus).flip p.positiveCocharacter

private theorem grade_eq (i : ℤ) :
    principalGrade p i =
      ⨆ β : {β : X // ht p β = p.positiveScale * i}, weightSpace p.inclusion β.val := by
  let : Smooth G.X.hom := p.isConnectedReductive.smooth
  rw [principalGrade_eq_weightSpace_positiveGm, SplitPinning.positiveGm,
    weightSpace_cocharacter_eq_iSup p.isSplitTorus, iSup_subtype']
  rfl

/-- A root action in degree `-n` changes the strictly negative part only below `-n`. -/
private theorem shifts (n : ℕ) {a : p.rootIndex} (ha : p.base.height a = -(n : ℤ))
    {g : AffinePoints G k}
    (hg : ∀ (β : X) (v : L), v ∈ weightSpace p.inclusion β →
      adjoint G k g v - v ∈ ⨆ m : ℕ, weightSpace p.inclusion (β + (m + 1) • p.rootDatum.root a))
    (y : L) (hy : y ∈ deeper p 0) : adjoint G k g y - y ∈ deeper p n := by
  suffices deeper p 0 ≤ (deeper p n).comap (adjoint G k g - LinearMap.id) from this hy
  refine iSup_le fun i => ?_
  rw [grade_eq]
  refine iSup_le fun β v hv => ?_
  apply (show (⨆ m : ℕ, weightSpace p.inclusion (β.val + (m + 1) • p.rootDatum.root a)) ≤
    deeper p n from ?_) (hg β.val v hv)
  refine iSup_le fun m => ?_
  have h : (n : ℤ) < i.val + ((m + 1 : ℕ) : ℤ) * n := by
    have := i.property
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    have := mul_nonneg (Int.natCast_nonneg m) (Int.natCast_nonneg n)
    omega
  refine le_trans ?_ (below p h)
  rw [grade_eq]
  have hα : ht p (p.rootDatum.root a) = p.positiveScale * -(n : ℤ) := by
    change latticePairing p.torus (p.rootDatum.root a) p.positiveCocharacter = _
    rw [p.latticePairing_root_positiveCocharacter, ha]
  have hh : ht p (β.val + (m + 1) • p.rootDatum.root a) =
      p.positiveScale * -(i.val + ((m + 1 : ℕ) : ℤ) * n) := by
    rw [map_add, map_nsmul, nsmul_eq_mul, β.property, hα]
    ring
  exact le_iSup_of_le ⟨_, hh⟩ le_rfl

/-- The correction works at any point of the negative affine space. -/
private def Corrects (z : RegularCartan p) (n : ℕ) (e : L) : Prop :=
  ∀ y ∈ deeper p 0, ∃ g ∈ kostantUMinus p, ∃ w ∈ deeper p 0,
    adjoint G k g (z.vector + y) = z.vector + w ∧ w - y + e ∈ deeper p n

private theorem step (z : RegularCartan p) (n : ℕ) (hn : 0 < n)
    (e : L) (he : e ∈ principalGrade p (-(n : ℤ))) : Corrects p z n e := by
  rw [principalGrade, ite_eq_right (by omega), iSup_subtype'] at he
  refine Submodule.iSup_induction _ he (motive := Corrects p z n) ?_ ?_ ?_
  · rintro ⟨a, ha⟩ w hw y hy
    have hr : p.rootDatum.root a ∈ roots p.inclusion := p.isRootDatum.2.1 ▸ Set.mem_range_self a
    have hreg : (characterValue (p.rootDatum.root a) z.ξ.val : DualNumber k).snd ≠ 0 := by
      rw [← z.tangent]
      exact z.regular a
    obtain ⟨g, hg, hH, hshift⟩ :=
      KostantRootAction.rootTranslation p z.ξ _ hr hreg (-w) (neg_mem hw)
    have hpos : 0 < latticePairing p.torus (p.rootDatum.root a) (-p.positiveCocharacter) := by
      rw [map_neg, p.latticePairing_root_positiveCocharacter, ha, mul_neg, neg_neg]
      exact mul_pos p.positiveScale_pos (by omega)
    have hminus := RelativeRoot.subgroup_le_dynamicUnipotent p.inclusion
      (-p.positiveCocharacter) hpos _ hg
    rw [groupHom_neg_comp_eq_oppositeCocharacter] at hminus
    have hw' := rootWeightSpace_le_principalGrade p a hw
    rw [ha] at hw'
    have hw0 := below p (show ((0 : ℕ) : ℤ) < (n : ℤ) by omega) hw'
    have hd := shifts p n ha hshift y hy
    have hym : adjoint G k g y ∈ deeper p 0 := by
      simpa only [sub_add_cancel] using add_mem (deeper_le p n hd) hy
    refine ⟨g, hminus, adjoint G k g y - w, sub_mem hym hw0, ?_, ?_⟩
    · rw [map_add, RegularCartan.vector, hH]; abel
    · rwa [sub_right_comm, sub_add_cancel]
  · intro y hy
    refine ⟨1, (kostantUMinus p).one_mem, y, hy, ?_, ?_⟩
    · rw [map_one]; rfl
    · simp
  · intro a b ha hb y hy
    obtain ⟨g, hg, v, hv, hgv, h₁⟩ := ha y hy
    obtain ⟨u, hu, w, hw, huw, h₂⟩ := hb v hv
    refine ⟨u * g, (kostantUMinus p).mul_mem hu hg, w, hw, ?_, ?_⟩
    · rw [map_mul, Module.End.mul_apply, hgv, huw]
    · rw [show w - y + (a + b) = (v - y + a) + (w - v + b) by abel]
      exact add_mem h₁ h₂

/-- All strictly negative perturbations are achieved by the negative radical. -/
private theorem reach (z : RegularCartan p) (f : L) (hf : f ∈ deeper p 0) :
    ∃ v ∈ kostantUMinus p, adjoint G k v z.vector = z.vector + f := by
  have aux (n : ℕ) : ∃ v ∈ kostantUMinus p, ∃ y ∈ deeper p 0,
      adjoint G k v z.vector = z.vector + y ∧ y - f ∈ deeper p n := by
    induction n with
    | zero =>
      refine ⟨1, (kostantUMinus p).one_mem, 0, zero_mem _, ?_, ?_⟩
      · rw [map_one, add_zero]; rfl
      · rw [zero_sub]; exact neg_mem hf
    | succ n ih =>
      obtain ⟨v, hv, y, hy, heq, herr⟩ := ih
      obtain ⟨e, he, w, hw, hew⟩ := Submodule.mem_sup.mp (peel p n herr)
      obtain ⟨g, hg, u, hu, heq', herr'⟩ := step p z (n + 1) (by omega) e he y hy
      refine ⟨g * v, (kostantUMinus p).mul_mem hg hv, u, hu, ?_, ?_⟩
      · rw [map_mul, Module.End.mul_apply, heq, heq']
      · rw [show u - f = u - y + e + w by rw [add_assoc, hew]; abel]
        exact add_mem herr' hw
  have hempty : deeper p (coxeterBound p.base) = ⊥ := by
    apply bot_unique
    refine iSup_le fun i => (principalGrade_eq_bot_of_lt_natAbs p _ ?_).le
    have := i.2
    omega
  obtain ⟨v, hv, y, _, h, hy⟩ := aux (coxeterBound p.base)
  rw [hempty, Submodule.mem_bot, sub_eq_zero] at hy
  exact ⟨v, hv, by rwa [hy] at h⟩

/-- The sum for any linked family has degree minus one. -/
theorem negative (z : RegularCartan p) (r : KostantRootMaps p c) :
    ∃ v ∈ kostantUMinus p, adjoint G k v z.vector = z.vector + r.lowering := by
  apply reach p z
  apply below p (show ((0 : ℕ) : ℤ) < 1 by decide)
  let := p.rootDatum.indexNeg
  apply Submodule.sum_mem
  intro a _
  have h := rootWeightSpace_le_principalGrade p (-a.val)
  rw [p.base.height_reflectionPerm_self, p.base.height_one_of_mem_support a.property] at h
  exact h (by simpa using LinkedRoots.tangent_mem (r.neg_weight a))

end Langlands.Endoscopy.Weighted.PinnedOrbit
