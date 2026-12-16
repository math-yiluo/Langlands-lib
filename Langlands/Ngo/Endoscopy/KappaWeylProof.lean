import Langlands.Ngo.Endoscopy.Stabilizer
import Langlands.LinearAlgebra.SimpleReflectionWords
import Mathlib.Order.Preorder.Finite

/-! # Splitting the extended Weyl stabilizer of a dual torus point -/

noncomputable section

namespace Langlands.Ngo

open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard
open Langlands.LinearAlgebra.DominantTriangular Langlands.LinearAlgebra.WeylCharacter

universe u v w

section Base

variable {I X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum I X Y}
  (b : P.Base)

private theorem index_neg (a : P.Aut) (i : I) :
    letI := P.indexNeg
    a.indexEquiv (-i) = -a.indexEquiv i := by
  apply P.root.injective
  change P.root (a.indexEquiv (P.reflectionPerm i i)) =
    P.root (P.reflectionPerm (a.indexEquiv i) (a.indexEquiv i))
  rw [← a.root_weightMap_apply P P, P.root_reflectionPerm, P.reflection_apply_self,
    map_neg, a.root_weightMap_apply P P, P.root_reflectionPerm, P.reflection_apply_self]

private theorem map_root_sum (a : P.Aut) {i j k : I} (hk : P.root k = P.root i + P.root j) :
    P.root (a.indexEquiv k) = P.root (a.indexEquiv i) + P.root (a.indexEquiv j) := by
  simp only [← a.root_weightMap_apply P P, hk, map_add]

variable [Finite I]

private theorem isPos_iff_of_simple (a : P.Aut)
    (h : ∀ i ∈ b.support, b.IsPos (a.indexEquiv i)) (i : I) :
    b.IsPos i ↔ b.IsPos (a.indexEquiv i) := by
  have hp (j : I) (hj : b.IsPos j) : b.IsPos (a.indexEquiv j) := by
    apply hj.induction_on_add h
    exact fun _ l _ he hu hl => hu.add (h l hl) (map_root_sum a he)
  refine ⟨hp i, fun hi => ?_⟩
  let := P.indexNeg
  by_contra hn
  have hn' := hp (-i) ((RootPairing.Base.IsPos.neg_iff_not b i).mpr hn)
  rw [index_neg, RootPairing.Base.IsPos.neg_iff_not] at hn'
  exact hn' hi

/-- If positivity is preserved, a sum of two positive roots cannot map to a simple root. -/
private theorem simple_preimage (a : P.Aut)
    (h : ∀ i, b.IsPos i ↔ b.IsPos (a.indexEquiv i)) (i : I)
    (hi : a.indexEquiv i ∈ b.support) : i ∈ b.support := by
  have hp := (h i).mpr (b.isPos_of_mem_support hi)
  revert hi
  apply hp.induction_on_add
  · exact fun _ hj _ => hj
  · intro j k l he _ hk hl
    have ht := b.height_add (map_root_sum a he)
    have ht' := b.height_one_of_mem_support hl
    have hk' : 0 < b.height (a.indexEquiv k) := (h k).mp (b.isPos_of_mem_support hk)
    have hj : 0 < b.height (a.indexEquiv j) := by
      apply (h j).mp
      exact ((h l).mpr (b.isPos_of_mem_support hl)).sub hk (eq_sub_iff_add_eq.mpr he.symm)
    omega

private theorem mem_based_iff_pos (a : P.Aut) :
    a ∈ basedAutomorphisms P b ↔ ∀ i, b.IsPos i ↔ b.IsPos (a.indexEquiv i) := by
  constructor
  · intro ha
    exact isPos_iff_of_simple b a fun i hi => b.isPos_of_mem_support ((ha i).mp hi)
  · intro h i
    refine ⟨fun hi => ?_, simple_preimage b a h i⟩
    have hinv (j : I) : b.IsPos j ↔ b.IsPos ((a⁻¹).indexEquiv j) := by
      change b.IsPos j ↔ b.IsPos (a.indexEquiv.symm j)
      simpa only [Equiv.apply_symm_apply] using (h (a.indexEquiv.symm j)).symm
    apply simple_preimage b a⁻¹ hinv
    change a.indexEquiv.symm (a.indexEquiv i) ∈ b.support
    rwa [Equiv.symm_apply_apply]

variable [P.IsReduced]

/-- Choose a Weyl correction preserving a maximal set of positive roots. If a simple
root has negative preimage, reflecting at it strictly enlarges this set. -/
private theorem exists_weyl_correction (a : P.Aut) :
    ∃ w : P.weylGroup, w.val * a ∈ basedAutomorphisms P b := by
  let := P.indexNeg
  let good (w : P.weylGroup) := {i | b.IsPos i ∧ b.IsPos ((w.val * a).indexEquiv i)}
  obtain ⟨_, ⟨w, rfl⟩, hmax⟩ := (Set.range good).toFinite.exists_maximal (Set.range_nonempty good)
  let e := w.val * a
  refine ⟨w, ?_⟩
  suffices e⁻¹ ∈ basedAutomorphisms P b from inv_mem_iff.mp this
  apply (mem_based_iff_pos b e⁻¹).mpr
  apply isPos_iff_of_simple
  intro j hj
  change b.IsPos (e.indexEquiv.symm j)
  by_contra hn
  let v := RootPairing.weylGroup.ofIdx P j * w
  have hsub : good w ⊆ good v := by
    rintro i ⟨hi, he⟩
    have hne : e.indexEquiv i ≠ j := by
      intro heq
      exact hn ((e.indexEquiv.symm_apply_eq.mpr heq.symm).symm ▸ hi)
    exact ⟨hi, he.reflectionPerm hj hne⟩
  have hrev : good v ⊆ good w := hmax (Set.mem_range_self v) hsub
  have hnew : -(e.indexEquiv.symm j) ∈ good v := by
    refine ⟨(RootPairing.Base.IsPos.neg_iff_not b _).mpr hn, ?_⟩
    change b.IsPos (P.reflectionPerm j (e.indexEquiv (-(e.indexEquiv.symm j))))
    rw [index_neg, Equiv.apply_symm_apply]
    change b.IsPos (P.reflectionPerm j (P.reflectionPerm j j))
    rw [P.reflectionPerm_self]
    exact b.isPos_of_mem_support hj
  have h := (hrev hnew).2
  change b.IsPos (e.indexEquiv (-(e.indexEquiv.symm j))) at h
  rw [index_neg, Equiv.apply_symm_apply, RootPairing.Base.IsPos.neg_iff_not] at h
  exact h (b.isPos_of_mem_support hj)

omit [Finite I] [P.IsReduced] in
private theorem weight_mem_reflectionGroup (a : P.Aut) (ha : a ∈ P.weylGroup) :
    RootPairing.Equiv.weightHom P a ∈ reflectionGroup P := by
  induction ha using RootPairing.weylGroup.induction with
  | mem i =>
    rw [RootPairing.Equiv.weightHom_apply, RootPairing.Equiv.reflection_weightEquiv]
    exact reflection_mem_reflectionGroup P i
  | one => rw [map_one]; exact one_mem _
  | mul _ _ _ _ hu hv => rw [map_mul]; exact mul_mem hu hv

private theorem weyl_one_of_based (w : P.weylGroup) (hw : w.val ∈ basedAutomorphisms P b) :
    w = 1 := by
  apply Subtype.ext
  apply RootPairing.Equiv.weightHom_injective P
  rw [Subgroup.coe_one, map_one]
  refine eq_one_of_forall_simple b (weight_mem_reflectionGroup w.val w.property) ?_
  intro i
  rw [RootPairing.Equiv.weightHom_apply, RootPairing.Equiv.weightEquiv_apply,
    w.val.root_weightMap_apply P P]
  exact root_mem_positiveCone P b ⟨_, (hw i.val).mp i.property⟩

end Base

variable (D : BasedDatum) (κ : DualTorus D) (b : (kappaRootDatum D κ).Base)

/-- Restriction recovers the original Weyl element on the endoscopic datum. -/
theorem restrictKappa_weylLift (w : (kappaRootDatum D κ).weylGroup) :
    restrictKappa D κ (kappaWeylLift D κ w) = w.val := by
  apply RootPairing.Equiv.weightHom_injective (kappaRootDatum D κ)
  ext x
  change (extendedAut D (SemidirectProduct.inl (kappaWeyl D κ w))).weightEquiv x =
    w.val.weightEquiv x
  rw [extendedAut, SemidirectProduct.lift_inl]
  exact DFunLike.congr_fun (weylInclusion_weight (kappaRootSubdatum D κ) w) x

/-- The subgroup preserving the base is detected by the ambient dual positive roots. -/
theorem mem_kappaPi0_iff (hb : IsKappaBase D κ b) (g : kappaStabilizer D κ) :
    g ∈ KappaPi0 D κ b ↔ ∀ i : KappaRoot D κ, D.base.flip.IsPos i.val ↔
      D.base.flip.IsPos ((extendedAut D g.val).indexEquiv i.val) := by
  let a := restrictKappa D κ g
  change flipAut (kappaRootDatum D κ) a ∈ basedAutomorphisms _ b.flip ↔ _
  rw [mem_based_iff_pos, flipAut_indexEquiv]
  exact forall_congr' fun i => iff_congr (hb i).2 (hb (a.indexEquiv i)).2

/-- Multiplication gives unique factorization for every choice of subsystem base. -/
theorem kappaProduct_bijective : Function.Bijective (kappaProduct D κ b) := by
  constructor
  · apply (injective_iff_map_eq_one (kappaProduct D κ b)).mpr
    intro z hz
    change kappaWeylLift D κ z.left * z.right.val = 1 at hz
    have hleft : z.left = 1 := by
      apply weyl_one_of_based b
      rw [← restrictKappa_weylLift, eq_inv_of_mul_eq_one_left hz]
      exact (KappaPi0 D κ b).inv_mem z.right.property
    apply SemidirectProduct.ext hleft
    apply Subtype.ext
    rw [hleft, map_one, one_mul] at hz
    exact hz
  · intro g
    obtain ⟨w, hw⟩ := exists_weyl_correction b (restrictKappa D κ g)
    have hp : kappaWeylLift D κ w * g ∈ KappaPi0 D κ b := by
      rw [KappaPi0, Subgroup.mem_comap, map_mul, restrictKappa_weylLift]
      exact hw
    refine ⟨⟨w⁻¹, ⟨_, hp⟩⟩, ?_⟩
    change kappaWeylLift D κ w⁻¹ * (kappaWeylLift D κ w * g) = g
    rw [map_inv, inv_mul_cancel_left]

/-- The dual positive system selects a complement to the endoscopic Weyl group. -/
theorem kappaWeylSplitting : KappaWeylStatement.{u, v, w} := by
  intro D κ b hb
  exact ⟨mem_kappaPi0_iff D κ b hb, kappaProduct_bijective D κ b⟩

end Langlands.Ngo
