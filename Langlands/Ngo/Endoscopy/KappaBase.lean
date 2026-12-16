import Langlands.Ngo.Endoscopy.Roots
import Langlands.LinearAlgebra.SimpleReflectionWords
import Langlands.LinearAlgebra.RootDatumCoweightFace

/-! # The induced base of the endoscopic root datum -/

namespace Langlands.Ngo

open Langlands.LinearAlgebra

universe u v w

section

variable {J X Y : Type*} [Finite J] [AddCommGroup X] [AddCommGroup Y]
  {P : RootDatum J X Y}

/-- A functional positive on the simple roots is regular and detects positivity. -/
private theorem signs_of_simple (b : P.Base) (f : X →ₗ[ℤ] ℤ)
    (hs : ∀ i ∈ b.support, 0 < f (P.root i)) (i : J) :
    f (P.root i) ≠ 0 ∧ (b.IsPos i ↔ 0 < f (P.root i)) := by
  have hp (j : J) (hj : b.IsPos j) : 0 < f (P.root j) := by
    apply hj.induction_on_add hs
    intro a c k hk ha hc
    rw [hk, map_add]
    exact add_pos ha (hs c hc)
  rcases RootPairing.Base.IsPos.or_neg b i with hi | hi
  · exact ⟨(hp i hi).ne', iff_of_true hi (hp i hi)⟩
  · have hn := hp _ hi
    change 0 < f (P.root (P.reflectionPerm i i)) at hn
    rw [P.root_reflectionPerm, P.reflection_apply_self, map_neg, neg_pos] at hn
    exact ⟨hn.ne, iff_of_false ((RootPairing.Base.IsPos.neg_iff_not b i).mp hi) hn.not_gt⟩

/-- A simple root for one base cannot decompose into a sum of roots positive for both. -/
private theorem support_subset_of_same_signs (b c : P.Base)
    (h : ∀ i, b.IsPos i ↔ c.IsPos i) : b.support ⊆ c.support := by
  intro i hi
  have hp := (h i).mp (b.isPos_of_mem_support hi)
  suffices b.IsPos i ∧ (i ∈ b.support → i ∈ c.support) from this.2 hi
  apply hp.induction_on_add
  · intro j hj
    exact ⟨(h j).mpr (c.isPos_of_mem_support hj), fun _ => hj⟩
  · intro j k l he hj hk
    have hk' := (h k).mpr (c.isPos_of_mem_support hk)
    refine ⟨hj.1.add hk' he, fun hl => ?_⟩
    have he' := b.height_add he
    rw [b.height_one_of_mem_support hl] at he'
    have hj' : 0 < b.height j := hj.1
    change 0 < b.height k at hk'
    omega

private theorem base_eq_of_same_signs (b c : P.Base)
    (h : ∀ i, b.IsPos i ↔ c.IsPos i) : b = c := by
  have hs := Finset.Subset.antisymm (support_subset_of_same_signs b c h)
    (support_subset_of_same_signs c b fun i => (h i).symm)
  cases b
  cases c
  rw [RootPairing.Base.mk.injEq]
  exact hs

end

/-- Restrict the two positive systems to the roots selected by the dual torus point. -/
theorem kappaBase : KappaBaseStatement.{u, v, w} := by
  intro D κ
  let := Fintype.ofFinite D.I
  let := Fintype.ofFinite (KappaRoot D κ)
  let y := ∑ᶠ (i : D.I) (_ : D.datum.coroot i ∈
    DominantTriangular.positiveCone D.datum.flip D.base.flip), D.datum.coroot i
  let f := D.datum.flip.toLinearMap y
  have hf (i : D.I) (hi : i ∈ D.base.support) : 0 < f (D.datum.root i) := by
    have htwo : f (D.datum.root i) = 2 :=
      WeylCharacter.pairing_sum_positiveRoots_eq_two D.base.flip ⟨i, hi⟩
    rw [htwo]
    decide
  -- Use the same ambient coroot functional on both data.
  let g := f ∘ₗ D.datum.CoPolarization
  have hgf (i : D.I) : 0 < g (D.datum.coroot i) ↔ 0 < f (D.datum.root i) :=
    GroupScheme.SplitExistence.dual_polarization_root_pos_iff D.datum.flip f i
  have hr := signs_of_simple D.base f hf
  have hc := signs_of_simple D.base.flip g fun i hi => (hgf i).mpr (hf i hi)
  obtain ⟨b, hb⟩ := RootDatumCoweightFace.exists_base_support (kappaRootDatum D κ) y
    (fun i => (hr i.val).1)
  have hbpos (i : KappaRoot D κ) (hi : i ∈ b.support) :
      0 < f ((kappaRootDatum D κ).root i) := by
    have hm : i ∈ (b.support : Set (KappaRoot D κ)) := hi
    rw [hb] at hm
    exact hm.1
  have hr' := signs_of_simple b f hbpos
  have hc' := signs_of_simple b.flip g fun i hi => (hgf i.val).mpr (hbpos i hi)
  have h : IsKappaBase D κ b := fun i =>
    ⟨(hr' i).2.trans (hr i.val).2.symm, (hc' i).2.trans (hc i.val).2.symm⟩
  exact ⟨b, h, fun c hc => base_eq_of_same_signs c b fun i => (hc i).1.trans (h i).1.symm⟩

end Langlands.Ngo
