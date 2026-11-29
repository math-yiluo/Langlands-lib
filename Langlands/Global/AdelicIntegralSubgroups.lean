import Langlands.Global.AdelicLocalInclusion
import Langlands.Global.AdelicGroupPointTopology
import Langlands.Global.AdelesSecondCountable
import Mathlib.Topology.Baire.LocallyCompactRegular

/-! # Open subgroups from almost-everywhere finite-place conditions -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Filter Set Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Global.AdelicGroupPoints

universe u

variable (F : Type u) [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F)))

/-- Adelic points lying in the specified local subgroups at every finite place outside `S`. -/
def finiteIntegralSubgroup
    (U : ∀ v : FinitePlace F, Subgroup (PlaceGroupPoints F G (.inr v)))
    (S : Finset (FinitePlace F)) : Subgroup (AdelicGroupPoints F G) :=
  ⨅ v : {p // p ∉ S}, (U v.val).comap (atPlace F G (.inr v.val)).toMonoidHom

@[simp] theorem mem_finiteIntegralSubgroup
    (U : ∀ v : FinitePlace F, Subgroup (PlaceGroupPoints F G (.inr v)))
    (S : Finset (FinitePlace F)) (g : AdelicGroupPoints F G) :
    g ∈ finiteIntegralSubgroup F G U S ↔ ∀ v ∉ S, atPlace F G (.inr v) g ∈ U v := by
  simp only [finiteIntegralSubgroup, Subgroup.mem_iInf, Subgroup.mem_comap, Subtype.forall,
    ContinuousMonoidHom.coe_toMonoidHom]
  rfl

/-- A family of open local subgroups containing the finite components of every adelic point
at almost every place gives an open subgroup when imposed at all finite places. -/
theorem isOpen_finiteIntegralSubgroup [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (U : ∀ v : FinitePlace F, Subgroup (PlaceGroupPoints F G (.inr v)))
    (hU : ∀ v, IsOpen (U v : Set (PlaceGroupPoints F G (.inr v))))
    (hcof : ∀ g : AdelicGroupPoints F G,
      ∀ᶠ v in cofinite, atPlace F G (.inr v) g ∈ U v) :
    IsOpen (finiteIntegralSubgroup F G U ∅ : Set (AdelicGroupPoints F G)) := by
  classical
  let : Countable (FinitePlace F) := finitePlace_countable F
  let C (S : Finset (FinitePlace F)) := finiteIntegralSubgroup F G U S
  have hClosed (S : Finset (FinitePlace F)) : IsClosed (C S : Set (AdelicGroupPoints F G)) := by
    have hEq : (C S : Set (AdelicGroupPoints F G)) =
        ⋂ v : {p // p ∉ S}, atPlace F G (.inr v.val) ⁻¹' (U v.val : Set _) := by
      ext g
      simp only [C, SetLike.mem_coe, mem_finiteIntegralSubgroup, Set.mem_iInter, Set.mem_preimage,
        Subtype.forall]
    rw [hEq]
    exact isClosed_iInter fun v =>
      (show IsClosed (U v.val : Set _) from (⟨U v.val, hU v.val⟩ :
        OpenSubgroup (PlaceGroupPoints F G (.inr v.val))).isClosed).preimage
        (atPlace F G (.inr v.val)).continuous
  have hCover : (⋃ S, (C S : Set (AdelicGroupPoints F G))) = univ := by
    apply Set.eq_univ_of_forall
    intro g
    let T : Set (FinitePlace F) := {v | atPlace F G (.inr v) g ∉ U v}
    have hT : T.Finite := by
      simpa only [Filter.eventually_cofinite, T, Set.mem_ofPred_eq] using hcof g
    refine mem_iUnion.mpr ⟨hT.toFinset, (mem_finiteIntegralSubgroup F G U _ g).mpr ?_⟩
    intro v hv
    by_contra h
    exact hv (hT.mem_toFinset.mpr h)
  obtain ⟨S, g, hg⟩ := nonempty_interior_of_iUnion_of_closed hClosed hCover
  have hOpen : IsOpen (C S : Set (AdelicGroupPoints F G)) :=
    (C S).isOpen_of_mem_nhds (mem_interior_iff_mem_nhds.mp hg)
  have hEq : (C ∅ : Set (AdelicGroupPoints F G)) =
      (C S : Set (AdelicGroupPoints F G)) ∩
        ⋂ v ∈ S, atPlace F G (.inr v) ⁻¹' (U v : Set _) := by
    ext g
    simp only [C, SetLike.mem_coe, mem_finiteIntegralSubgroup, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_preimage]
    exact ⟨fun h => ⟨fun v _ => h v (Finset.notMem_empty v),
      fun v _ => h v (Finset.notMem_empty v)⟩, fun ⟨h₁, h₂⟩ v _ =>
      if hv : v ∈ S then h₂ v hv else h₁ v hv⟩
  change IsOpen (C ∅ : Set (AdelicGroupPoints F G))
  rw [hEq]
  exact hOpen.inter (S.finite_toSet.isOpen_biInter fun v _ =>
    (hU v).preimage (atPlace F G (.inr v)).continuous)

end Langlands.Global.AdelicGroupPoints
