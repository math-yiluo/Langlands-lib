import Langlands.Global.AdelicRelativeTruncationGammaTermConeFit

/-! # An open split cell for the relative cutoff -/

noncomputable section

open CategoryTheory AlgebraicGeometry Finset
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

namespace Langlands.GroupScheme.ArthurRelative

open RealTorusSpace Langlands.Analysis.ConeIntegral

variable {k : Type} [Field k] {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) {ν : cocharacterLattice T}
  (D : RelativeRootReflectionData i) (hν : IsGenericCocharacter i ν)
  {J K : Finset (characterLattice T)} (hJK : J ⊆ K)
  (hK : (K : Set (characterLattice T)) ⊆ simpleRelativeRoots i ν)

local notation "Roots" => characterLattice T
local notation "Edges" => (K \ J : Finset Roots)
local notation "X" => (Edges → ℝ)
local notation "v" => splitCoordinateVector hG hi ν D J K hK
local notation "pr" => levelProjection hG hi ν D (J : Set Roots)

/-- For each fixed base height, some displacement makes `Γ'` equal to one
on a nonempty open cell of the relative split coordinates. -/
def RelativeGammaOpenSplitCellStatement (Z : V T) : Prop :=
    ∃ (Y : V T) (U : Set X), IsOpen U ∧ U.Nonempty ∧
      ∀ x ∈ U, gammaPrime hG hi ν D J K (v x + Z) Y = 1

set_option maxHeartbeats 1300000 in
include hν hJK in
theorem exists_gammaPrime_eq_one_on_open_splitCell (Z : V T) :
    RelativeGammaOpenSplitCellStatement hG hi D (J := J) hK Z := by
  let a := coneRootForm hG hi ν D J K hK
  let r := mixedEquiv (mixed_bijective hG hi D hν hJK hK) Finset.univ
  let c (α : Edges) := 1 - eval T α.val (pr Z)
  let x₀ := r.symm c
  let b : X := fun _ => 1
  let Y := v x₀ + Z + v b
  let f (α : Edges) (x : X) := eval T α.val (pr (v x + Z))
  let g (α : Edges) (x : X) := weight hG hi ν D (K : Set Roots) α.val (v x + Z - Y)
  let U : Set X := (⋂ α, {x | 0 < f α x}) ∩ ⋂ α, {x | g α x < 0}
  have hfc (α : Edges) : Continuous (f α) := by
    change Continuous (fun x => eval T α.val (pr (v x + Z)))
    simp only [map_add]
    exact (((eval T α.val).comp pr).comp v).continuous_of_finiteDimensional.add continuous_const
  have hgc (α : Edges) : Continuous (g α) := by
    change Continuous (fun x => weight hG hi ν D (K : Set Roots) α.val (v x + Z - Y))
    simp only [map_sub, map_add]
    exact (((weight hG hi ν D (K : Set Roots) α.val).comp v).continuous_of_finiteDimensional.add
      continuous_const).sub continuous_const
  have hx₀ (α : Edges) : a α x₀ = 1 - eval T α.val (pr Z) := by
    have h := congrFun (r.apply_symm_apply c) α
    change mixed a (coneWeightForm J K) Finset.univ x₀ α = c α at h
    simpa only [mixed_apply, Finset.mem_univ, ite_true, c] using h
  have hf (α : Edges) : f α x₀ = 1 := by
    have hJ : (J : Set Roots) ⊆ simpleRelativeRoots i ν := (Finset.coe_subset.mpr hJK).trans hK
    change eval T α.val (pr (v x₀ + Z)) = 1
    rw [map_add, levelProjection_eq_self hG hi D hν hJ
      (splitCoordinateVector_mem_rootAnnihilator hG hi D hν hJK hK x₀), map_add]
    change a α x₀ + eval T α.val (pr Z) = 1
    rw [hx₀, sub_add_cancel]
  have hg (α : Edges) : g α x₀ = -1 := by
    have he : v x₀ + Z - Y = -(v b) := by dsimp only [Y]; abel
    change weight hG hi ν D (K : Set Roots) α.val (v x₀ + Z - Y) = -1
    rw [he, map_neg, weight_splitCoordinateVector hG hi D hν hJK hK]
  have hU : IsOpen U := (isOpen_iInter_of_finite fun α => isOpen_lt continuous_const (hfc α)).inter
    (isOpen_iInter_of_finite fun α => isOpen_lt (hgc α) continuous_const)
  have hne : U.Nonempty := ⟨x₀, by simp only [U, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
    hf, hg, zero_lt_one, neg_lt_zero, implies_true, and_self]⟩
  refine ⟨Y, U, hU, hne, fun x hx => ?_⟩
  have hr (α : Edges) : 0 < f α x := (Set.mem_iInter.mp hx.1) α
  have hw (α : Edges) : g α x < 0 := (Set.mem_iInter.mp hx.2) α
  rw [gammaPrime_eq_prod hG hi D hJK hK]
  refine Finset.prod_eq_one fun α ha => ?_
  let j : Edges := ⟨α, ha⟩
  change ((if 0 < f j x then 1 else 0) - (if 0 < g j x then 1 else 0) : ℤ) = 1
  rw [ite_eq_left (hr j), ite_eq_right (not_lt_of_ge (hw j).le), sub_zero]

end Langlands.GroupScheme.ArthurRelative
