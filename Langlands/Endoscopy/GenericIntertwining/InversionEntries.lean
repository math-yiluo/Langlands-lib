import Langlands.Endoscopy.GenericIntertwining.SpecialIntegral
import Langlands.GroupScheme.Dynamic.NormalizedLimits
import Langlands.GroupScheme.Reductive.SteinbergBigCellGeometry

/-! # Homogeneous coordinates for arbitrary rational inversion subgroups -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Endoscopy.GenericIntertwining

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

namespace IntegralChart

open IntegralModel

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffine G.X.left]

local notation "U" χ:max => subgroupFunctorPoints (Dynamic.unipotent χ)
local notation "P" χ:max => subgroupFunctorPoints (Dynamic.parabolic χ)

/-- When the second centralizer lies in the first, intersecting the first radical
with the second parabolic already cuts out the intersection with its radical. -/
def intersection (χ ψ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)
    (hZ : Dynamic.centralizer ψ ≤ Dynamic.centralizer χ) :
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology k G.X
    (U χ).subgroupOf (P ψ) ≃ₜ* (U ψ).subgroupOf (U χ) :=
  letI : TopologicalSpace (rationalPoints G) := rationalPointTopology k G.X
  { toFun x := ⟨⟨x.val.val, x.property⟩,
      Dynamic.mem_unipotent_of_mem_unipotent_of_mem_parabolic χ ψ hZ x.property x.val.property⟩
    invFun y := ⟨⟨y.val.val, Dynamic.unipotent_le_parabolic ψ _ y.property⟩, y.val.property⟩
    left_inv _ := rfl
    right_inv _ := rfl
    map_mul' _ _ := rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

/-- The smooth parabolic model yields a chart for the intersection without
requiring a choice of integral root subgroups. -/
theorem nonempty_intersection (M : IntegralModel ↥𝒪[k] k G) [Smooth M.group.X.hom]
    (χ ψ : (Gm (Spec (CommRingCat.of ↥𝒪[k]))).toGrp ⟶ M.group)
    (h : SubgroupFunctor.range χ ≤ Dynamic.centralizer ψ)
    (hZ : Dynamic.centralizer (M.genericCocharacter ψ) ≤
      Dynamic.centralizer (M.genericCocharacter χ)) :
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology k G.X
    Nonempty (IntegralChart k ((U (M.genericCocharacter ψ)).subgroupOf (U (M.genericCocharacter χ)))
      {x | (x.val : rationalPoints G) ∈ M.integralPoints}) := by
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology k G.X
  have : IsAffine M.group.X.left := isAffine_of_isAffineHom M.group.X.hom
  let p := Dynamic.Affine.parabolicHom (M.genericCocharacter ψ)
  have hc := Dynamic.Affine.isClosedSubgroup_parabolicHom (M.genericCocharacter ψ)
  have hr := M.range_parabolicHom_genericCocharacter ψ
  let L := DynamicParabolic.model M ψ p hc hr
  let j := DynamicParabolic.inclusion M ψ p hc hr
  have : Smooth L.group.X.hom := DynamicParabolic.smooth_model M ψ p hc hr
  have hp := Dynamic.Affine.isRepresentedBy_parabolicHom ψ
  have hP := h.trans (Dynamic.centralizer_le_parabolic ψ)
  let χ' : (Gm (Spec (CommRingCat.of ↥𝒪[k]))).toGrp ⟶ L.group := hp.factorHom χ hP
  have he : χ' ≫ j.hom = χ := hp.factorHom_comp χ hP
  have ht := nonempty_closed M _ (Dynamic.Affine.isRepresentedBy_parabolicHom _) hc L j
    (DynamicParabolic.closedImmersion_inclusion M ψ p hc hr) χ'
  rw [he] at ht
  obtain ⟨q⟩ := ht
  exact ⟨q.transport (intersection _ _ hZ) fun _ => Iff.rfl⟩

end IntegralChart

namespace RationalWeyl

open ClassicalTable HarmonicAnalysis
open Plancherel.DynamicOppositeStandardIntertwining Plancherel.DynamicCommonLeviComposition

attribute [local instance]
  dynamicOppositeStandardIntertwiningIsAffine
  dynamicOppositeStandardIntertwiningTopologicalSpace
  dynamicOppositeStandardIntertwiningT2Space
  dynamicOppositeStandardIntertwiningIsTopologicalGroup
  dynamicOppositeStandardIntertwiningT2Space2
  dynamicOppositeStandardIntertwiningLocallyCompactSpace
  dynamicOppositeStandardIntertwiningNonarchimedeanGroup

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

local notation "Γ" => RationalPoint k G.X
open Plancherel.StandardIntertwining.CommonLeviSplitting

variable {S : CommGroupScheme (Spec (CommRingCat.of k))} {i : S.toGrp ⟶ G}
    {χ ψ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G}


/-- The level of an arbitrary lifted operator in its target radical. -/
abbrev inversionLevel (a : Lift (datum χ) (datum ψ)) (K : OpenSubgroup Γ) : Set (complement a) :=
  {x | ((x : (datum ψ).N) : Γ) ∈ K}

namespace CompactModel.IntegralLift

variable {C : CompactModel i} (T : C.IntegralLift) (a : Lift (datum χ) (datum ψ))

omit [LocallyOfFiniteType G.X.hom] in
/-- A common integral model realizes the actual intersection for any lift with
both the transported source and the target on the prescribed torus. -/
theorem nonempty_inversion (hχ : OnTorus i (moved χ a.rep)) (hψ : OnTorus i ψ)
    (T : C.IntegralLift) : Nonempty (IntegralChart k (complement a) (inversionLevel a C.K)) := by
  have : Smooth T.M.group.X.hom := T.smooth
  obtain ⟨s, hs⟩ := T.extendsOn _ hχ
  obtain ⟨t, ht⟩ := T.extendsOn _ hψ
  have hs' : T.M.genericCocharacter (Dynamic.oppositeCocharacter s ≫ T.inclusion) =
      Dynamic.oppositeCocharacter (moved χ a.rep) := by
    rw [show Dynamic.oppositeCocharacter s ≫ T.inclusion =
      Dynamic.oppositeCocharacter (s ≫ T.inclusion) from Category.assoc _ _ _,
      T.M.genericCocharacter_opposite, hs]
  have hZ : Dynamic.centralizer (T.M.genericCocharacter (Dynamic.oppositeCocharacter s ≫ T.inclusion)) ≤
      Dynamic.centralizer (T.M.genericCocharacter (t ≫ T.inclusion)) := by
    rw [hs', ht, Dynamic.centralizer_oppositeCocharacter]
    exact (centralizer_eq C.level a hχ hψ).le
  have h := IntegralChart.nonempty_intersection T.M _ _
    (Dynamic.range_comp_le_centralizer_comp T.inclusion t (Dynamic.oppositeCocharacter s)) hZ
  rw [hs', ht] at h
  obtain ⟨q⟩ := h
  have he : inversionLevel a C.K = {x : complement a | x.val.val ∈ T.M.integralPoints} :=
    Set.ext fun x => T.level _ hψ x.val.val x.val.property
  rw [he]
  exact ⟨q⟩

/-- Choose the polynomial chart for this representative. -/
def inversion (T : C.IntegralLift) (a : Lift (datum χ) (datum ψ))
    (hχ : OnTorus i (moved χ a.rep)) (hψ : OnTorus i ψ) :
    IntegralChart k (complement a) (inversionLevel a C.K) :=
  Classical.choice (nonempty_inversion a hχ hψ T)

variable [MeasurableSpace k] [BorelSpace k] {m : ℕ}

/-- Reindex by any root set with the correct total count. -/
def entries (T : C.IntegralLift) (a : Lift (datum χ) (datum ψ))
    (hχ : OnTorus i (moved χ a.rep)) (hψ : OnTorus i ψ)
    (μ₀ : AdditiveHaarMeasure k) (n : Root m → ℕ) (I : Finset (Root m))
    (hn : ∑ r ∈ I, n r = (T.inversion a hχ hψ).n) : EntryChart (RootEntries.integral μ₀ n) I a C.K := by
  let E := RootEntries.integral μ₀ n
  let q := T.inversion a hχ hψ
  have hc : Fintype.card (E.Slot I) = Fintype.card (Fin q.n) := by
    rw [Fintype.card_sigma, Fintype.card_fin]
    simp only [Fintype.card_fin]
    rw [Finset.sum_coe_sort (f := fun r => E.count r)]
    exact hn
  let σ := Fintype.equivOfCardEq hc
  exact ⟨q.triangular E I σ, q.triangular_level E I σ (fun _ => RootEntries.integer_set)⟩

end CompactModel.IntegralLift
end RationalWeyl
end Langlands.Endoscopy.GenericIntertwining
