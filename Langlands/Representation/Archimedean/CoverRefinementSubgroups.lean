import Langlands.Representation.Archimedean.CoverLeviRestriction
import Langlands.Representation.RealReductive.MinimalParabolicRhoPositive

/-! # The lifted split and unipotent groups in a minimal refinement -/

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Langlands.LinearLieGroup

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R) {S : ParabolicPair R}
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)

/-- The Lie algebra inclusion of the zero Levi. -/
def zeroLeviLieInclusion : P.zeroLevi.lieAlgebra →ₗ[ℝ] R.lieAlgebra where
  toFun X := ⟨X, (P.mem_zeroLevi_lieAlgebra.mp X.property).choose⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

private theorem coe_zeroLevi_exp (X : P.zeroLevi.lieAlgebra) :
    (P.zeroLevi.exp X : G) = R.exp (P.zeroLeviLieInclusion X) := by
  apply R.toUnits_injective
  rw [← P.zeroLevi_toUnits_apply, P.zeroLevi.toUnits_exp, R.toUnits_exp]
  rfl

/-- The exponential lift on the Levi agrees under inclusion with the lift on the ambient group. -/
theorem coe_zeroLevi_coverExp (hp : IsFiniteCentralCover p) (X : P.zeroLevi.lieAlgebra) :
    ((P.zeroLevi.coverExp (subgroupCover p P.zeroLeviSubgroup) X : P.coverM p) : E) =
      R.coverExp p (P.zeroLeviLieInclusion X) := by
  let q := subgroupCover p P.zeroLeviSubgroup
  have hq := hp.subgroupCover P.zeroLeviSubgroup
  let f : C(P.zeroLevi.lieAlgebra, E) := ⟨fun Y => ((P.zeroLevi.coverExp q Y : P.coverM p) : E),
    continuous_subtype_val.comp (P.zeroLevi.continuous_coverExp q hq)⟩
  let g : C(P.zeroLevi.lieAlgebra, E) := ⟨fun Y => R.coverExp p (P.zeroLeviLieInclusion Y),
    (R.continuous_coverExp p hp).comp (P.zeroLeviLieInclusion.continuous_of_finiteDimensional)⟩
  let base : C(P.zeroLevi.lieAlgebra, G) := ⟨fun Y => (P.zeroLevi.exp Y : G),
    continuous_subtype_val.comp P.zeroLevi.continuous_exp⟩
  have hf₀ : f 0 = 1 := congrArg Subtype.val (P.zeroLevi.coverExp_zero q hq)
  have hg₀ : g 0 = 1 := by
    change R.coverExp p (P.zeroLeviLieInclusion 0) = 1
    rw [map_zero, R.coverExp_zero p hp]
  have hf (Y : P.zeroLevi.lieAlgebra) : p (f Y) = base Y :=
    congrArg Subtype.val (P.zeroLevi.project_coverExp q hq Y)
  have hg (Y : P.zeroLevi.lieAlgebra) : p (g Y) = base Y :=
    (R.project_coverExp p hp _).trans (P.coe_zeroLevi_exp Y).symm
  have hl := hp.isCoveringMap.existsUnique_continuousMap_lifts base 0 1
    (by change p 1 = (P.zeroLevi.exp 0 : G); rw [map_one, P.zeroLevi.exp_zero]; rfl)
  exact congrArg (fun F : C(P.zeroLevi.lieAlgebra, E) => F X)
    (hl.unique ⟨hf₀, funext hf⟩ ⟨hg₀, funext hg⟩)

theorem coe_zeroLevi_coverOneParameter (hp : IsFiniteCentralCover p)
    (X : P.zeroLevi.lieAlgebra) (t : ℝ) :
    ((P.zeroLevi.coverOneParameter (subgroupCover p P.zeroLeviSubgroup)
      X (Multiplicative.ofAdd t) : P.coverM p) : E) =
      R.coverOneParameter p (P.zeroLeviLieInclusion X) (Multiplicative.ofAdd t) := by
  rw [P.zeroLevi.coverOneParameter_apply _ (hp.subgroupCover _),
    R.coverOneParameter_apply p hp]
  rw [← P.zeroLeviLieInclusion.map_smul t X]
  exact P.coe_zeroLevi_coverExp p hp (t • X)

variable {P}

theorem nilradical_zeroLeviRefinement_le (h : P.IsMinimalRefinement S) :
    (zeroLeviRefinement h).nilradical ≤ S.nilradical := by
  let T := zeroLeviRefinement h
  refine iSup_le fun α => iSup_le fun hα Y hY => S.contractLie_le_nilradical ?_
  obtain ⟨hYM, hweight⟩ := T.mem_rootSpace.mp hY
  obtain ⟨hYR, hY⟩ := P.mem_zeroLevi_lieAlgebra.mp hYM
  refine ⟨hYR, mem_contractionSpace_expUnit_of_sub_eq_smul ?_ hα.2⟩
  have he := ((P.mem_zeroLeviLieAlgebra _).mp hY _ (P.splitProj_mem S.regular)).1
  have hw := hweight T.regularElement
  change (S.regular - P.splitProj S.regular) * Y - Y * (S.regular - P.splitProj S.regular) = _ at hw
  rw [sub_mul, mul_sub, he] at hw
  have hcancel : S.regular * Y - P.splitProj S.regular * Y -
      (Y * S.regular - P.splitProj S.regular * Y) = S.regular * Y - Y * S.regular := by
    abel
  rwa [hcancel] at hw

omit [IsTopologicalGroup E] in
theorem coverA_refinement (h : P.IsMinimalRefinement S) (X : P.splitPart) :
    P.coverA p X = S.coverA p ⟨X, h.2.1 X.property⟩ := rfl

theorem coe_coverA_zeroLeviRefinement (hp : IsFiniteCentralCover p) (h : P.IsMinimalRefinement S)
    (X : (zeroLeviRefinement h).splitPart) :
    (((zeroLeviRefinement h).coverA
      (subgroupCover p P.zeroLeviSubgroup) X : P.coverM p) : E) =
      S.coverA p ⟨X, X.property.1⟩ :=
  P.coe_zeroLevi_coverExp p hp _

omit [IsTopologicalGroup E] in
theorem coverN_le_of_minimalRefinement (h : P.IsMinimalRefinement S) : P.coverN p ≤ S.coverN p :=
  Subgroup.closure_mono (fun _ ⟨Y, hY, he⟩ => ⟨Y, h.2.2 hY, he⟩)

theorem map_coverN_zeroLeviRefinement_le (hp : IsFiniteCentralCover p) (h : P.IsMinimalRefinement S) :
    ((zeroLeviRefinement h).coverN (subgroupCover p P.zeroLeviSubgroup)).map
      (P.coverM p).subtype ≤ S.coverN p := by
  refine Subgroup.map_le_iff_le_comap.mpr ((Subgroup.closure_le _).mpr ?_)
  rintro _ ⟨Y, hY, rfl⟩
  apply Subgroup.subset_closure
  exact ⟨P.zeroLeviLieInclusion Y, nilradical_zeroLeviRefinement_le h hY,
    P.coe_zeroLevi_coverExp p hp Y⟩

end Langlands.RealReductive.ParabolicPair
