import Langlands.Representation.Archimedean.CoverRefinementSubgroups
import Langlands.Representation.RealReductive.MinimalRefinementParameter

/-! # Restriction of normalized sections to the lifted Levi -/

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Langlands.LinearLieGroup

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P S : ParabolicPair R}
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)
  (h : P.IsMinimalRefinement S)

local notation "T" => zeroLeviRefinement h
local notation "q" => subgroupCover p P.zeroLeviSubgroup

omit [TopologicalSpace E] [IsTopologicalGroup E] in
/-- The compact inducing group of the Levi minimal pair, viewed in the ambient refinement. -/
def coverMRefinementInclusion : (T).coverM q →* S.coverM p where
  toFun m := ⟨m.val.val, by
    rw [← P.map_zeroLeviRefinement_coverM p h]
    exact ⟨m.val, m.property, rfl⟩⟩
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  (τ : S.coverM p →* (W →L[ℂ] W))

/-- Restriction to a translate of the lifted Levi sends a normalized section of the
ambient refinement to a normalized section for the minimal pair on the Levi. -/
def restrictRefinedSectionToLevi (hp : IsFiniteCentralCover p)
    (η : (T).ComplexDual) (ν : P.ComplexDual) (g : E) :
    S.inducedSmooth p τ (refinementParameter h η ν) →ₗ[ℂ]
      (T).inducedSmooth q (τ.comp (coverMRefinementInclusion p h)) η where
  toFun F := ⟨fun l => F.val (g * (l : E)), by
    refine ⟨?_, ?_⟩
    · obtain ⟨D, hD₀, hDc, hDd⟩ := F.property.1
      refine ⟨fun w l => D (w.map P.zeroLeviLieInclusion) (g * (l : E)), ?_, ?_, ?_⟩
      · simp only [List.map_nil, hD₀]
      · exact fun w => (hDc _).comp (continuous_const.mul continuous_subtype_val)
      · intro X w l
        simpa only [List.map_cons, Subgroup.coe_mul, ← mul_assoc,
          P.coe_zeroLevi_coverOneParameter p hp] using
          hDd (P.zeroLeviLieInclusion X) (w.map P.zeroLeviLieInclusion) (g * (l : E))
    · intro l m X n
      let m' := coverMRefinementInclusion p h m
      let X' : S.splitPart := ⟨X, X.property.1⟩
      let n' : S.coverN p := ⟨n.val.val,
        P.map_coverN_zeroLeviRefinement_le p hp h ⟨n.val, n.property, rfl⟩⟩
      have hF := F.property.2 (g * (l : E)) m' X' n'
      rw [show refinementParameter h η ν X' + (S.rho X' : ℂ) =
        η X + ((T).rho X : ℂ) from refinementParameter_add_rho_levi h η ν X] at hF
      change F.val (g * ((l * m.val * (T).coverA q X * n.val : P.coverM p) : E)) = _
      simp only [Subgroup.coe_mul, ← mul_assoc, MonoidHom.comp_apply, map_inv]
      have hA : ((T).coverA q X).val = S.coverA p X' :=
        P.coe_coverA_zeroLeviRefinement p hp h X
      rw [hA]
      exact hF⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

end Langlands.RealReductive.ParabolicPair
