import Langlands.Endoscopy.Weighted.CoverCongruenceMass
import Langlands.Endoscopy.Weighted.CoverModelReduction
import Langlands.Endoscopy.Weighted.CoverResidueIsogeny

/-! # Compact product at a pair of integral tori -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj NNReal

namespace Langlands.Endoscopy.Weighted.RationalLie
open GroupScheme CentralProjection SimultaneousTransfer

universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))}
  {i : H ⟶ G} {M : LocalFieldIntegralModel F G} {N : LocalFieldIntegralModel F H}
  {U : Subgroup (rationalPoints G)}

attribute [local instance] actualDescentPointTop descentPointGroup
set_option maxHeartbeats 1700000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- An integral torus giving the specified subgroup on integral points,
with injective map on the rational points of the special fiber. -/
structure TorusLevel (M : LocalFieldIntegralModel F G) (U : Subgroup (rationalPoints G)) where
  T : GroupScheme (Spec (CommRingCat.of F))
  [aff : IsAffineHom T.X.hom]
  torus : IsTorus T
  model : LocalFieldIntegralModel F T
  reductive : IsReductive model.group
  t : T ⟶ G
  closed : IsClosedSubgroup t
  integral : model.Hom M t
  faithful : Function.Injective (rationalPoints.map integral.specialFibreMap)
  image : model.integralPoints.map (rationalPoints.map t) = U

attribute [instance] TorusLevel.aff

namespace TorusLevel
variable (B : TorusLevel M U)

theorem first_iff (x : B.model.integralSections) :
    rationalPoints.map B.t (B.model.integralPointMap x) ∈ M.congruenceSubgroup ↔
      B.model.integralPointMap x ∈ B.model.congruenceSubgroup := by
  rw [← B.integral.integralPointMap_naturality, ModelReduction.first_iff,
    ModelReduction.first_iff, B.integral.reduction_naturality]
  exact ⟨fun h => B.faithful (h.trans (map_one _).symm), fun h => by rw [h, map_one]⟩

theorem first_index :
    M.congruenceSubgroup.relIndex U = Nat.card (Lie.AffinePoints B.model.specialFibre 𝓀[F]) := by
  have he : M.congruenceSubgroup.comap (rationalPoints.map B.t) ⊓ B.model.integralPoints =
      B.model.congruenceSubgroup ⊓ B.model.integralPoints := by
    ext a
    by_cases ha : a ∈ B.model.integralPoints
    · obtain ⟨x, rfl⟩ := ha
      exact and_congr (B.first_iff x) Iff.rfl
    · simp only [Subgroup.mem_inf, ha, and_false]
  let : IsAdicComplete 𝓂[F] 𝒪[F] := by
    let : UniformSpace F := IsTopologicalAddGroup.rightUniformSpace F
    let : IsUniformAddGroup F := isUniformAddGroup_of_addCommGroup (G := F)
    infer_instance
  have := B.torus.smooth
  let R := ModelReduction.ofSmooth B.model B.reductive.smooth
  conv_lhs => rw [← B.image]
  rw [← Subgroup.relIndex_comap, ← Subgroup.inf_relIndex_right, he,
    Subgroup.inf_relIndex_right, ← R.first, ← R.integral]
  exact R.data.first_relIndex

end TorusLevel

namespace CoverReduction
variable [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

/-- A pair of torus levels with the special-fiber isogeny from the product
of the centre and the upper torus to the lower torus. -/
structure GoodTorusReduction (A : CoverReduction i M N) (U : Subgroup (rationalPoints G)) where
  lower : TorusLevel M U
  upper : TorusLevel N (U.comap (rationalPoints.map i))
  z₀ : A.O.specialFibre ⟶ lower.model.specialFibre
  i₀ : upper.model.specialFibre ⟶ lower.model.specialFibre
  central : IsCentral z₀
  isogeny : IsIsogeny (prodHom z₀ i₀ (central.commute_values _))

variable {A : CoverReduction i M N} (B : A.GoodTorusReduction U)
attribute [local instance] residueFinite

include B in
theorem GoodTorusReduction.indices :
    M.congruenceSubgroup.relIndex U =
      Nat.card (Lie.AffinePoints A.O.specialFibre 𝓀[F]) *
        N.congruenceSubgroup.relIndex (U.comap (rationalPoints.map i)) := by
  let hz : IsConnectedReductive A.O.specialFibre :=
    A.reductive.isConnectedReductive_baseChange (IntegralModel.residueBaseMap ↥𝒪[F])
  let hh : IsConnectedReductive B.upper.model.specialFibre :=
    B.upper.reductive.isConnectedReductive_baseChange (IntegralModel.residueBaseMap ↥𝒪[F])
  let := hz.smooth
  let := hz.connectedSpace
  let := hh.smooth
  let := hh.connectedSpace
  rw [B.lower.first_index, B.upper.first_index]
  exact residueCount _ (AlgebraicClosure 𝓀[F]) _ _ _
    (CoverProduct.residue _ B.z₀ B.i₀ B.central B.isogeny)

include B in
theorem GoodTorusReduction.ratio [LocallyOfFiniteType G.X.hom]
    (hu : A.O.integralPoints.map (rationalPoints.map A.z) ≤ U)
    (hc : IsCompact (U : Set (rationalPoints G))) :
    kernelIndexRatio (A.compactProduct hu) = 1 := by
  have ho : IsOpen (M.congruenceSubgroup : Set (rationalPoints G)) := by
    rw [← A.g.first]
    exact A.g.data.first.isOpen
  have hn : M.congruenceSubgroup.relIndex U ≠ 0 :=
    (Langlands.Haar.finiteIndex_subgroupOf_compact_open U M.congruenceSubgroup hc ho).index_ne_zero
  rw [A.compactProduct_congruence hu hc, ← Nat.cast_mul, ← B.indices]
  exact div_self (Nat.cast_ne_zero.mpr hn)

end CoverReduction
end Langlands.Endoscopy.Weighted.RationalLie
