import Langlands.Geometry.Building.TameDescent.FiniteGroupBuildingExistenceReductionStatement
import Langlands.Geometry.Building.TameDescent.FixedPointApartmentGluing
import Langlands.Geometry.Building.IntegerValuationBoundedBuildingOrbits
import Langlands.Geometry.Building.IntegerValuationVertexBoundedOvergroups
import Langlands.Geometry.Building.IntegerValuationBuildingMetricReduction
import Langlands.Geometry.Building.UnramifiedVertexMaximalBoundedProof
import Langlands.Geometry.Building.UnramifiedRetractionDistanceProof
import Langlands.Geometry.Metric.KPBoundedSetStabilizerProof
import Langlands.Geometry.Metric.KPCompleteNPCGeodesicProof
import Langlands.BruhatTits.RationalPoints.BoundedSetOperations
import Langlands.Geometry.Building.Admissible.StabilizerTorusProof

/-!
# Proof of the reduction of the existence of the fixed-point map

`finiteGroupBuildingExistenceReduction` proves `FiniteGroupBuildingExistenceReductionStatement`.
The fixed apartment supplied by `ThetaFixedApartmentStatement` is a chart satisfying
`MaximalUnramified.IsFixedApartmentChart` once its vertices are shown to be fixed by the
images of their one-stabilizers and its translates are shown to cover the `Θ`-fixed points.
Fixed points of bounded subgroups commuting with `Θ` give the first property, using that the
normalizer part of the one-stabilizer of a vertex fixes no other apartment point.
`ThetaFixedPointTorusStatement` gives the second.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Geometry.Building

namespace IntegerValuationBuildingData

variable {k : Type u} [Field k] [ValuativeRel k]
    {v : Valuation k (WithZero (Multiplicative ℤ))} [v.Compatible]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (B : IntegerValuationBuildingData v G)

private instance existenceReductionAffine : IsAffine G.X.left :=
  isAffine_of_isAffineHom G.X.hom

omit [ValuativeRel k] [v.Compatible] in
/-- An apartment point fixed by every normalizer element of the one-stabilizer of a vertex is
that vertex. The normalizer elements of the sharp fixer of the vertex include the affine
reflections in the walls through it. -/
theorem eq_of_isVertex_of_normalizer_fixed {x z : B.Apartment}
    (hx : AffineRootSystem.IsVertex B.affineRoots x)
    (hz : ∀ n : normalizerPoints B.i,
      (n : rationalPoints G) ∈ B.oneStabilizer (B.apartmentMap x) → n • z = z) :
    z = x := by
  apply AffineRootSystem.eq_of_isVertex_of_vanishingRoots_torsor
    (B.isLocallyFiniteReflectionArrangement_of_hasOppositeFactorPairs
      B.hasOppositeFactorPairs) hx
  intro ψ hψ
  obtain ⟨w, hw⟩ := B.exists_isCoroot_affineRoots hψ.1
  obtain ⟨m, hm, hme⟩ := B.exists_sharpFixer_normalizer_eq_affineReflection hψ.1
    (Ω := {x}) (fun y hy => by simpa only [Set.mem_singleton_iff.mp hy] using hψ.2) hw
  have hmz := hz m (B.sharpFixer_le_oneStabilizer x hm)
  change B.apartment.normalizerAffineEquiv m z = z at hmz
  rw [hme] at hmz
  have hval := congrArg ψ hmz
  rw [AffineRootSystem.apply_affineReflection] at hval
  linarith

end IntegerValuationBuildingData

namespace MaximalUnramified

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]
  {BH : BuildingData F H} {Θ : Type u} [Group Θ]
  {θ : Θ →* Aut H} {ρ : Θ →* Equiv.Perm BH.ReducedBuilding}

/-- A bounded subgroup of `H(K)` whose elements commute with the action of a finite group `Θ`
on the building has a fixed point that is also fixed by `Θ`: the circumcentre of the finite
`Θ`-orbit of a fixed point of the subgroup, for a complete nonpositively curved metric. -/
theorem IsThetaBuildingAction.exists_fixed_of_isAlgebraicallyBounded [Finite Θ]
    (hρ : IsThetaBuildingAction F θ BH ρ) (X : Subgroup (rationalPoints H))
    (hX : letI := ValuativeRel.ofValuation (fixedFieldValued F).v
      IsAlgebraicallyBounded (inertiaFixedField F) H.X (X : Set (rationalPoints H)))
    (hcomm : ∀ g ∈ X, ∀ (t : Θ) (y : BH.ReducedBuilding), ρ t (g • y) = g • ρ t y) :
    ∃ y : BH.ReducedBuilding, (∀ g ∈ X, g • y = y) ∧ ∀ t : Θ, ρ t y = y := by
  let := ValuativeRel.ofValuation (fixedFieldValued F).v
  let : (valuation F).Compatible := valuation_compatible F
  obtain ⟨d, hsmul, hapt, hret⟩ := retractionDistance F H BH
  obtain ⟨m, hd, hc, hNPC, hi⟩ :=
    IntegerValuationBuildingData.exists_metric_of_retractionDistance (commonApartments F H BH)
      hsmul hapt hret
  have hgeo := Metric.KP.completeNPCGeodesic BH.ReducedBuilding hNPC
  have hiso : ∀ t : Θ, Isometry (ρ t) :=
    hρ.isometry (fun a b => (hd _ _).trans (hapt a b))
  obtain ⟨x₀⟩ := (inferInstance : Nonempty BH.Apartment)
  have hP : IsAlgebraicallyBounded (inertiaFixedField F) H.X
      (BH.sharpFixer {x₀} : Set (rationalPoints H)) :=
    ((oneStabilizerBounded_of_centralizer_of_zeroRootFiltration centralizerNormOneBounded
      zeroRootFiltrationBounded) F H BH (BH.apartmentMap x₀)).mono
      (BH.sharpFixer_le_oneStabilizer x₀)
  obtain ⟨y₀, hy₀⟩ :=
    BH.exists_fixed_of_commonApartments hNPC (commonApartments F H BH) x₀ hP X hX
  let M : Set BH.ReducedBuilding := Set.range fun t : Θ => ρ t y₀
  have hM : M.Nonempty := ⟨_, 1, rfl⟩
  have hMb : Bornology.IsBounded M := (Set.finite_range _).isBounded
  obtain ⟨b, hb⟩ :=
    Metric.KP.boundedSetStabilizerFixedPoint BH.ReducedBuilding hNPC hgeo M hM hMb
  refine ⟨b, fun g hg => hb (IsometryEquiv.constSMul g) ?_, fun t => hb ⟨ρ t, hiso t⟩ ?_⟩
  · ext z
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      refine ⟨t, ?_⟩
      change ρ t y₀ = g • ρ t y₀
      rw [← hcomm g hg, hy₀ g hg]
    · rintro ⟨t, rfl⟩
      refine ⟨ρ t y₀, ⟨t, rfl⟩, ?_⟩
      change g • ρ t y₀ = ρ t y₀
      rw [← hcomm g hg, hy₀ g hg]
  · ext z
    constructor
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
      exact ⟨t * s, by simp only [map_mul, Equiv.Perm.coe_mul, Function.comp_apply]; rfl⟩
    · rintro ⟨s, rfl⟩
      refine ⟨ρ (t⁻¹ * s) y₀, ⟨t⁻¹ * s, rfl⟩, ?_⟩
      change ρ t (ρ (t⁻¹ * s) y₀) = ρ s y₀
      rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel_left]

end MaximalUnramified

open MaximalUnramified in
/-- Proof of `FiniteGroupBuildingExistenceReductionStatement`. -/
theorem finiteGroupBuildingExistenceReduction :
    FiniteGroupBuildingExistenceReductionStatement.{u} := by
  intro P1 P2 F _ _ _ _ H _ hH Θ _ _ hp θ C c hc G _ j hj hG hcent BH BG ρ hρ
  obtain ⟨h, f, a, htor, hlin, hinj, hnorm, hfixed, hexact⟩ :=
    P1 F H hH Θ hp θ C c hc G j hj hG hcent BH BG ρ hρ
  have hinj' : Function.Injective fun x => BH.translatedApartmentMap h (a x) :=
    (BH.translatedApartmentMap_injective (BH.apartment.apartmentMap_injective
      BH.isConnectedReductive BH.isMaximalSplitTorus) h).comp hinj
  have hcompS (s : rationalPoints BG.S.toGrp) :
      rationalPoints.map (BG.i ≫ j ≫ c) s =
        rationalPoints.map (j ≫ c) (rationalPoints.map BG.i s) := by
    simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
  refine IsFixedApartmentChart.exists_fixedPointEmbedding hρ hc
    (⟨htor, hlin, hinj, hnorm, ?_, hfixed, ?_⟩ : IsFixedApartmentChart BG BH (j ≫ c) ρ h f a)
  · intro x hx g hg
    let := ValuativeRel.ofValuation (fixedFieldValued F).v
    let : (valuation F).Compatible := valuation_compatible F
    let X : Subgroup (rationalPoints H) :=
      (BG.oneStabilizer (BG.apartmentMap x)).map (rationalPoints.map (j ≫ c))
    have hXb : IsAlgebraicallyBounded (inertiaFixedField F) H.X (X : Set (rationalPoints H)) := by
      rw [Subgroup.coe_map]
      exact IsAlgebraicallyBounded.image_rationalPointsMap (j ≫ c)
        ((oneStabilizerBounded_of_centralizer_of_zeroRootFiltration centralizerNormOneBounded
          zeroRootFiltrationBounded) F G BG (BG.apartmentMap x))
    have hcomm : ∀ g ∈ X, ∀ (t : Θ) (y : BH.ReducedBuilding), ρ t (g • y) = g • ρ t y := by
      rintro _ ⟨g, -, rfl⟩ t y
      exact hρ.map_smul_of_fixedPointRepresentation hc j t g y
    obtain ⟨y, hyX, hyΘ⟩ := hρ.exists_fixed_of_isAlgebraicallyBounded X hXb hcomm
    have hyS : ∀ s ∈ characterValuationKernel (MaximalUnramified.valuation F) BG.S.toGrp,
        rationalPoints.map (BG.i ≫ j ≫ c) s • y = y := by
      intro s hs
      rw [hcompS]
      exact hyX _ ⟨_, BG.map_mem_oneStabilizer_of_splitTorusUnit x hs, rfl⟩
    obtain ⟨x', hx'⟩ := hexact y hyΘ hyS
    have hxx : x' = x := by
      apply BG.eq_of_isVertex_of_normalizer_fixed hx
      intro n hn
      apply hinj'
      change BH.translatedApartmentMap h (a (n • x')) = BH.translatedApartmentMap h (a x')
      rw [hnorm, hx']
      exact hyX _ ⟨_, hn, rfl⟩
    subst hxx
    rw [hx']
    exact hyX _ ⟨g, hg, rfl⟩
  · intro y hy
    obtain ⟨g, hg⟩ :=
      P2 F H hH Θ hp θ C c hc G j hj hG BH ρ hρ BG.S BG.i BG.isMaximalSplitTorus y hy
    have hy'Θ : ∀ t : Θ, ρ t (rationalPoints.map (j ≫ c) g⁻¹ • y) =
        rationalPoints.map (j ≫ c) g⁻¹ • y := fun t => by
      rw [hρ.map_smul_of_fixedPointRepresentation hc j, hy]
    specialize hexact (rationalPoints.map (j ≫ c) g⁻¹ • y) hy'Θ
    obtain ⟨x, hx⟩ := hexact fun s hs => by
      rw [hcompS, ← mul_smul]
      conv_rhs => rw [← hg s hs, ← mul_smul]
      congr 1
      rw [← map_mul, ← map_mul]
      congr 1
      group
    refine ⟨g, x, ?_⟩
    rw [hx, ← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]

end Langlands.Geometry.Building
