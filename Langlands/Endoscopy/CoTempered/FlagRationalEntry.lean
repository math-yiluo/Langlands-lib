import Langlands.Endoscopy.CoTempered.FlagCone
import Langlands.Endoscopy.CoTempered.FlagDirectEntry
import Langlands.Endoscopy.CoTempered.FlagPath

/-! # Unnormalized entries for rational parabolics on one Levi -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
open GenericIntertwining Plancherel Aubert.General Induction Plancherel.StandardIntertwining

universe u
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean
  rationalInducedT2 rationalInducedNonarchimedean

universe v
open FlagLiftProducts
attribute [local instance] domainMeasurable domainBorel pairMeasurable
local notation "pts(" j ")" => (SubgroupFunctor.range j).rationalPoints

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {M P : GroupScheme (Spec (CommRingCat.of F))}
  {p : P ⟶ G} {l : M ⟶ P} {a : A.toGrp ⟶ M} {j : M ⟶ G}
  {b : ℕ+} {k : ℕ}

namespace FlagCompact

/-- A rational model of a point parabolic with the specified Levi embedding
and split component. Both the parabolic and its radical are identified. -/
def Presented (a : A.toGrp ⟶ M) (j : M ⟶ G) (Q : LeviParabolic pts(j)) : Prop :=
  ∃ (P : GroupScheme (Spec (CommRingCat.of F))) (p : P ⟶ G) (l : M ⟶ P)
    (r : ParabolicRootPresentation p l a), l ≫ p = j ∧ Q.P = pts(p) ∧
      Q.N = pts(r.radicalHom ≫ p)

theorem Presented.cover {Q : LeviParabolic pts(j)} (h : Presented a j Q) : CoveredPair Q Q := by
  obtain ⟨_,_,_,r,_,_,hN⟩ := h
  have hc := radical_cover r r.leviSubgroup_isGeometricUnipotentRadical_radicalHom hN
  exact ⟨hc,hc⟩

variable (C : FlagCompact G)

theorem Presented.geometry {Q : LeviParabolic pts(j)} (h : Presented a j Q) :
    IsClosed (Q.P : Set (rationalPoints G)) ∧ Continuous Q.split.projection ∧
    ∀ g : rationalPoints G, ∃ x : Q.P, ∃ k : C.K,
      g = (x : rationalPoints G) * (k : rationalPoints G) := by
  obtain ⟨P,p,l,r,hj,hP,hN⟩ := h
  subst j
  rcases Q with ⟨Y,Z,d,c⟩
  change Y = _ at hP
  change Z = _ at hN
  subst Y Z
  exact ⟨parabolic_closed r,projection r r.leviSubgroup_isGeometricUnipotentRadical_radicalHom,
    iwasawa r C⟩

variable [IsAffine M.X.left] (r : ParabolicRootPresentation p l a)
  (hG : IsConnectedReductive G) (δ : Index b k → rationalCharacters M)
  (axis : Index b k → cocharacterLattice A) (m : Index b k → ℤ)
  (nz : ∀ i, m i ≠ 0)
  (powers : ∀ d i, latticePairing A (rationalCharacters.equivCharacterLattice A
    (characterRestrict a (δ d))) (axis i) = if i = d then m i else 0)
  (full : ∀ y : cocharacterLattice A, ∃ n : ℤ, n ≠ 0 ∧
    n • y ∈ Submodule.span ℤ (Set.range axis))
  (π : SmoothRep.{0,u,v} ℂ (parabolicLeviPointSubgroup p l))
  (admissible : π.IsAdmissible) (length : π.HasFiniteLength)
  {Q : LeviParabolic (parabolicLeviPointSubgroup p l)} (hQ : Presented a (l ≫ p) Q)

local notation "u₁" => r.leviSubgroup_isGeometricUnipotentRadical_radicalHom
local notation "X₀" => series r C δ π

include hG nz powers full admissible length hQ in
/-- The rational convergence cone restricts to a nonempty open set of
mixed twists for every presented target. -/
theorem admitsRegion : (X₀).AdmitsRegion Q := by
  obtain ⟨P',p',l',r',hj,hP,hN⟩ := hQ
  rcases Q with ⟨Y,Z,d,c⟩
  change Y = _ at hP
  change Z = _ at hN
  subst Y Z
  intro closed proj iw vol mu muI h₁ h₂ h₃ h₄ h₅ h₆ compat
  let X : FlagSeries.{u,v} G b k := ⟨A,M,P,p,l,a,r,δ,π⟩
  let : LocallyOfFiniteType M.X.hom := FlagSeries.finiteType X
  let : Mono r.data.i.hom.hom.left := FlagSeries.monoSplit X
  let : Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left := FlagSeries.monoFactor X
  let : Fintype (relativeWeylGroup r.data.i) :=
    @Fintype.ofFinite _ (hG.finite_relativeWeylGroup r.data.i r.isCompatible.maximalSplit)
  change Measure ((pts(r.radicalHom ≫ p)).subgroupOf (pts(r'.radicalHom ≫ p'))) at muI
  change Measure (QuotientSpace (U := pts(r.radicalHom ≫ p)) (pts(r'.radicalHom ≫ p'))) at vol
  change Measure (pts(r'.radicalHom ≫ p')) at mu
  let : IsHaarMeasure mu := h₁
  let : mu.Regular := h₂
  let : IsMulRightInvariant mu := h₃
  let : IsHaarMeasure muI := h₄
  let : muI.Regular := h₅
  let : IsMulRightInvariant muI := h₆
  obtain ⟨R,⟨x,hx⟩,ho,reg⟩ := BlockOrders.mixedRegion r r' hG hj.symm u₁
    r'.leviSubgroup_isGeometricUnipotentRadical_radicalHom
    r'.oppositeDecompositionModel.parabolic_rep r'.leviSubgroup_isGeometricUnipotentRadical_oppositeModel
    (split r u₁) (radical_closed r u₁) d c C.K C.compact (parabolic_closed r) closed
    (iwasawa r C) iw (projection r u₁) proj vol mu muI compat π admissible length
    δ axis m nz powers full
  let := (isClosed_parabolicLeviPointSubgroup r).locallyCompactSpace
  let h := Valuations.rational_kernel r δ
  exact ⟨_,ho.preimage (NormList.continuous_includeChar h),⟨x,hx⟩,
    FullRegion.restrict (X₀).ν (X₀).continuous reg h (fun _ hz => hz)⟩

include hG nz powers full admissible length hQ in
/-- The unnormalized integral with any positive compact orbit mass,
continued from the rational pair's own open chamber. -/
theorem entry (mass : ℝ≥0) (hm : mass ≠ 0) : (X₀).HasEntry Q mass := by
  obtain ⟨closed,proj,iw⟩ := hQ.geometry C
  have ent : (X₀).EntireTwists := (Valuations.rational r δ).entireTwists (X₀).D
    (parabolic_closed r) (isClosed_parabolicLeviPointSubgroup r) (projection r u₁)
    C.compact (iwasawa r C) π
  exact (X₀).entry_of_region Q closed proj iw ent ⟨radical_cover r u₁ rfl,hQ.cover.2⟩ mass hm
    (admitsRegion C r hG δ axis m nz powers full π admissible length hQ)

end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagCompact
