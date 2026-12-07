import Langlands.Covering.CentralCoverAutomorphicForms
import Langlands.Global.AdelicLocalFinitenessStatement

/-! # Local finiteness on a finite central covering

The covering version of the number field case of Bernstein–Lapid, Theorem 7.2, in the
fixed-growth form of §7.6. The equations of `Ξ_main` use convolution on the covering,
constant terms along the lifted unipotent radicals and left translation by elements
of the lifted positive real torus. -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.Global Langlands.GroupScheme Langlands.Global.AdelicGroupPoints
  Langlands.Analysis.Meromorphic
open Langlands.Automorphic.GroupSchemeFunctions (AdelicDifferentialCommutator)

section Operators

variable {F : Type u} [Field F] [NumberField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {E : Type v} [Group E] [TopologicalSpace E] {π : E →* AdelicGroupPoints F G}

/-- A smooth compactly supported test function on the covering, with left and right
invariance under finite levels. -/
def IsCoverTestFunction (π : E →* AdelicGroupPoints F G) (h : E → ℂ) : Prop :=
  IsSmoothFunction π h ∧ HasCompactSupport h ∧
    ∃ L : Subgroup E, IsFiniteLevelSubgroup π L ∧ IsLeftInvariantUnder L h

variable [LocallyOfFiniteType G.X.hom]

/-- The covering is locally compact because its covering charts identify open sets
with open sets in the locally compact adelic group. -/
theorem IsFiniteCentralCovering.locallyCompactSpace (hπ : IsFiniteCentralCovering π) :
    LocallyCompactSpace E := by
  refine ⟨fun x V hV => ?_⟩
  obtain ⟨e, hx, _⟩ := hπ.isCoveringMap.isLocalHomeomorph x
  have : LocallyCompactSpace e.target := e.open_target.locallyCompactSpace
  have : LocallyCompactSpace e.source :=
    e.toHomeomorphSourceTarget.locallyCompactSpace_iff.mpr inferInstance
  have hpre : Subtype.val ⁻¹' V ∈ 𝓝 (⟨x, hx⟩ : e.source) :=
    continuous_subtype_val.continuousAt hV
  obtain ⟨K, hKx, hKV, hK⟩ := local_compact_nhds hpre
  exact ⟨Subtype.val '' K, e.open_source.isOpenEmbedding_subtypeVal.image_mem_nhds.mpr hKx,
    Set.image_subset_iff.mpr hKV, hK.image continuous_subtype_val⟩

/-- A choice of left Haar measure on the covering group, with the Borel measurable
space. -/
def coverHaarMeasure [IsTopologicalGroup E] (hπ : IsFiniteCentralCovering π) :
    @Measure E (borel E) :=
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  letI : LocallyCompactSpace E := hπ.locallyCompactSpace
  Measure.haar

/-- Right convolution `δ(h) f` on the covering using its left Haar measure. -/
def coverRightConvolution [IsTopologicalGroup E] (hπ : IsFiniteCentralCovering π)
    (h f : E → ℂ) (x : E) : ℂ :=
  letI : MeasurableSpace E := borel E
  ∫ g, h g * f (x * g) ∂coverHaarMeasure hπ

/-- The constant term along `j : H → G` and a lift `jH` of its adelic image. The quotient
and normalized Haar measure are taken on the linear unipotent group. The chosen coset
representative acts on `f` through `jH`. -/
def coverSubgroupConstantTerm [IsAffine H.X.left]
    (j : H ⟶ G) [IsClosedImmersion j.hom.hom.left]
    (jH : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j) →* E)
    (f : E → ℂ) (x : E) : ℂ :=
  haveI : IsClosed (AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j) :
      Set (AdelicGroupPoints F G)) :=
    AdelicSubgroupPoints.isClosed_adelicPoints_range F G j
  ∫ q, f (jH (Quotient.out q) * x)
    ∂AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure F G (SubgroupFunctor.range j)

/-- The left-translation difference equation `D(L_a) f = 0` on the covering. -/
def IsCoverTranslationPolynomialSolution (a : E) (D : Polynomial ℂ) (f : E → ℂ) : Prop :=
  ∀ x : E, ∑ k ∈ Finset.range (D.natDegree + 1), D.coeff k * f (a ^ k * x) = 0

end Operators

section GroupData

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {E : Type v} [Group E] [TopologicalSpace E]

/-- The base group data of `Ξ_main` together with the lifts used by its equations on
the cover. A single homomorphic lift of the positive real torus supplies all of the
left-translation elements. -/
structure LocalFinitenessCoverData (π : E →* AdelicGroupPoints F G)
    (σ : rationalSubgroup F G →* E) (iT : T.toGrp ⟶ G) (ν : cocharacterLattice T)
    {Ua : simpleRelativeRoots iT ν → GroupScheme (Spec (CommRingCat.of F))}
    (u : ∀ α, Ua α ⟶ G) (t : simpleRelativeRoots iT ν → AdelicGroupPoints F T.toGrp)
    {r : ℕ} (z : Fin r → AdelicGroupPoints F T.toGrp) where
  /-- The unipotent radicals and torus elements of the linear system. -/
  groupData : IsLocalFinitenessGroupData iT ν u t z
  /-- The lifts of the adelic unipotent radicals. -/
  unipotentLift : ∀ α, AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (u α)) →* E
  /-- Each lift is continuous, splits the projection and agrees with the rational lift. -/
  isUnipotentLift : ∀ α, IsUnipotentLift π σ _ (unipotentLift α)
  /-- The lift of the positive real torus via its inclusion in `G(𝔸)`. -/
  torusLift : PositiveRealTorus.intrinsicSubgroup F T →* E
  /-- Continuity of the torus lift. -/
  continuous_torusLift : Continuous torusLift
  /-- The projection of the torus lift is the given inclusion on positive real points. -/
  project_torusLift : ∀ x : PositiveRealTorus.intrinsicSubgroup F T,
    π (torusLift x) = map F T.toGrp G iT x

variable {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  {iT : T.toGrp ⟶ G} {ν : cocharacterLattice T}
  {Ua : simpleRelativeRoots iT ν → GroupScheme (Spec (CommRingCat.of F))}
  {u : ∀ α, Ua α ⟶ G} {t : simpleRelativeRoots iT ν → AdelicGroupPoints F T.toGrp}
  {r : ℕ} {z : Fin r → AdelicGroupPoints F T.toGrp}

/-- The element that translates the constant term along a maximal standard parabolic. -/
def LocalFinitenessCoverData.a (D : LocalFinitenessCoverData π σ iT ν u t z)
    (α : simpleRelativeRoots iT ν) : E :=
  D.torusLift ⟨t α, D.groupData.2.1 α⟩

/-- The element that translates a function in a split central direction. -/
def LocalFinitenessCoverData.central (D : LocalFinitenessCoverData π σ iT ν u t z)
    (j : Fin r) : E :=
  D.torusLift ⟨z j, D.groupData.2.2.2.2.2.1 j⟩

end GroupData

section AnalyticData

variable (E : Type v) (Δ : Type u) (r n : ℕ) (W : TopologicalSpace.Opens (Fin n → ℂ))

/-- Analytic data of the covering system `Ξ_main`. Each convolution kernel is a
finite holomorphic linear combination of fixed test functions on `E`. -/
structure CoverLocalFinitenessData where
  /-- Indices of the convolution equations. -/
  Idx : Type v
  /-- The number of test functions in each equation. -/
  m : Idx → ℕ
  /-- The test functions. -/
  h : ∀ i, Fin (m i) → E → ℂ
  /-- The coefficients of the test functions. -/
  b : ∀ i, Fin (m i) → W → ℂ
  /-- The eigenvalue functions. -/
  c : Idx → W → ℂ
  /-- The prescribed degrees of the constant-term polynomials. -/
  degree : Δ → ℕ
  /-- The constant-term polynomials. -/
  D : Δ → W → Polynomial ℂ
  /-- The prescribed degrees of the central polynomials. -/
  centralDegree : Fin r → ℕ
  /-- The central polynomials. -/
  centralD : Fin r → W → Polynomial ℂ

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] {E Δ r n W} [Group E] [TopologicalSpace E]

/-- The test-function, holomorphy, nonvanishing and monicity conditions of `Ξ_main`. -/
def CoverLocalFinitenessData.IsAdmissible (X : CoverLocalFinitenessData E Δ r n W)
    (π : E →* AdelicGroupPoints F G) : Prop :=
  (∀ i k, IsCoverTestFunction π (X.h i k)) ∧
    (∀ i k, IsHolomorphicOn 𝓘(ℂ, Fin n → ℂ) (X.b i k) Set.univ) ∧
    (∀ i, IsHolomorphicOn 𝓘(ℂ, Fin n → ℂ) (X.c i) Set.univ) ∧
    (∀ s, ∃ i, X.c i s ≠ 0) ∧
    (∀ α s, (X.D α s).Monic ∧ (X.D α s).natDegree = X.degree α) ∧
    (∀ α k, IsHolomorphicOn 𝓘(ℂ, Fin n → ℂ) (fun s => (X.D α s).coeff k) Set.univ) ∧
    (∀ j s, (X.centralD j s).Monic ∧ (X.centralD j s).natDegree = X.centralDegree j ∧
      (X.centralD j s).coeff 0 ≠ 0) ∧
    ∀ j k, IsHolomorphicOn 𝓘(ℂ, Fin n → ℂ) (fun s => (X.centralD j s).coeff k) Set.univ

variable [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom] [IsTopologicalGroup E]

/-- The solutions at `s` in one uniform-growth space. The three groups of equations
are the convolution equations, polynomial equations on constant terms and polynomial
equations in the split central directions. -/
def CoverLocalFinitenessData.solutions
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {iT : T.toGrp ⟶ G} {ν : cocharacterLattice T}
    (X : CoverLocalFinitenessData E (simpleRelativeRoots iT ν) r n W)
    {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
    (hπ : IsFiniteCentralCovering π)
    {Ua : simpleRelativeRoots iT ν → GroupScheme (Spec (CommRingCat.of F))}
    [∀ α, IsAffine (Ua α).X.left] {u : ∀ α, Ua α ⟶ G}
    [∀ α, IsClosedImmersion (u α).hom.hom.left]
    {t : simpleRelativeRoots iT ν → AdelicGroupPoints F T.toGrp}
    {z : Fin r → AdelicGroupPoints F T.toGrp}
    (D : LocalFinitenessCoverData π σ iT ν u t z) {N d : ℕ}
    (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hrho : IsClosedSubgroup rho)
    (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth) (R : ℝ) (L : Subgroup E) (s : W) :
    Set (UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L) :=
  {v | let f := UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L v
       (∀ i, ∀ x : E, ∑ k, X.b i k s * coverRightConvolution hπ (X.h i k) f x =
         X.c i s * f x) ∧
       (∀ α, IsCoverTranslationPolynomialSolution (D.a α) (X.D α s)
         (coverSubgroupConstantTerm (u α) (D.unipotentLift α) f)) ∧
       ∀ j, IsCoverTranslationPolynomialSolution (D.central j) (X.centralD j s) f}

end AnalyticData

/-- Bernstein–Lapid, Theorem 7.2 in the number field case, in the fixed-growth form of
§7.6 for a finite central covering. At a compact finite level, there is a neighbourhood
of each parameter on which the solutions of `Ξ_main` are of finite type for every
sufficiently large growth exponent. -/
def CoverLocalFinitenessStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) (T : CommGroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (iT : T.toGrp ⟶ G) (ν : cocharacterLattice T),
    IsConnectedReductive G → IsMaximalSplitTorus iT → IsGenericCocharacter iT ν →
    ∀ (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
      (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E)
      (hπ : IsFiniteCentralCovering π), IsRationalLift π σ →
    ∀ (Ua : simpleRelativeRoots iT ν → GroupScheme (Spec (CommRingCat.of F)))
      [∀ α, IsAffine (Ua α).X.left] (u : ∀ α, Ua α ⟶ G)
      [∀ α, IsClosedImmersion (u α).hom.hom.left]
      (t : simpleRelativeRoots iT ν → AdelicGroupPoints F T.toGrp) (r : ℕ)
      (z : Fin r → AdelicGroupPoints F T.toGrp) (D : LocalFinitenessCoverData π σ iT ν u t z)
      {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N)
      (hrho : IsClosedSubgroup rho) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
      (hcalc : AdelicDifferentialCommutator F G hsmooth)
      (n : ℕ) (W : TopologicalSpace.Opens (Fin n → ℂ))
      (X : CoverLocalFinitenessData E (simpleRelativeRoots iT ν) r n W),
      X.IsAdmissible π →
      ∀ L : Subgroup E, IsFiniteLevelSubgroup π L → IsCompact (L : Set E) →
      ∀ s₀ : W, ∃ U : Set W, IsOpen U ∧ s₀ ∈ U ∧ ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R →
        IsFiniteTypeOn 𝓘(ℂ, Fin n → ℂ) (X.solutions hπ D rho hN hrho hsmooth hcalc R L) U

end Langlands.Covering.CentralCover
