import Langlands.Representation.RealReductive.InnerTypeRegularCartanStatement
import Langlands.Representation.RealReductive.RealReductiveHarishChandraClass
import Langlands.Representation.Archimedean.RegularAdjointFixedAbelian
import Langlands.Representation.RealReductive.WeylDiscriminantRank
import Langlands.Representation.RealReductive.RegularCompactCartanAdjoint
import Langlands.Representation.RealReductive.RegularFixedCartan
import Langlands.Representation.RealReductive.CartanThetaConjugacy
import Langlands.Representation.RealReductive.CartanWeylFibres
import Langlands.Representation.RealReductive.InductionRepresentation

/-! # The fixed algebra of a regular element in a group of inner type -/

noncomputable section

open Langlands.Archimedean Langlands.Geometry.Manifold MeasureTheory
open LinearMap Module Polynomial
open scoped ContDiff Manifold

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

namespace RealReductiveGroup

local notation "r" => LieAlgebra.rank ℝ R.lieAlgebra

open private weylDiscriminantCoefficients_eq_coeff from
  Langlands.Representation.RealReductive.RealReductiveHarishChandraClass
open private coeff_adjointDifference_eq_zero_of_lt_rank from
  Langlands.Representation.RealReductive.WeylDiscriminantRank

section LieGroup

attribute [local instance 100] LieRing.ofAssociativeRing
private local instance : NormedRing A := moduleNormedRing A
private local instance : NormedAlgebra ℝ A := moduleNormedAlgebra A
private local instance : CompleteSpace A := moduleNormedRing_completeSpace A
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

local notation "I" => 𝓘(ℝ, R.lieAlgebra)

private local instance : FiniteDimensional ℝ (GroupLieAlgebra I G) :=
  inferInstanceAs (FiniteDimensional ℝ R.lieAlgebra)

/-- The lower bound on the identity component extends to every component by minimality
of the generalized fixed dimension at a regular point of the identity component. -/
theorem rank_le_natTrailingDegree_of_innerType (hI : R.IsInnerType) (g : G) :
    r ≤ (R.adjointDifference g).charpoly.natTrailingDegree := by
  have := R.t2Space
  have hd (x : G) : adjointGeneralizedFixedDimension I x =
      (R.adjointDifference x).charpoly.natTrailingDegree := by
    rw [adjointGeneralizedFixedDimension_eq_natTrailingDegree]
    congr 1
    ext j
    rw [← weylDiscriminantCoefficients_eq_coeff R,
      R.weylDiscriminantCoefficients_eq_coeff_charpoly_adjointDifference]
  obtain ⟨b, hb1, hbreg⟩ := exists_isHarishChandraRegular_in_connectedComponent I
    (R.hasInnerComplexAdjoint hI) (exists_complexAdjointMatrix_eq_exp I) 1
  rw [← hd]
  refine le_trans ?_ (hbreg g)
  rw [hd]
  by_contra! hlt
  exact (Polynomial.coeff_natTrailingDegree_ne_zero.mpr
    (R.adjointDifference b).charpoly_monic.ne_zero)
    (coeff_adjointDifference_eq_zero_of_lt_rank R hlt hb1)

private theorem splitAbelian_of_innerType (hI : R.IsInnerType) {g : G} (hg : R.IsRegular g) :
    IsCompl (LinearMap.range (R.adjointDifference g)) (ker (R.adjointDifference g)) ∧
    ∀ X ∈ R.fixedSubalgebra g, ∀ Y ∈ R.fixedSubalgebra g, ⁅X, Y⁆ = 0 := by
  have := R.t2Space
  have := R.secondCountableTopology
  have := R.locallyCompactSpace
  let := borel G
  have : BorelSpace G := ⟨rfl⟩
  obtain ⟨hc, ha⟩ := hasSplitAbelianAdjointFixedSpace_of_isHarishChandraRegular I
    (R.isHarishChandraClass hI) (Measure.haar : Measure G) g
    (R.isHarishChandraRegular_of_isRegular hI hg)
  have he : conjugationDifference I g⁻¹ = R.adjointDifference g := by
    apply LinearMap.ext
    intro X
    rw [conjugationDifference, inv_inv]
    exact congrArg (· - X) (R.groupTangentConjugation_eq_adjoint g X)
  rw [← range_conjugationDifference_inv, ← ker_conjugationDifference_inv, he] at hc
  refine ⟨hc, ?_⟩
  have hk (X : R.lieAlgebra) (hX : X ∈ R.fixedSubalgebra g) :
      X ∈ ker (conjugationDifference I g) := by
    rw [← ker_conjugationDifference_inv, he, R.ker_adjointDifference]
    exact hX
  intro X hX Y hY
  apply R.expChartLieEquiv.injective
  rw [map_zero, LieHom.map_lie]
  exact ha (R.expChartLieEquiv X) (R.expChartLieEquiv Y) (hk X hX) (hk Y hY)

end LieGroup
open private lmul_ambientJordanSemisimplePart isNilpotent_sub_ambientJordanSemisimplePart from Langlands.Representation.RealReductive.LieAlgebraJordan
open private isSemisimple_ad_of_separable_aeval_eq_zero isCompl_range_ker_of_isSemisimple from Langlands.Representation.RealReductive.CartanClosedOrbit
open private eq_zero_of_fixedSubalgebra_trace_eq_zero from
  Langlands.Representation.RealReductive.RegularFixedCartan
open private conjSubalgebra_fixedSubalgebra from
  Langlands.Representation.RealReductive.CartanWeylFibres

private theorem isSemisimple_lmul_of_innerType_fixed (hI : R.IsInnerType)
    {g : G} (hg : R.IsRegular g) {X : R.lieAlgebra} (hX : X ∈ R.fixedSubalgebra g) :
    (Algebra.lmul ℝ A (X : A)).IsSemisimple := by
  let Z : R.lieAlgebra := ⟨ambientJordanSemisimplePart (X : A),
    R.ambientJordanSemisimplePart_mem_lieAlgebra X⟩
  let N := X - Z
  have hZ : Z ∈ R.fixedSubalgebra g := by
    apply R.mem_fixedSubalgebra.mpr
    apply (R.adjoint_eq_self_iff_commute g Z).mpr
    exact Algebra.commute_of_mem_adjoin_singleton_of_commute
      (ambientJordanSemisimplePart_mem_adjoin (X : A))
      ((R.adjoint_eq_self_iff_commute g X).mp (R.mem_fixedSubalgebra.mp hX))
  have hN : N ∈ R.fixedSubalgebra g := (R.fixedSubalgebra g).sub_mem hX hZ
  have hn : IsNilpotent (N : A) := isNilpotent_sub_ambientJordanSemisimplePart (X : A)
  have hNz : N = 0 := by
    apply eq_zero_of_fixedSubalgebra_trace_eq_zero R
      ((R.splitAbelian_of_innerType hI hg).1) hN
    intro Y hY
    have hc : Commute (N : A) (Y : A) :=
      sub_eq_zero.mp (congrArg (fun U : R.lieAlgebra => (U : A))
        ((R.splitAbelian_of_innerType hI hg).2 _ hN _ hY))
    rw [R.lieAlgebraTraceForm_apply, regularTrace_apply]
    exact isNilpotent_iff_eq_zero.mp (LinearMap.isNilpotent_trace_of_isNilpotent
      ((LinearMap.isNilpotent_mulLeft_iff ℝ _).mpr (hc.isNilpotent_mul_right hn)))
  have he : X = Z := sub_eq_zero.mp hNz
  rw [he]
  change (Algebra.lmul ℝ A (ambientJordanSemisimplePart (X : A))).IsSemisimple
  rw [lmul_ambientJordanSemisimplePart]
  exact (Langlands.LinearAlgebra.jordanSemisimplePart_properties
    (Algebra.lmul ℝ A (X : A))).2.2.1

/-- In a group of inner type, a regular element fixes a Cartan subalgebra. -/
theorem isCartanSubalgebra_fixedSubalgebra_of_innerType (hI : R.IsInnerType)
    {g : G} (hg : R.IsRegular g) : R.IsCartanSubalgebra (R.fixedSubalgebra g) := by
  apply R.isCartanSubalgebra_of_finrank_eq_rank_of_lie_lie_eq_zero
  · intro X hX Y hY
    exact (R.splitAbelian_of_innerType hI hg).2 _ hX _ hY
  · intro X hX Y hY
    let f := LieAlgebra.ad ℝ R.lieAlgebra X
    have hS := R.isSemisimple_lmul_of_innerType_fixed hI hg hX
    have ha : f.IsSemisimple := by
      apply isSemisimple_ad_of_separable_aeval_eq_zero R X
        (PerfectField.separable_iff_squarefree.mpr hS.minpoly_squarefree)
      apply Algebra.lmul_injective (R := ℝ) (A := A)
      rw [← aeval_algHom_apply, map_zero]
      exact minpoly.aeval _ _
    have hc := isCompl_range_ker_of_isSemisimple f ha
    exact Submodule.disjoint_def.mp hc.disjoint (f Y) (LinearMap.mem_range_self f Y)
      (LinearMap.mem_ker.mpr hY)
  · have hc := (R.splitAbelian_of_innerType hI hg).1
    change finrank ℝ (R.fixedSubalgebra g).toSubmodule = r
    rw [← R.ker_adjointDifference, ker_eq_maxGenEigenspace_zero_of_isCompl _ hc,
      LinearMap.finrank_maxGenEigenspace_zero_eq,
      le_antisymm (R.natTrailingDegree_adjointDifference_le_rank_of_isRegular hg)
        (R.rank_le_natTrailingDegree_of_innerType hI g)]

/-- The centralizer preserves the fixed subalgebra and thus normalizes its Cartan subgroup. -/
theorem centralizer_le_normalizer_fixed_of_innerType (hI : R.IsInnerType)
    {g : R.zeroGroup} (hg : R.IsRegular (g : G)) :
    Subgroup.centralizer {g} ≤
      Subgroup.normalizer (R.cartanSubgroup (R.fixedSubalgebra (g : G)) : Set R.zeroGroup) := by
  have hh := R.isCartanSubalgebra_fixedSubalgebra_of_innerType hI hg
  intro w hw
  apply (R.mem_cartanNormalizer_iff hI hh (fun _ hX _ hY => R.commute_of_mem_cartan hh hX hY) w).mpr
  have he := congrArg (fun z : R.zeroGroup => (z : G))
    (Subgroup.mem_centralizer_singleton_iff.mp hw)
  change (w : G) * (g : G) = (g : G) * (w : G) at he
  rw [conjSubalgebra_fixedSubalgebra R, he, mul_inv_cancel_right]

/-- A regular element can be conjugated to one with θ-stable fixed Cartan subalgebra. -/
theorem exists_thetaStable_fixed_of_innerType (hI : R.IsInnerType)
    {g : R.zeroGroup} (hg : R.IsRegular (g : G)) :
    ∃ x : R.zeroGroup, R.IsThetaStableCartan (R.fixedSubalgebra ((x * g * x⁻¹ : R.zeroGroup) : G)) := by
  obtain ⟨x, hx⟩ := R.exists_thetaStableCartan_conj hI
    (R.isCartanSubalgebra_fixedSubalgebra_of_innerType hI hg)
  rw [conjSubalgebra_fixedSubalgebra R] at hx
  exact ⟨x, hx⟩

end RealReductiveGroup

/-- Regular fixed algebras and their associated Cartan subgroups in groups of inner type. -/
theorem innerTypeRegularCartan : InnerTypeRegularCartanStatement R := by
  intro hI
  exact ⟨fun _ => R.isCartanSubalgebra_fixedSubalgebra_of_innerType hI, fun _ hg =>
    ⟨R.centralizer_le_normalizer_fixed_of_innerType hI hg, R.exists_thetaStable_fixed_of_innerType hI hg⟩⟩

end Langlands.RealReductive
