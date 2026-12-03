import Langlands.Global.ArthurTruncationFiniteSum
import Langlands.Global.ArthurTruncationRelativeFiniteness
import Langlands.Global.AdelicConstantTermAutomorphyProof
import Langlands.Global.AdelicStandardParabolicFamilyConstruction
import Langlands.Global.AdelicHarishChandraDecomposition

/-! # Finite linear combinations and relative Arthur truncation

The relative truncation operator `Λ^{T,P}` (`relativeTruncation`) is linear on finite linear
combinations of continuous functions left invariant under the rational points `N_Q(F)` of the
unipotent radicals of the standard parabolic subgroups `Q ⊆ P`:

* `relativeTruncation_const_mul`: `Λ^{T,P}(c φ) = c Λ^{T,P} φ`, for every function `φ`;
* `relativeTruncation_finsetSum`: `Λ^{T,P}(∑_a f_a) = ∑_a Λ^{T,P} f_a`, for continuous `f_a`
  left invariant under `N_Q(F)` for every `Q ⊆ P`;
* `relativeTruncation_linearCombination`: both together.

The constant terms are integrals over the compact quotients `N_Q(F) \ N_Q(𝔸)`, on which the
integrands of such functions are integrable, and the coset sums over `Q(F) \ P(F)` have finitely
many nonzero terms at every point (`relative_tauHat_finite`).

`isLeftInvariantUnder_unipotent_of_isAutomorphicOn` shows that automorphic functions on
`P(F) U_P(𝔸) \ G(𝔸)` for the canonical standard parabolic family have the invariance required
here, for every `Q ⊆ P`. -/

noncomputable section

set_option autoImplicit false

universe u v

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Global.ArthurTruncation

open GroupScheme RealTorusSpace AdelicGroupPoints ArthurParabolicSpaces
  EisensteinConstantTerm Langlands.Automorphic.GroupSchemeFunctions

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "Roots" => characterLattice T
local notation "Points" => AdelicGroupPoints F G

/-- The constant term along a closed smooth connected unipotent subgroup `U` of `G` commutes with
finite sums of continuous functions left invariant under `U(F)`: the integrands are integrable on
the compact quotient `U(F) \ U(𝔸)`. -/
theorem subgroupConstantTerm_finsetSum_of_isLeftInvariantUnder
    {U : GroupScheme (Spec (CommRingCat.of F))} [IsAffine U.X.left]
    (j : U ⟶ G) [IsClosedImmersion j.hom.hom.left]
    (hs : Smooth U.X.hom) (hc : ConnectedSpace U.X.left) (hu : IsUnipotent U)
    {I : Type v} (s : Finset I) (f : I → Points → ℂ)
    (hf : ∀ a ∈ s, Continuous (f a))
    (hinv : ∀ a ∈ s, IsLeftInvariantUnder F G (rationalImage F j) (f a)) (g : Points) :
    subgroupConstantTerm F j (fun x => ∑ a ∈ s, f a x) g =
      ∑ a ∈ s, subgroupConstantTerm F j (f a) g := by
  unfold subgroupConstantTerm
  apply integral_finsetSum
  intro a ha
  exact integrable_subgroupConstantTermIntegrand j hs hc hu (hf a ha) (hinv a ha) g

omit [NumberField F] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [Mono i.hom.hom.left] in
/-- A coset sum weighted by an integer-valued function with finite support commutes with finite
sums. -/
private theorem tsum_finsetSum_mul_intCast {α : Type*} {I : Type v} (w : α → ℤ)
    (hw : (Function.support w).Finite) (s : Finset I) (A : I → α → ℂ) :
    ∑' c, (∑ a ∈ s, A a c) * (w c : ℂ) = ∑ a ∈ s, ∑' c, A a c * (w c : ℂ) := by
  have hzero : ∀ (B : α → ℂ), ∀ c ∉ hw.toFinset, B c * (w c : ℂ) = 0 := fun B c hc => by
    rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hc
    rw [hc, Int.cast_zero, mul_zero]
  simp_rw [Finset.sum_mul]
  exact Summable.tsum_finsetSum fun a _ => summable_of_ne_finset_zero (hzero (A a))

/-- **Homogeneity of relative truncation.** `Λ^{T,P}(c φ) = c Λ^{T,P} φ`: the constant terms are
integrals and the coset sums are unconditional sums, both of which commute with multiplication by
a constant. -/
theorem relativeTruncation_const_mul (SP : Finset Roots) (Tp : V T) (r : ℂ) (φ : Points → ℂ)
    (x : Points) :
    relativeTruncation hG hi D hK hρ SP Tp (fun y => r * φ y) x =
      r * relativeTruncation hG hi D hK hρ SP Tp φ x := by
  unfold relativeTruncation constantTerm subgroupConstantTerm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun SQ _ => ?_
  simp_rw [integral_const_mul, mul_assoc r]
  rw [tsum_mul_left]
  ring

include hν in
/-- **Additivity of relative truncation.** For the standard parabolic subgroup `P` with
`Δ_0^P = SP` and continuous functions `f_a` left invariant under the rational points `N_Q(F)` of
the unipotent radical of every standard parabolic `Q ⊆ P`,
`Λ^{T,P}(∑_a f_a) = ∑_a Λ^{T,P} f_a` pointwise. -/
theorem relativeTruncation_finsetSum {SP : Finset Roots} (hSP : SP ⊆ simpleFinset ν hG hi)
    (Tp : V T) {I : Type v} (s : Finset I) (f : I → Points → ℂ)
    (hf : ∀ a ∈ s, Continuous (f a))
    (hinv : ∀ a ∈ s, ∀ SQ ⊆ SP,
      IsLeftInvariantUnder F G (rationalImage F (Standard.unipotentHom i ν (SQ : Set Roots)))
        (f a))
    (x : Points) :
    relativeTruncation hG hi D hK hρ SP Tp (fun y => ∑ a ∈ s, f a y) x =
      ∑ a ∈ s, relativeTruncation hG hi D hK hρ SP Tp (f a) x := by
  classical
  unfold relativeTruncation
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun SQ hSQ => ?_
  have hQP : SQ ⊆ SP := Finset.mem_powerset.mp hSQ
  have hS' : (SQ : Set Roots) ⊆ simpleRelativeRoots i ν :=
    fun _ ha => (mem_simpleFinset hG hi).mp (hSP (hQP ha))
  have hU := (Standard.parabolicStructure i ν hG hi hν _ hS').2.2.1.1
  have hct : ∀ g : Points,
      constantTerm F i ν (SQ : Set Roots) (fun y => ∑ a ∈ s, f a y) g =
        ∑ a ∈ s, constantTerm F i ν (SQ : Set Roots) (f a) g := fun g =>
    subgroupConstantTerm_finsetSum_of_isLeftInvariantUnder (Standard.unipotentHom i ν _)
      hU.smooth hU.connectedSpace hU.isUnipotent s f hf (fun a ha => hinv a ha SQ hQP) g
  rw [← Finset.mul_sum]
  congr 1
  simp only [hct]
  exact tsum_finsetSum_mul_intCast _ (relative_tauHat_finite hG hi hν D hK hρ hQP hSP Tp x) s _

include hν in
/-- **Linearity of relative truncation** on finite linear combinations of continuous functions
left invariant under `N_Q(F)` for every standard parabolic `Q ⊆ P`. -/
theorem relativeTruncation_linearCombination {SP : Finset Roots}
    (hSP : SP ⊆ simpleFinset ν hG hi) (Tp : V T) {I : Type v} (s : Finset I) (r : I → ℂ)
    (f : I → Points → ℂ) (hf : ∀ a ∈ s, Continuous (f a))
    (hinv : ∀ a ∈ s, ∀ SQ ⊆ SP,
      IsLeftInvariantUnder F G (rationalImage F (Standard.unipotentHom i ν (SQ : Set Roots)))
        (f a))
    (x : Points) :
    relativeTruncation hG hi D hK hρ SP Tp (fun y => ∑ a ∈ s, r a * f a y) x =
      ∑ a ∈ s, r a * relativeTruncation hG hi D hK hρ SP Tp (f a) x := by
  rw [relativeTruncation_finsetSum hG hi hν D hK hρ hSP Tp s (fun a y => r a * f a y)
    (fun a ha => continuous_const.mul (hf a ha))
    (fun a ha SQ hQ g hg y => congrArg (r a * ·) (hinv a ha SQ hQ g hg y))]
  exact Finset.sum_congr rfl fun a _ =>
    relativeTruncation_const_mul hG hi D hK hρ SP Tp (r a) (f a) x

include hν in
/-- Automorphic functions on `P(F) U_P(𝔸) \ G(𝔸)`, for the standard parabolic subgroup `P` with
`Δ_0^P = SP` of the canonical standard parabolic family, are left invariant under the rational
points `N_Q(F)` of the unipotent radical of every standard parabolic `Q ⊆ P`. -/
theorem isLeftInvariantUnder_unipotent_of_isAutomorphicOn [IsAffine G.X.left]
    {SQ SP : Finset Roots} (hQP : SQ ⊆ SP) (hSP : SP ⊆ simpleFinset ν hG hi)
    {d N : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (Kinf : Subgroup (InfiniteAdelicGroupPoints F G)) (rho : MatrixRepresentation G (Fin N))
    {φ : Points → ℂ}
    (hφ : (StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).IsAutomorphicOn hsmooth Kinf
      rho ((StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).finsetIndex SP) φ) :
    IsLeftInvariantUnder F G (rationalImage F (Standard.unipotentHom i ν (SQ : Set Roots))) φ := by
  let 𝓕 := StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
  have hQΔ : (SQ : Set Roots) ∩ simpleRelativeRoots i ν = SQ :=
    Set.inter_eq_left.mpr fun _ h => (mem_simpleFinset hG hi).mp (hSP (hQP h))
  have hle : 𝓕.finsetIndex SQ ≤ 𝓕.finsetIndex SP := by
    change (SQ : Set Roots) ∩ simpleRelativeRoots i ν ⊆ (SP : Set Roots) ∩ simpleRelativeRoots i ν
    exact Set.inter_subset_inter_left _ (Finset.coe_subset.mpr hQP)
  have e1 : rationalImage F (Standard.unipotentHom i ν (SQ : Set Roots)) =
      rationalImage F (Standard.unipotentHom i ν ((SQ : Set Roots) ∩ simpleRelativeRoots i ν)) :=
    congrArg (fun J => rationalImage F (Standard.unipotentHom i ν J)) hQΔ.symm
  have e2 : rationalImage F (𝓕.iU (𝓕.finsetIndex SQ) ≫ 𝓕.p (𝓕.finsetIndex SQ)) =
      rationalImage F (Standard.unipotentHom i ν ((SQ : Set Roots) ∩ simpleRelativeRoots i ν)) := by
    change rationalImage F (Standard.unipotentToParabolic i ν _ ≫ Standard.parabolicHom i ν _) = _
    rw [Standard.unipotentToParabolic_comp]
    rfl
  intro g hg y
  refine hφ.1 g (𝓕.rationalRadicalImage_le_of_le hle ?_) y
  rw [e2, ← e1]
  exact hg

end Langlands.Global.ArthurTruncation
