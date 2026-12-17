import Langlands.Global.GeneralLinearResidualDatumPermutationCocycle
import Langlands.Global.GeneralLinearResidualDatumPermutationSpan
import Langlands.Global.AdelicIntertwiningConvolution

/-! # Automorphic output and finite linearity for block permutation operators -/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4096
set_option maxHeartbeats 3500000
namespace Langlands.Global.GeneralLinearResidual
open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints GeneralLinearGroupPoints
open Langlands.GeneralLinear (BlockShape permutationInversions mem_permutationInversions_iff
  permutationInversions_adjacentSwap)
open GeneralLinearStandardFamily StandardParabolicFamily
open AdelicBlockEisensteinGeometry
open Langlands.Automorphic.GroupSchemeFunctions

section Permutation
variable (F : Type) [Field F] [NumberField F] {n : ℕ} (B : BlockShape n)
local notation "fam" => family F n
local notation "J" => blockIndex F n B
local notation "𝕜" => CommRingCat.of F
local notation "G" => groupScheme (Fin n) 𝕜
private local instance : IsAffine (G).X.left := isAffine_groupScheme (Fin n) 𝕜
private local instance : IsAffineHom (G).X.hom := isAffineHom_groupScheme (n := Fin n) (R := 𝕜)
private local instance : Smooth (G).X.hom := smoothStatement (Fin n) 𝕜
private local instance : LocallyOfFiniteType (G).X.hom := inferInstance
private local instance : Mono (fam).i.hom.hom.left := (fam).maximalSplit.isSplitSubtorus.mono
private local instance : Fintype (relativeWeylGroup (fam).i) :=
  have := ArthurRelative.finite_relativeWeylGroup (fam).connectedReductive (fam).maximalSplit
  Fintype.ofFinite _
private local instance : ∀ I, Mono (CommGroupScheme.groupHom ((fam).f I)).hom.hom.left :=
  fun I => ((fam).rootPresentation I).mono_groupHom_f
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p
local notation "Ad" => AdelicGroupPoints F G
local notation "K₀" => standardCompactPoints F n
local notation "ρ" => MatrixRepresentation.standard (Fin n) 𝕜

variable (w : Equiv.Perm (Fin B.length))
local notation "T" => B.permute w.symm

/-- Absolute convergence of the defining integral at all adelic points. -/
def datumPermutationConverges (φ : Ad → ℂ) (s : Fin B.length → ℂ) : Prop :=
  (fam).IntertwiningConverges (isIwasawaCompact_p F n) J (blockIndex F n T)
    (datumBlockNormalizer B F w.symm) φ (datumBlockParameter F B s)

/-- The operator is absolutely convergent and has automorphic output as soon
as the real gaps at the inversions are large enough. -/
theorem exists_datumPermutationConverges {φ : Ad → ℂ} (hφ : φ ∈ datumAutomorphicSpace F B) :
    ∃ A : ℝ, ∀ s : Fin B.length → ℂ,
      (∀ p ∈ permutationInversions B.length w, A < (s p.1).re - (s p.2).re) →
      datumPermutationConverges F B w φ s ∧
        datumPermutationOperator F B w φ s ∈ datumAutomorphicSpace F T := by
  let hs := (isConnectedReductive_generalLinear F (Fin n)).smoothDimension_spec
  have hρ : IsClosedSubgroup ρ := by
    change IsClosedImmersion (𝟙 (G).X.left)
    infer_instance
  obtain ⟨R, hi, m, v, c, D, hv, _, _, he⟩ := (fam).exists_intertwiningTubeExpansion
    (isIwasawaCompact_p F n) (datumBlockNormalizer B F w.symm)
    (standardCompactPoints_isMaximalCompact F n) (isMaximalCompactSubgroup_levi F n) ρ hs hρ
    (datumBlockConjugation F B w) (datumBlockRetraction F T) (datumBlockConjugation_spec F B w)
    (datumBlockRetraction_spec F T) φ hφ
  obtain ⟨A, hA⟩ := exists_invertedGap (n := n) (F := F) R
  refine ⟨A, fun s hs => ⟨hi _ (hA B w s hs), ?_⟩⟩
  have hsum : datumPermutationOperator F B w φ s = ∑ i, c i (datumBlockParameter F B s) • v i := by
    funext g
    rw [Finset.sum_apply]
    exact he _ (hA B w s hs) g
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hv i)

/-- Linearity on any fixed finite list of automorphic vectors, uniformly in
all parameters with large enough gap at the swapped positions. -/
theorem exists_datumAdjacent_sum_mul {i j : Fin B.length} (hij : i.val + 1 = j.val)
    {m : ℕ} (v : Fin m → Ad → ℂ) (hv : ∀ t, v t ∈ datumAutomorphicSpace F B) :
    ∃ A : ℝ, ∀ s : Fin B.length → ℂ, A < (s i).re - (s j).re → ∀ (c : Fin m → ℂ) (g : Ad),
      datumPermutationOperator F B (Equiv.swap i j) (fun y => ∑ t, c t * v t y) s g =
        ∑ t, c t * datumPermutationOperator F B (Equiv.swap i j) (v t) s g := by
  choose A ha using fun t => exists_datumPermutationConverges F B (Equiv.swap i j) (hv t)
  obtain ⟨R, hR⟩ := (Set.finite_range A).bddAbove
  refine ⟨R, fun s hs c g => ?_⟩
  unfold datumPermutationOperator
  apply IsIwasawaCompact.intertwiningOperator_sum_mul
  intro t
  have hgap : ∀ p ∈ permutationInversions B.length (Equiv.swap i j),
      A t < (s p.1).re - (s p.2).re := by
    intro p hp
    rw [permutationInversions_adjacentSwap hij, Finset.mem_singleton] at hp
    subst p
    exact (hR (Set.mem_range_self t)).trans_lt hs
  exact (ha t s hgap).1 g

end Permutation

namespace DatumGramContour
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
open CuspidalPairPoles (IsTrivialOnSplitCentre)
open Langlands.Analysis
attribute [local instance] discreteHeckeGeneralLinearIsAffine discreteHeckeGeneralLinearLocallyOfFiniteType
variable {F : Type} [Field F] [NumberField F] {a b : ℕ} {d : Fin b → ℕ}
    {hd : ∑ i, (d i + 1) = a + 1} (hb : 0 < b) (w : Equiv.Perm (Fin b))
    {φ : AdelicGL F (a + 1) → ℂ}
local notation "N" => (a + 1)
local notation "G" => groupScheme (Fin N) (CommRingCat.of F)
local notation "B" => cuspidalDatumShape d hd

theorem mem_datumAutomorphicSpace [CompactSpace (AdeleQuotient F)]
    {S : ∀ j, CuspidalOperatorRealization F (d j)}
    (hS : ∀ j, IsTrivialOnSplitCentre (S j)) (hφ : IsCuspidalDatumSection d hd S φ) :
    φ ∘ adelicHomeomorph F N ∈ datumAutomorphicSpace F B := by
  let hs := (isConnectedReductive_generalLinear F (Fin N)).smoothDimension_spec
  let hcalc := adelicDifferentialCommutator_of_smooth F G hs
  exact (hφ.isSquareIntegrableInducedForm_family (Nat.succ_pos a) hS hs hcalc).1

/-- The span of actual outputs sufficiently far inside the chamber consists
of automorphic vectors for the permuted parabolic. -/
theorem exists_permutationSpan_le (hφ : φ ∘ adelicHomeomorph F N ∈ datumAutomorphicSpace F B) :
    ∃ A : ℝ, permutationSpan d hd hb φ w A ≤ datumAutomorphicSpace F ((B).permute w.symm) := by
  obtain ⟨A, hA⟩ := exists_datumPermutationConverges F B w hφ
  refine ⟨A, Submodule.span_le.mpr ?_⟩
  rintro _ ⟨⟨u, v⟩, hu, rfl⟩
  refine (hA (singletonParameter d hb (u, v)) ?_).2
  intro p hp
  simp only [singletonParameter, singleton_re]
  exact hu _ _ ((mem_permutationInversions_iff _ _ _).mp hp).1

end DatumGramContour
end Langlands.Global.GeneralLinearResidual
