import Langlands.Global.GeneralLinearResidualDatumInvertedGaps
import Langlands.Global.AdelicIntertwiningTubeCocycle
import Langlands.Global.GeneralLinearStandardFamilyCompact

/-! # The block permutation cocycle in the convergence chamber -/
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

/-- The automorphic subspace for the parabolic of the block shape, with
the standard compact subgroup and defining representation. -/
def datumAutomorphicSpace : Submodule ℂ (Ad → ℂ) :=
  let hs := (isConnectedReductive_generalLinear F (Fin n)).smoothDimension_spec
  automorphicFunctionsOn (parabolicQuotientSubgroup F ((fam).p J) ((fam).iU J) ((fam).l J))
    ((K₀).comap (AdelicGroupPoints.ofInfinite F G).toMonoidHom) ρ hs
    (adelicDifferentialCommutator_of_smooth F G hs)

variable (w v : Equiv.Perm (Fin B.length))
local notation "T" => B.permute w.symm
local notation "U" => BlockShape.permute (B.permute w.symm) v.symm

omit [NumberField F] in
/-- The canonical permutation matrices multiply exactly, including when
the intermediate shape differs from the source. -/
theorem datumBlockNormalizer_mul :
    datumBlockNormalizer T F v.symm * datumBlockNormalizer B F w.symm =
      datumBlockNormalizer B F (v * w).symm := by
  have he : (T).blockPermutation v.symm * B.blockPermutation w.symm =
      B.blockPermutation (v * w).symm := by
    apply Equiv.ext
    intro x
    obtain ⟨⟨i, a⟩, rfl⟩ := B.indexEquiv.surjective x
    obtain ⟨j, rfl⟩ := (v * w).symm.surjective i
    change (T).blockPermutation v.symm (B.blockPermutation w.symm
      (B.index (w.symm (v.symm j)) a)) = B.blockPermutation (v * w).symm
        (B.index ((v * w).symm j) a)
    rw [BlockShape.blockPermutation_index, BlockShape.blockPermutation_index]
    exact BlockShape.blockPermutation_index T v.symm j a
  apply Subtype.ext
  change permPoint 𝕜 ((T).blockPermutation v.symm) * permPoint 𝕜 (B.blockPermutation w.symm) =
    permPoint 𝕜 (B.blockPermutation (v * w).symm)
  rw [← he, permPoint, permPoint, permPoint, ← map_mul]
  apply congrArg
  exact Units.ext (permMatrix_mul _ _ _)

/-- The three inverted-root inequalities can all be enforced by real
gaps in the original and intermediate block orders. -/
theorem exists_datumPermutationCocycle {φ : Ad → ℂ} (hφ : φ ∈ datumAutomorphicSpace F B) :
    ∃ A : ℝ, ∀ s : Fin B.length → ℂ, (∀ i j, i < j → A < (s i).re - (s j).re) →
      (∀ p ∈ permutationInversions B.length v, A < (s (w.symm p.1)).re - (s (w.symm p.2)).re) →
      datumPermutationOperator F B (v * w) φ s =
        datumPermutationOperator F T v (datumPermutationOperator F B w φ s) (s ∘ w.symm) := by
  let hs := (isConnectedReductive_generalLinear F (Fin n)).smoothDimension_spec
  have hρ : IsClosedSubgroup ρ := by
    change IsClosedImmersion (𝟙 (G).X.left)
    infer_instance
  let a := datumBlockNormalizer B F w.symm
  let b := datumBlockNormalizer T F v.symm
  let c := datumBlockConjugation F B w
  let c' := datumBlockConjugation F T v
  let π := datumBlockRetraction F T
  let π' := datumBlockRetraction F U
  have hw := datumBlockConjugation_spec F B w
  have hv := datumBlockConjugation_spec F T v
  obtain ⟨R, hR⟩ := (fam).exists_tubeCocycle (isIwasawaCompact_p F n) a b c c' π π'
    (standardCompactPoints_isMaximalCompact F n) (isMaximalCompactSubgroup_levi F n) ρ hs hρ
    hw hv (datumBlockRetraction_spec F T) (datumBlockRetraction_spec F U) φ hφ
  obtain ⟨A, hA⟩ := exists_invertedGap (n := n) (F := F) R
  refine ⟨A, fun s h₁ h₂ => ?_⟩
  have hmul : b * a = datumBlockNormalizer B F (v * w).symm := datumBlockNormalizer_mul F B w v
  have hreg (p : Equiv.Perm (Fin B.length)) : datumInvertedRegular B F p R s :=
    hA B p s fun q hq => h₁ _ _ ((mem_permutationInversions_iff _ _ _).mp hq).1
  have he := datumPermutationParameter F B w s
  have hi : IsLeftInvariantUnder F G
      (parabolicQuotientSubgroup F ((fam).p J) ((fam).iU J) ((fam).l J)) φ := hφ.1
  refine (datumPermutationOperator_eq F B (v * w) (Q := blockIndex F n U) rfl (b * a)
    (congrArg _ hmul) (c' ≫ c) π' (hv.trans hw) (datumBlockRetraction_spec F U) _ hi s).trans ?_
  have H := hR (datumBlockParameter F B s) (hreg w) (by rw [hmul]; exact hreg _)
    (by erw [he]; exact hA T v (s ∘ w.symm) h₂)
  dsimp only [c, π] at H
  erw [he] at H
  exact H

theorem exists_datumAdjacentCocycle {φ : Ad → ℂ} (hφ : φ ∈ datumAutomorphicSpace F B)
    {i j : Fin B.length} (hij : i.val + 1 = j.val) (hw : w.symm i < w.symm j) :
    ∃ A : ℝ, ∀ s : Fin B.length → ℂ, (∀ r t, r < t → A < (s r).re - (s t).re) →
      datumPermutationOperator F B (Equiv.swap i j * w) φ s =
        datumPermutationOperator F T (Equiv.swap i j) (datumPermutationOperator F B w φ s)
          (s ∘ w.symm) := by
  obtain ⟨A, hA⟩ := exists_datumPermutationCocycle F B w (Equiv.swap i j) hφ
  refine ⟨A, fun s hs => hA s hs ?_⟩
  intro p hp
  rw [permutationInversions_adjacentSwap hij, Finset.mem_singleton] at hp
  subst p
  exact hs _ _ hw

end Langlands.Global.GeneralLinearResidual
