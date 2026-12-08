import Langlands.Global.GeneralLinearAdjacentSwapStandard

/-! # Partial Euler products for adjacent block swaps of `GL_N`

For a block shape `B` of `GL_N` and adjacent blocks `j`, `j + 1` of sizes `r + 1` and `t + 1`,
let `ψ` be the function `y ↦ φ(ι(y) k)` on `GL_{r+t+2}(𝔸)`, `ι` the embedding of the merged
block. If `ψ` is a smooth `K`-finite section of a cuspidal pair, spherical outside a finite set
`S` of finite places containing the exceptional places, the following equality holds in a
right half-plane in `s_j - s_{j+1}` whenever the twisted kernel of `ψ` at `1` is integrable
on the full adelic rectangle for `rectangleMeasure`. The adjacent-swap intertwining integral
at `k` equals the partial pair Euler-product quotient at `s_j - s_{j+1}` times the integral of
that kernel over the matrices integral outside `S`. See the paired Markdown.
-/

noncomputable section

universe u uQ

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.GeneralLinearIntertwiningLevi

open Langlands.GeneralLinear (BlockShape)
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
open AdelicGroupPoints GeneralLinearGroupPoints AdelicBlockEisensteinGeometry
open AdelicBlockScalarSections CuspidalPairEisenstein GeneralLinearResidual
open CuspidalPairEisenstein.OpenCellExhaustion
open Automorphic (CuspidalOperatorRealization CuspidalSpectralPresentation)
open FiniteAdelicGL (localIntegral)
open RankinSelbergGlobal (rectangleMeasure)

variable {F : Type u} [Field F] [NumberField F]

private local instance (d : ℕ) : IsAffine (groupScheme (Fin d) (CommRingCat.of F)).X.left :=
  isAffine_groupScheme (Fin d) (CommRingCat.of F)

private local instance (d : ℕ) (R : BlockShape d) :
    IsAffine (blockParabolicScheme (Fin d) (CommRingCat.of F) (blockShapeWeight R)).X.left :=
  blockParabolic_isAffine F R

private local instance (d : ℕ) : Smooth (groupScheme (Fin d) (CommRingCat.of F)).X.hom :=
  smoothStatement (Fin d) (CommRingCat.of F)

private local instance (d : ℕ) :
    LocallyOfFiniteType (groupScheme (Fin d) (CommRingCat.of F)).X.hom :=
  inferInstance

private local instance (d : ℕ) (w : Fin d → ℤ) :
    IsClosedImmersion (blockParabolicHom (Fin d) (CommRingCat.of F) w).hom.hom.left :=
  isClosedSubgroup_blockParabolicHom (Fin d) (CommRingCat.of F) w

private local instance (d : ℕ) (w : Fin d → ℤ) :
    IsClosedImmersion (blockUnipotentHom (Fin d) (CommRingCat.of F) w).hom.hom.left :=
  isClosedSubgroup_blockUnipotentHom (Fin d) (CommRingCat.of F) w

private local instance (d : ℕ) (w : Fin d → ℤ) :
    IsAffine (blockUnipotentScheme (Fin d) (CommRingCat.of F) w).X.left :=
  let : IsAffineHom (blockUnipotentScheme (Fin d) (CommRingCat.of F) w).X.hom :=
    (isClosedSubgroup_blockUnipotentHom (Fin d) (CommRingCat.of F) w).isAffineHom
  isAffine_of_isAffineHom (blockUnipotentScheme (Fin d) (CommRingCat.of F) w).X.hom

private local instance (a b : ℕ) : MeasurableSpace (Matrix (Fin a) (Fin b) (Adeles F)) :=
  borel _

private local instance (a b : ℕ) : BorelSpace (Matrix (Fin a) (Fin b) (Adeles F)) := ⟨rfl⟩

section Swap

variable {N : ℕ} (B : BlockShape N) (j : ℕ) (h : j + 1 < B.length) {r t : ℕ}

variable (F) in
/-- The function `y ↦ φ(ι(y) k)` on the adelic matrix group `GL_{r+t+2}(𝔸)`, where `ι` is the
embedding of the merged block of the swapped shape `B.permute (B.adjacentSwap j h)` and the
blocks `j`, `j + 1` of `B` have sizes `r + 1` and `t + 1`. -/
def adjacentSwapRestriction (hr : B.size ⟨j, Nat.lt_of_succ_lt h⟩ = r + 1)
    (ht : B.size ⟨j + 1, h⟩ = t + 1)
    (φ : AdelicGroupPoints F (groupScheme (Fin N) (CommRingCat.of F)) → ℂ)
    (k : AdelicGroupPoints F (groupScheme (Fin N) (CommRingCat.of F))) :
    AdelicGL F (r + t + 2) → ℂ :=
  fun y => φ (adjacentMergeBlockEmbedding F (B.permute (B.adjacentSwap j h)) j h
    (rankTransport F (adjacentSwap_merged_size_eq B j h hr ht)
      ((adelicHomeomorph F (r + t + 2)).symm y)) * k)

/-- On the adelic points of the group scheme, `adjacentSwapRestriction` is `x ↦ φ(ι(x) k)`. -/
theorem blockSwapSchemeSection_adjacentSwapRestriction
    (hr : B.size ⟨j, Nat.lt_of_succ_lt h⟩ = r + 1) (ht : B.size ⟨j + 1, h⟩ = t + 1)
    (φ : AdelicGroupPoints F (groupScheme (Fin N) (CommRingCat.of F)) → ℂ)
    (k : AdelicGroupPoints F (groupScheme (Fin N) (CommRingCat.of F))) :
    blockSwapSchemeSection F r t (adjacentSwapRestriction F B j h hr ht φ k) =
      fun x => φ (adjacentMergeBlockEmbedding F (B.permute (B.adjacentSwap j h)) j h
        (rankTransport F (adjacentSwap_merged_size_eq B j h hr ht) x) * k) := by
  funext x
  simp only [blockSwapSchemeSection, adjacentSwapRestriction,
    ContinuousMulEquiv.symm_apply_apply]

open Langlands.Automorphic.GroupSchemeFunctions GeneralLinearBlockSemidirect in
/-- **Partial Euler product of an adjacent block swap.** Take the hypotheses of
`intertwiningIntegral_adjacentSwap_eq_blockSwapStandardIntegral`. Suppose that the restriction
`ψ = adjacentSwapRestriction F B j h hr ht φ k` is a section of the cuspidal pair `(T, T')`,
spherical outside a finite set `S` of finite places containing the exceptional places of the
presentations `D`, `D'`, `Dd`. Then there is `σ` such that for every exponent vector `s` with
`σ < Re (s_j - s_{j+1})` and integrable twisted kernel of `ψ` at `1`, the adjacent-swap
intertwining integral at `k` with parameter `determinantParameter F B s` is the partial pair
Euler-product quotient at `s_j - s_{j+1}` times the integral of that kernel over the matrices
integral outside `S`. -/
theorem intertwiningIntegral_adjacentSwap_eq_partialBlockSwapScalar_mul
    [CompactSpace (AdeleQuotient F)]
    {U V : GroupScheme (Spec (CommRingCat.of F))}
    (iU : U ⟶ blockParabolicScheme (Fin N) (CommRingCat.of F) (blockShapeWeight B))
    (jV : V ⟶ groupScheme (Fin N) (CommRingCat.of F))
    [IsAffine V.X.left] [IsClosedImmersion jV.hom.hom.left]
    (hU : SubgroupFunctor.range
        (iU ≫ blockParabolicHom (Fin N) (CommRingCat.of F) (blockShapeWeight B)) =
      blockUnipotent (Fin N) (CommRingCat.of F) (blockShapeWeight B))
    (hV : SubgroupFunctor.range jV =
      blockUnipotent (Fin N) (CommRingCat.of F)
        (blockShapeWeight (B.permute (B.adjacentSwap j h))))
    (hUu : IsUnipotent U)
    {φ : AdelicGroupPoints F (groupScheme (Fin N) (CommRingCat.of F)) → ℂ}
    (hφ : IsLeftInvariantUnder F (groupScheme (Fin N) (CommRingCat.of F))
      (parabolicUnipotentImage F
        (blockParabolicHom (Fin N) (CommRingCat.of F) (blockShapeWeight B)) iU) φ)
    (hφc : Continuous φ)
    (hr : B.size ⟨j, Nat.lt_of_succ_lt h⟩ = r + 1) (ht : B.size ⟨j + 1, h⟩ = t + 1)
    {k : AdelicGroupPoints F (groupScheme (Fin N) (CommRingCat.of F))}
    (hk : k ∈ standardCompactPoints F N)
    {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}
    {D : CuspidalSpectralPresentation.{u, uQ} T} {D' : CuspidalSpectralPresentation.{u, uQ} T'}
    {S : Finset (FinitePlace F)} (hD : D.exceptional ⊆ S) (hD' : D'.exceptional ⊆ S)
    (Dd : CuspidalSpectralPresentation.{u, uQ} (dualRealization T')) (hDd : Dd.exceptional ⊆ S)
    (hψ : IsSection T T' (adjacentSwapRestriction F B j h hr ht φ k))
    (hsph : IsSphericalSectionOutside T T' S (adjacentSwapRestriction F B j h hr ht φ k)) :
    ∃ σ : ℝ, ∀ s : Fin B.length → ℂ, σ < (s ⟨j, Nat.lt_of_succ_lt h⟩ - s ⟨j + 1, h⟩).re →
      Integrable (blockSwapTwistedKernel (adjacentSwapRestriction F B j h hr ht φ k)
          (s ⟨j, Nat.lt_of_succ_lt h⟩ - s ⟨j + 1, h⟩) 1)
        (rectangleMeasure F (t + 1) (r + 1)) →
      (isIwasawaCompact_blockParabolic F B).intertwiningIntegral iU jV
          (permPoint (CommRingCat.of F) (B.blockPermutation (B.adjacentSwap j h))) φ
          (determinantParameter F B s) k =
        partialBlockSwapScalar D D' hD hD' (s ⟨j, Nat.lt_of_succ_lt h⟩ - s ⟨j + 1, h⟩) *
          ∫ Y in integralOutside F r t S,
            blockSwapTwistedKernel (adjacentSwapRestriction F B j h hr ht φ k)
              (s ⟨j, Nat.lt_of_succ_lt h⟩ - s ⟨j + 1, h⟩) 1 Y
            ∂rectangleMeasure F (t + 1) (r + 1) := by
  obtain ⟨σ, hσ⟩ :=
    blockSwapStandardIntegral_eq_partialBlockSwapScalar_mul hD hD' Dd hDd hψ hsph
  refine ⟨σ, fun s hs hint => ?_⟩
  have h1 := hσ (s ⟨j, Nat.lt_of_succ_lt h⟩ - s ⟨j + 1, h⟩) hs 1
    (fun w _ => by rw [map_one, map_one]; exact one_mem _) (by rw [map_one]; exact hint)
  rw [map_one, blockSwapSchemeSection_adjacentSwapRestriction] at h1
  rw [intertwiningIntegral_adjacentSwap_eq_blockSwapStandardIntegral B j h iU jV hU hV hUu hφ
    hφc s hr ht hk]
  exact h1

end Swap

end Langlands.Global.GeneralLinearIntertwiningLevi
