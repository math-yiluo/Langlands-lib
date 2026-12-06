import Langlands.Global.GeneralLinearResidualBlockSwapScheme

/-! # The block-swap intertwining integral for the standard unipotent inclusions

The group-scheme block-swap intertwining integral on `GL_N`, `N = r + t + 2`, taken with the
scheme inclusion of the unipotent radical of the block parabolic of `blockShape r t` and the
scheme inclusion of the two-block unipotent subgroup with block sizes `(t + 1, r + 1)`. These
inclusions satisfy the range hypotheses of
`exists_intertwiningIntegral_blockSwap_eq_partialBlockSwapScalar_mul`, so on the line `s λ₁` the
integral of a spherical cuspidal-pair section is the partial pair Euler-product quotient times the
integral of the ordinary twisted kernel over the matrices integral outside a finite set of places.
See the paired Markdown. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
open Langlands.GeneralLinear (twoBlockWeight)
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global.AdelicGroupPoints
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u uQ

namespace Langlands.Global.GeneralLinearResidual

open CuspidalPairEisenstein CuspidalPairEisenstein.OpenCellExhaustion
open Automorphic (CuspidalOperatorRealization CuspidalSpectralPresentation)
open FiniteAdelicGL (localIntegral)
open RankinSelbergGlobal (rectangleMeasure)

variable {F : Type u} [Field F] [NumberField F] {r t : ℕ}

local notation "N" => r + t + 2
local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)

private local instance blockSwapStandardAffine (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  isAffine_groupScheme (Fin n) (CommRingCat.of F)

private local instance blockSwapStandardSmooth (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  smoothStatement (Fin n) (CommRingCat.of F)

private local instance blockSwapStandardParabolicAffine :
    IsAffine (blockParabolicScheme (Fin N) (CommRingCat.of F)
      (blockShapeWeight (blockShape r t))).X.left :=
  AdelicBlockEisensteinGeometry.blockParabolic_isAffine F (blockShape r t)

private local instance blockSwapStandardParabolicClosed :
    IsClosedImmersion (blockParabolicHom (Fin N) (CommRingCat.of F)
      (blockShapeWeight (blockShape r t))).hom.hom.left :=
  isClosedSubgroup_blockParabolicHom (Fin N) (CommRingCat.of F)
    (blockShapeWeight (blockShape r t))

/-- The upper two-block unipotent subgroup of `GL_N` with block sizes `(r + 1, t + 1)` is the
unipotent radical of the scheme block parabolic of `blockShape r t`: the two weights order the
coordinates in the same way, since `blockShapeWeight (blockShape r t) = twoBlockWeight - 1`. -/
theorem blockUnipotent_twoBlockWeight_eq_blockShapeWeight (R : CommRingCat.{u}) :
    blockUnipotent (Fin N) R (twoBlockWeight (hab_blockSwap r t)) =
      blockUnipotent (Fin N) R (blockShapeWeight (blockShape r t)) := by
  have h0 (a : Fin (r + 1)) : (blockShape r t).index (0 : Fin 2) a =
      (finSumFinEquiv.trans (finCongr (hab_blockSwap r t))) (Sum.inl a) := by
    apply Fin.ext
    change ((Shahidi.twoBlocks (r + 1) (t + 1) (Nat.succ_pos r) (Nat.succ_pos t)).index 0
      a).val = a.val
    rw [Shahidi.twoBlocks_index_first]
    rfl
  have h1 (b : Fin (t + 1)) : (blockShape r t).index (1 : Fin 2) b =
      (finSumFinEquiv.trans (finCongr (hab_blockSwap r t))) (Sum.inr b) := by
    apply Fin.ext
    change ((Shahidi.twoBlocks (r + 1) (t + 1) (Nat.succ_pos r) (Nat.succ_pos t)).index 1
      b).val = r + 1 + b.val
    rw [Shahidi.twoBlocks_index_second]
    rfl
  have key (k : Fin N) :
      blockShapeWeight (blockShape r t) k = twoBlockWeight (hab_blockSwap r t) k - 1 := by
    obtain ⟨p, rfl⟩ := (finSumFinEquiv.trans (finCongr (hab_blockSwap r t))).surjective k
    rcases p with a | b
    · rw [Langlands.GeneralLinear.twoBlockWeight_inl, ← h0 a, blockShapeWeight_index]
      simp
    · rw [Langlands.GeneralLinear.twoBlockWeight_inr, ← h1 b, blockShapeWeight_index]
      simp
      rfl
  apply le_antisymm
  · apply blockUnipotent_le_of_le
    intro i j h
    rw [key, key] at h
    omega
  · apply blockUnipotent_le_of_le
    intro i j h
    rw [key, key]
    omega

omit [NumberField F] in
/-- The scheme inclusion of the unipotent radical of the block parabolic has the upper
two-block unipotent subgroup with block sizes `(r + 1, t + 1)` as its image in `GL_N`. -/
theorem range_blockUnipotentInclusion_comp :
    SubgroupFunctor.range (AdelicBlockEisensteinGeometry.blockUnipotentInclusion F
        (blockShape r t) ≫
      blockParabolicHom (Fin N) (CommRingCat.of F) (blockShapeWeight (blockShape r t))) =
      blockUnipotent (Fin N) (CommRingCat.of F) (twoBlockWeight (hab_blockSwap r t)) := by
  rw [AdelicBlockEisensteinGeometry.blockUnipotentInclusion_comp,
    (isRepresentedBy_blockUnipotent (n := Fin N) (R := CommRingCat.of F)
      (e := blockShapeWeight (blockShape r t))).2,
    blockUnipotent_twoBlockWeight_eq_blockShapeWeight]

private local instance blockSwapStandardTargetAffine :
    IsAffine (blockUnipotentScheme (Fin N) (CommRingCat.of F)
      (twoBlockWeight (hba_blockSwap r t))).X.left :=
  let : IsAffineHom (blockUnipotentScheme (Fin N) (CommRingCat.of F)
      (twoBlockWeight (hba_blockSwap r t))).X.hom :=
    (isClosedSubgroup_blockUnipotentHom (Fin N) (CommRingCat.of F)
      (twoBlockWeight (hba_blockSwap r t))).isAffineHom
  isAffine_of_isAffineHom (blockUnipotentScheme (Fin N) (CommRingCat.of F)
    (twoBlockWeight (hba_blockSwap r t))).X.hom

private local instance blockSwapStandardTargetClosed :
    IsClosedImmersion (blockUnipotentHom (Fin N) (CommRingCat.of F)
      (twoBlockWeight (hba_blockSwap r t))).hom.hom.left :=
  isClosedSubgroup_blockUnipotentHom (Fin N) (CommRingCat.of F)
    (twoBlockWeight (hba_blockSwap r t))

variable (F r t) in
/-- The group-scheme block-swap intertwining integral of `f` at the parameter `lam` and the point
`g`, for the Iwasawa decomposition of the block parabolic of `blockShape r t`, the scheme
inclusion of its unipotent radical and the scheme inclusion of the two-block unipotent subgroup
with block sizes `(t + 1, r + 1)`. -/
def blockSwapStandardIntegral (f : AdelicGroupPoints F GLG → ℂ)
    (lam : ComplexCharacterParameter F (blockParabolicScheme (Fin N) (CommRingCat.of F)
      (blockShapeWeight (blockShape r t))))
    (g : AdelicGroupPoints F GLG) : ℂ :=
  (AdelicBlockEisensteinGeometry.isIwasawaCompact_blockParabolic F
      (blockShape r t)).intertwiningIntegral
    (AdelicBlockEisensteinGeometry.blockUnipotentInclusion F (blockShape r t))
    (blockUnipotentHom (Fin N) (CommRingCat.of F) (twoBlockWeight (hba_blockSwap r t)))
    (blockSwapPoint (F := F) (hab_blockSwap r t)) f lam g

private local instance blockSwapStandardMatMeasurable :
    MeasurableSpace (Matrix (Fin (t + 1)) (Fin (r + 1)) (Adeles F)) := borel _

private local instance blockSwapStandardMatBorel :
    BorelSpace (Matrix (Fin (t + 1)) (Fin (r + 1)) (Adeles F)) := ⟨rfl⟩

/-- `exists_intertwiningIntegral_blockSwap_eq_partialBlockSwapScalar_mul` for the scheme
inclusion of the unipotent radical of the block parabolic and the scheme inclusion of the
two-block unipotent subgroup with block sizes `(t + 1, r + 1)`: on a right half-plane, the
standard block-swap integral of the transported section on the line `s λ₁` at a point integral
outside `S` with integrable kernel is the partial pair Euler-product quotient times the integral
of the ordinary twisted kernel over the matrices integral outside `S`. -/
theorem blockSwapStandardIntegral_eq_partialBlockSwapScalar_mul
    [CompactSpace (AdeleQuotient F)]
    {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}
    {φ : AdelicGL F N → ℂ}
    {D : CuspidalSpectralPresentation.{u, uQ} T} {D' : CuspidalSpectralPresentation.{u, uQ} T'}
    {S : Finset (FinitePlace F)} (hD : D.exceptional ⊆ S) (hD' : D'.exceptional ⊆ S)
    (Dd : CuspidalSpectralPresentation.{u, uQ} (dualRealization T')) (hDd : Dd.exceptional ⊆ S)
    (hφ : IsSection T T' φ) (hsph : IsSphericalSectionOutside T T' S φ) :
    ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → ∀ g : AdelicGroupPoints F GLG,
      (∀ w ∉ S, Oneplace.comp F N w (GeneralLinearGroupPoints.adelicHomeomorph F N g) ∈
        localIntegral F N w) →
      Integrable (blockSwapTwistedKernel φ s (GeneralLinearGroupPoints.adelicHomeomorph F N g))
        (rectangleMeasure F (t + 1) (r + 1)) →
      blockSwapStandardIntegral F r t (blockSwapSchemeSection F r t φ)
          (s • lineParameter F r t) g =
        partialBlockSwapScalar D D' hD hD' s *
          ∫ Y in integralOutside F r t S,
            blockSwapTwistedKernel φ s (GeneralLinearGroupPoints.adelicHomeomorph F N g) Y
              ∂rectangleMeasure F (t + 1) (r + 1) :=
  exists_intertwiningIntegral_blockSwap_eq_partialBlockSwapScalar_mul hD hD' Dd hDd hφ hsph
    _ _ range_blockUnipotentInclusion_comp
    (isRepresentedBy_blockUnipotent (n := Fin N) (R := CommRingCat.of F)
      (e := twoBlockWeight (hba_blockSwap r t))).2

end Langlands.Global.GeneralLinearResidual
