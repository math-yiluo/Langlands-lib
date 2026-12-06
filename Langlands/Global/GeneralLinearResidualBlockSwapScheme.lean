import Langlands.Global.GeneralLinearResidualBlockSwapTwistedLocalLaws
import Langlands.Global.GeneralLinearResidualBlockSwapMatrixIntegral
import Langlands.Global.Factors.CuspidalPairSchemeSeries

/-! # The group-scheme block-swap integral as the ordinary twisted kernel integral

On the adelic points of the group scheme `GL_N`, `N = r + t + 2`, the block-swap intertwining
integral of a transported section on the line `s λ₁` is the integral of the ordinary twisted
kernel `Y ↦ φ_s(w u'(Y) g)` over the adelic `(t + 1) × (r + 1)` matrices. With the local laws of
that kernel, it is the partial pair Euler-product quotient times the integral over the matrices
integral outside a finite set of places. See the paired Markdown. -/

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

private local instance blockSwapSchemeAffine (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  isAffine_groupScheme (Fin n) (CommRingCat.of F)

private local instance blockSwapSchemeSmooth (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  smoothStatement (Fin n) (CommRingCat.of F)

/-- The block sizes `(r + 1, t + 1)` of the upper parabolic add up to `N`. -/
theorem hab_blockSwap (r t : ℕ) : (r + 1) + (t + 1) = r + t + 2 := by omega

/-- The exchanged block sizes `(t + 1, r + 1)` add up to `N`. -/
theorem hba_blockSwap (r t : ℕ) : (t + 1) + (r + 1) = r + t + 2 := by omega

/-- The adelic point of the two-block unipotent subgroup with block sizes `(t + 1, r + 1)` and
coordinates `Y` has the matrix `u'(Y) = [[I_(t+1), Y], [0, I_(r+1)]]`. -/
theorem adelicHomeomorph_adelicCoordinates_symm
    (Y : Matrix (Fin (t + 1)) (Fin (r + 1)) (Adeles F)) :
    GeneralLinearGroupPoints.adelicHomeomorph F N
        ((GeneralLinearBlockUnipotent.adelicCoordinates F (hba_blockSwap r t)).symm
          (Multiplicative.ofAdd Y)).val =
      openCellUnipotent F r t Y := by
  have h1 : GeneralLinearGroupPoints.adelicHomeomorph F N
        ((GeneralLinearBlockUnipotent.adelicCoordinates F (hba_blockSwap r t)).symm
          (Multiplicative.ofAdd Y)).val =
      Langlands.GeneralLinear.blockUnipotent (hba_blockSwap r t) Y :=
    MulEquiv.apply_symm_apply (affinePointsEquiv (Fin N) (CommRingCat.of F)
      (CommAlgCat.of F (Adeles F))) _
  rw [h1]
  apply Units.ext
  ext k l
  rfl

/-- The adelic point of the rational permutation point of `w` has the permutation matrix
`permGL (Adeles F) w`, whose `(a, b)` entry is `1` if `a = w b` and `0` otherwise. -/
theorem adelicHomeomorph_innerAdelicPoint_permPoint (n : ℕ)
    (w : Equiv.Perm (Fin n)) :
    GeneralLinearGroupPoints.adelicHomeomorph F n
        (innerAdelicPoint F (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F))
          (permPoint (CommRingCat.of F) w)) = permGL (Adeles F) w := by
  change affinePointsEquiv (Fin n) (CommRingCat.of F) (CommAlgCat.of F (Adeles F)) _ = _
  rw [affinePointsEquiv_eq_map_pointsEquiv, pointsEquiv_constantPoint_permPoint]
  exact map_permGL _ w

/-- The permutation exchanging the blocks, sending `i < t + 1` to `r + 1 + i` and `t + 1 + j`
to `j`, is the permutation of the open-cell Weyl element. -/
theorem blockSwap_eq_openCellPermutation (j : Fin N) :
    Langlands.Automorphic.blockSwap (hab_blockSwap r t) j = openCellPermutation r t j := by
  obtain ⟨p, rfl⟩ := (Langlands.Automorphic.blockEquiv
    ((Nat.add_comm (t + 1) (r + 1)).trans (hab_blockSwap r t))).surjective j
  have hs : Langlands.Automorphic.blockSwap (hab_blockSwap r t)
      (Langlands.Automorphic.blockEquiv
        ((Nat.add_comm (t + 1) (r + 1)).trans (hab_blockSwap r t)) p) =
      Langlands.Automorphic.blockEquiv (hab_blockSwap r t) p.swap := by
    simp [Langlands.Automorphic.blockSwap]
  apply Fin.ext
  rw [hs, openCellPermutation_val]
  rcases p with x | x
  · have := x.2
    simp [Langlands.Automorphic.blockEquiv, this]
  · have := x.2
    simp [Langlands.Automorphic.blockEquiv]
    omega

/-- The inverse of the block-swap point is the matrix `w` of the open cell. -/
theorem adelicHomeomorph_blockSwapPoint_inv :
    GeneralLinearGroupPoints.adelicHomeomorph F N
        (innerAdelicPoint F GLG (blockSwapPoint (F := F) (hab_blockSwap r t)))⁻¹ =
      openCellWeyl F r t := by
  rw [map_inv, blockSwapPoint, adelicHomeomorph_innerAdelicPoint_permPoint,
    openCellWeyl_eq_permutation]
  apply Units.ext
  ext i j
  change permMatrix (Adeles F) (Langlands.Automorphic.blockSwap (hab_blockSwap r t))⁻¹⁻¹ i j = _
  rw [GeneralLinear.permutation_entry, inv_inv]
  simp only [permMatrix, Matrix.of_apply, blockSwap_eq_openCellPermutation]
  exact if_congr eq_comm rfl rfl

private local instance blockSwapSchemeParabolicAffine :
    IsAffine (blockParabolicScheme (Fin N) (CommRingCat.of F)
      (blockShapeWeight (blockShape r t))).X.left :=
  AdelicBlockEisensteinGeometry.blockParabolic_isAffine F (blockShape r t)

private local instance blockSwapSchemeParabolicClosed :
    IsClosedImmersion (blockParabolicHom (Fin N) (CommRingCat.of F)
      (blockShapeWeight (blockShape r t))).hom.hom.left :=
  isClosedSubgroup_blockParabolicHom (Fin N) (CommRingCat.of F)
    (blockShapeWeight (blockShape r t))

variable (F r t) in
/-- The function on the adelic points of the group scheme `GL_N` corresponding to a function
on the adelic matrix group `GL_N(𝔸)`. -/
def blockSwapSchemeSection (φ : AdelicGL F N → ℂ) : AdelicGroupPoints F GLG → ℂ :=
  fun g => φ (GeneralLinearGroupPoints.adelicHomeomorph F N g)

/-- The group-scheme block-swap integrand on the line `s λ₁` is the ordinary twisted kernel
`Y ↦ φ_s(w u'(Y) g)`. -/
theorem blockSwapMatrixIntegrand_eq_blockSwapTwistedKernel (φ : AdelicGL F N → ℂ) (s : ℂ)
    (g : AdelicGroupPoints F GLG) (Y : Matrix (Fin (t + 1)) (Fin (r + 1)) (Adeles F)) :
    blockSwapMatrixIntegrand (hab_blockSwap r t)
        (AdelicBlockEisensteinGeometry.isIwasawaCompact_blockParabolic F
          (blockShape r t)) (hba_blockSwap r t)
        (blockSwapSchemeSection F r t φ) (s • lineParameter F r t) g Y =
      blockSwapTwistedKernel φ s (GeneralLinearGroupPoints.adelicHomeomorph F N g) Y := by
  simp only [blockSwapMatrixIntegrand, IsIwasawaCompact.parameterTwist, blockSwapTwistedKernel,
    Oneplace.twisted, blockSwapSchemeSection]
  rw [← heightPower_eq_schemeHeightPower, map_mul, map_mul, adelicHomeomorph_blockSwapPoint_inv,
    adelicHomeomorph_adelicCoordinates_symm]

private local instance blockSwapSchemeMatMeasurable :
    MeasurableSpace (Matrix (Fin (t + 1)) (Fin (r + 1)) (Adeles F)) := borel _

private local instance blockSwapSchemeMatBorel :
    BorelSpace (Matrix (Fin (t + 1)) (Fin (r + 1)) (Adeles F)) := ⟨rfl⟩

/-- For a cuspidal-pair section `φ` spherical outside `S`, the group-scheme block-swap
intertwining integral of the transported section on the line `s λ₁`, for `Re s` large, is the
partial pair Euler-product quotient times the integral of the ordinary twisted kernel over the
matrices integral outside `S`, whenever that kernel is integrable and the point is integral
outside `S`. -/
theorem exists_intertwiningIntegral_blockSwap_eq_partialBlockSwapScalar_mul
    [CompactSpace (AdeleQuotient F)]
    {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}
    {φ : AdelicGL F N → ℂ}
    {D : CuspidalSpectralPresentation.{u, uQ} T} {D' : CuspidalSpectralPresentation.{u, uQ} T'}
    {S : Finset (FinitePlace F)} (hD : D.exceptional ⊆ S) (hD' : D'.exceptional ⊆ S)
    (Dd : CuspidalSpectralPresentation.{u, uQ} (dualRealization T')) (hDd : Dd.exceptional ⊆ S)
    (hφ : IsSection T T' φ) (hsph : IsSphericalSectionOutside T T' S φ)
    {U V : GroupScheme (Spec (CommRingCat.of F))}
    (iU : U ⟶ blockParabolicScheme (Fin N) (CommRingCat.of F) (blockShapeWeight (blockShape r t)))
    (j : V ⟶ GLG) [IsAffine V.X.left] [IsClosedImmersion j.hom.hom.left]
    (hU : SubgroupFunctor.range (iU ≫ blockParabolicHom (Fin N) (CommRingCat.of F)
        (blockShapeWeight (blockShape r t))) =
      blockUnipotent (Fin N) (CommRingCat.of F) (twoBlockWeight (hab_blockSwap r t)))
    (hV : SubgroupFunctor.range j =
      blockUnipotent (Fin N) (CommRingCat.of F) (twoBlockWeight (hba_blockSwap r t))) :
    ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → ∀ g : AdelicGroupPoints F GLG,
      (∀ w ∉ S, Oneplace.comp F N w (GeneralLinearGroupPoints.adelicHomeomorph F N g) ∈
        localIntegral F N w) →
      Integrable (blockSwapTwistedKernel φ s (GeneralLinearGroupPoints.adelicHomeomorph F N g))
        (rectangleMeasure F (t + 1) (r + 1)) →
      (AdelicBlockEisensteinGeometry.isIwasawaCompact_blockParabolic F
          (blockShape r t)).intertwiningIntegral iU j
          (blockSwapPoint (F := F) (hab_blockSwap r t)) (blockSwapSchemeSection F r t φ)
          (s • lineParameter F r t) g =
        partialBlockSwapScalar D D' hD hD' s *
          ∫ Y in integralOutside F r t S,
            blockSwapTwistedKernel φ s (GeneralLinearGroupPoints.adelicHomeomorph F N g) Y
              ∂rectangleMeasure F (t + 1) (r + 1) := by
  obtain ⟨σ, hσ⟩ :=
    exists_integral_blockSwapTwistedKernel_eq_partialBlockSwapScalar_mul hD hD' Dd hDd hφ hsph
  refine ⟨σ, fun s hs g hg hint => ?_⟩
  rw [intertwiningIntegral_blockSwap_matrix (hab_blockSwap r t) iU j _ (hba_blockSwap r t) hU hV]
  simp only [blockSwapMatrixIntegrand_eq_blockSwapTwistedKernel]
  exact hσ s hs _ hg _ hint

end Langlands.Global.GeneralLinearResidual
