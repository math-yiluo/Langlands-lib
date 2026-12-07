import Langlands.Global.Factors.CuspidalPairTwistedSections
import Langlands.Global.GeneralLinearResidualBlockSwapStandardIntegral
import Langlands.Automorphic.GroupSchemeConstantTermConjugation
import Langlands.Global.AdelicIntertwiningParameterShift
import Langlands.Automorphic.CuspidalDeterminantMultiplier
import Langlands.Group.GL.BlockDeterminant

/-! # Determinant twists of block-parabolic intertwining integrals

For a block shape `B` of `GL_n`, the determinant of a block upper triangular matrix is the
product of the determinants of its diagonal blocks
(`Langlands.GeneralLinear.determinant_blockParabolic`). Hence the character parameter with the same
exponent `y` at every block determinant is the restriction of `y · det`, and its height power is
`g ↦ |det g|^y` on all of `GL_n(𝔸)`. Adding this parameter multiplies an intertwining integral
over a subgroup `V` with `|det| = 1` on `V(𝔸)` (for instance `V` unipotent) by `|det g|^y`. For
the two-block shape `blockShape r t`, the parameter with exponents `(s₁, s₂)` is `(s₁ - s₂) λ₁`
plus the parameter with the constant exponent `((r + 1) s₁ + (t + 1) s₂) / (r + t + 2)`, so the
standard block-swap integral at `(s₁, s₂)` is `|det g|^a` times the integral on the line
`(s₁ - s₂) λ₁`. See the paired Markdown.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField TensorProduct
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.GeneralLinearIntertwiningLevi

open Langlands.GeneralLinear (BlockShape)
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
open Langlands.Automorphic.GroupSchemeFunctions
open AdelicGroupPoints GeneralLinearGroupPoints AdelicBlockEisensteinGeometry
open AdelicBlockScalarSections AdelicBlockDeterminantCharacter

variable {F : Type u} [Field F] [NumberField F]

private local instance (d : ℕ) : IsAffine (groupScheme (Fin d) (CommRingCat.of F)).X.left :=
  isAffine_groupScheme (Fin d) (CommRingCat.of F)

private local instance (d : ℕ) (R : BlockShape d) :
    IsAffine (blockParabolicScheme (Fin d) (CommRingCat.of F) (blockShapeWeight R)).X.left :=
  blockParabolic_isAffine F R

private local instance (d : ℕ) :
    LocallyOfFiniteType (groupScheme (Fin d) (CommRingCat.of F)).X.hom :=
  let : Smooth (groupScheme (Fin d) (CommRingCat.of F)).X.hom :=
    smoothStatement (Fin d) (CommRingCat.of F)
  inferInstance

section Shift

variable {n : ℕ} (B : BlockShape n)

/-- On an adelic point `q` of the block parabolic, the logarithmic functional of `GL_n` at the
determinant character is the sum of the logarithmic functionals of `q` at the block determinant
characters. -/
theorem characterLog_map_determinantCharacter
    (q : AdelicGroupPoints F (blockParabolicScheme (Fin n) (CommRingCat.of F)
      (blockShapeWeight B))) :
    characterLog F (groupScheme (Fin n) (CommRingCat.of F))
        (map F _ _ (blockParabolicHom (Fin n) (CommRingCat.of F) (blockShapeWeight B)) q)
        (determinantCharacter (Fin n) (CommRingCat.of F)) =
      ∑ i, characterLog F _ q (parabolicBlockCharacter B (CommRingCat.of F) i) := by
  simp only [characterLog_parabolicBlockCharacter]
  rw [characterLog_apply, characterNorm_determinantCharacter]
  have h : determinantNorm F n (adelicHomeomorph F n
        (map F _ _ (blockParabolicHom (Fin n) (CommRingCat.of F) (blockShapeWeight B)) q)) =
      ∏ i, blockDeterminantNorm F B i (B.leviProjection (Adeles F)
        (blockParabolicPointsEquiv F B (CommAlgCat.of F (Adeles F)) q)) := by
    change IdeleAbsoluteValue.full F (AdelicGL.determinant F n _) =
      ∏ i, IdeleAbsoluteValue.full F (AdelicGL.determinant F (B.size i) _)
    rw [← map_prod]
    congr 1
    exact Langlands.GeneralLinear.determinant_blockParabolic B
      (blockParabolicPointsEquiv F B _ q)
  rw [h, Units.coe_prod, NNReal.coe_prod, Real.log_prod]
  intro i _
  exact (NNReal.coe_pos.2 (pos_iff_ne_zero.2 (Units.ne_zero _))).ne'

/-- The height power of the block parameter with the same exponent `y` at every block
determinant is `g ↦ |det g|^y`, written with the logarithmic functional of `GL_n` at the
determinant character. -/
theorem heightPower_determinantParameter_const (y : ℂ)
    (g : AdelicGroupPoints F (groupScheme (Fin n) (CommRingCat.of F))) :
    (isIwasawaCompact_blockParabolic F B).heightPower
        (determinantParameter F B (fun _ => y)) g =
      Complex.exp (y * (characterLog F _ g (determinantCharacter (Fin n) (CommRingCat.of F)) : ℂ))
    := by
  obtain ⟨q, k, hk, rfl⟩ := (isIwasawaCompact_blockParabolic F B).exists_eq g
  rw [IsIwasawaCompact.heightPower, (isIwasawaCompact_blockParabolic F B).height_eq hk rfl,
    characterLog_mul, characterLog_eq_zero_on_compactSubgroup F _ _
      (isIwasawaCompact_blockParabolic F B).isCompact hk, add_zero]
  rw [characterLog_map_determinantCharacter]
  simp only [determinantParameter, map_sum, LinearMap.sum_apply, complexParameterPairing_tmul,
    Complex.ofReal_sum, Finset.mul_sum]

/-- **Determinant shift of an intertwining integral.** Let `j : V → GL_n` be a closed subgroup on
whose adelic points the logarithmic functional at the determinant character vanishes, i.e.
`|det v| = 1`. Adding to `λ` the block parameter with the same exponent `y` at every block
determinant multiplies the intertwining integral `∫ φ_λ(w⁻¹ v g) dv` at `g` by `|det g|^y`. -/
theorem intertwiningIntegral_add_determinantParameter_const
    {U V : GroupScheme (Spec (CommRingCat.of F))} [IsAffine V.X.left]
    (iU : U ⟶ blockParabolicScheme (Fin n) (CommRingCat.of F) (blockShapeWeight B))
    (j : V ⟶ groupScheme (Fin n) (CommRingCat.of F)) [IsClosedImmersion j.hom.hom.left]
    (hj : ∀ u : AdelicGroupPoints F V,
      characterLog F _ (map F V _ j u) (determinantCharacter (Fin n) (CommRingCat.of F)) = 0)
    (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ (groupScheme (Fin n) (CommRingCat.of F)).X)
    (φ : AdelicGroupPoints F (groupScheme (Fin n) (CommRingCat.of F)) → ℂ)
    (lam : ComplexCharacterParameter F
      (blockParabolicScheme (Fin n) (CommRingCat.of F) (blockShapeWeight B)))
    (y : ℂ) (g : AdelicGroupPoints F (groupScheme (Fin n) (CommRingCat.of F))) :
    (isIwasawaCompact_blockParabolic F B).intertwiningIntegral iU j w φ
        (lam + determinantParameter F B (fun _ => y)) g =
      Complex.exp (y * (characterLog F _ g (determinantCharacter (Fin n) (CommRingCat.of F)) : ℂ)) *
        (isIwasawaCompact_blockParabolic F B).intertwiningIntegral iU j w φ lam g := by
  unfold IsIwasawaCompact.intertwiningIntegral
  rw [← MeasureTheory.integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  unfold IsIwasawaCompact.intertwiningIntegrand IsIwasawaCompact.parameterTwist
  obtain ⟨u, hu⟩ : ∃ u : AdelicGroupPoints F V, map F V _ j u =
      (Quotient.out x : AdelicSubgroupPoints.adelicPoints F _ (SubgroupFunctor.range j)).val :=
    (Quotient.out x : AdelicSubgroupPoints.adelicPoints F _ (SubgroupFunctor.range j)).property
  have hlog : characterLog F _ ((innerAdelicPoint F _ w)⁻¹ *
      (Quotient.out x : AdelicSubgroupPoints.adelicPoints F _ (SubgroupFunctor.range j)).val * g)
        (determinantCharacter (Fin n) (CommRingCat.of F)) =
      characterLog F _ g (determinantCharacter (Fin n) (CommRingCat.of F)) := by
    rw [characterLog_mul, characterLog_mul, ← hu, innerAdelicPoint_eq_rational, ← map_inv,
      characterLog_rational, zero_add, AddMonoidHom.add_apply, hj, zero_add]
  rw [IsIwasawaCompact.heightPower_add', heightPower_determinantParameter_const B y, hlog]
  ring

/-- The vanishing hypothesis of `intertwiningIntegral_add_determinantParameter_const` holds for
every closed subgroup `j : V → GL_n` with `V` unipotent. -/
theorem characterLog_determinantCharacter_of_isUnipotent
    {V : GroupScheme (Spec (CommRingCat.of F))} (hV : IsUnipotent V)
    (j : V ⟶ groupScheme (Fin n) (CommRingCat.of F)) (u : AdelicGroupPoints F V) :
    characterLog F _ (map F V _ j u) (determinantCharacter (Fin n) (CommRingCat.of F)) = 0 := by
  rw [characterLog_map, characterLog_eq_zero_of_isUnipotent hV, map_zero]
  rfl

end Shift

section TwoBlock

open CuspidalPairEisenstein GeneralLinearResidual

variable (r t : ℕ)

/-- The average `((r + 1) s₁ + (t + 1) s₂) / (r + t + 2)` of the exponents `s₁, s₂`, weighted by
the block sizes `r + 1, t + 1`. -/
def ambientExponent (s₁ s₂ : ℂ) : ℂ :=
  (((r + 1 : ℕ) : ℂ) * s₁ + ((t + 1 : ℕ) : ℂ) * s₂) / ((r + t + 2 : ℕ) : ℂ)

omit [NumberField F] in
variable (F) in
/-- For the two-block shape `(r + 1, t + 1)`, the parameter with exponents `(s₁, s₂)` at the block
determinants is `(s₁ - s₂) λ₁` plus the parameter with the constant exponent
`ambientExponent r t s₁ s₂`. -/
theorem determinantParameter_two_eq (s₁ s₂ : ℂ) :
    determinantParameter F (blockShape r t) ![s₁, s₂] =
      (s₁ - s₂) • lineParameter F r t +
        determinantParameter F (blockShape r t) (fun _ => ambientExponent r t s₁ s₂) := by
  have hsum : ∀ f : Fin (blockShape r t).length → ComplexCharacterParameter F
      (blockParabolicScheme (Fin (r + t + 2)) (CommRingCat.of F)
        (blockShapeWeight (blockShape r t))),
      ∑ i, f i = f (firstBlock r t) + f (secondBlock r t) := fun f => Fin.sum_univ_two f
  have hN : ((r + t + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [determinantParameter, determinantParameter, hsum, hsum, lineParameter, smul_add,
    TensorProduct.smul_tmul', TensorProduct.smul_tmul', add_add_add_comm, ← TensorProduct.add_tmul,
    ← TensorProduct.add_tmul]
  have h1 : (![s₁, s₂] : Fin (blockShape r t).length → ℂ) (firstBlock r t) = s₁ := rfl
  have h2 : (![s₁, s₂] : Fin (blockShape r t).length → ℂ) (secondBlock r t) = s₂ := rfl
  rw [h1, h2]
  congr 2
  · rw [ambientExponent, smul_eq_mul]
    field_simp
    push_cast
    ring
  · rw [ambientExponent, smul_eq_mul]
    field_simp
    push_cast
    ring

end TwoBlock

section BlockSwap

open CuspidalPairEisenstein GeneralLinearResidual

variable {r t : ℕ}

private local instance :
    IsAffine (blockUnipotentScheme (Fin (r + t + 2)) (CommRingCat.of F)
      (Langlands.GeneralLinear.twoBlockWeight (hba_blockSwap r t))).X.left :=
  let : IsAffineHom (blockUnipotentScheme (Fin (r + t + 2)) (CommRingCat.of F)
      (Langlands.GeneralLinear.twoBlockWeight (hba_blockSwap r t))).X.hom :=
    (isClosedSubgroup_blockUnipotentHom (Fin (r + t + 2)) (CommRingCat.of F)
      (Langlands.GeneralLinear.twoBlockWeight (hba_blockSwap r t))).isAffineHom
  isAffine_of_isAffineHom (blockUnipotentScheme (Fin (r + t + 2)) (CommRingCat.of F)
    (Langlands.GeneralLinear.twoBlockWeight (hba_blockSwap r t))).X.hom

private local instance :
    IsClosedImmersion (blockUnipotentHom (Fin (r + t + 2)) (CommRingCat.of F)
      (Langlands.GeneralLinear.twoBlockWeight (hba_blockSwap r t))).hom.hom.left :=
  isClosedSubgroup_blockUnipotentHom (Fin (r + t + 2)) (CommRingCat.of F)
    (Langlands.GeneralLinear.twoBlockWeight (hba_blockSwap r t))

/-- On the adelic points of the two-block unipotent subgroup of `GL_N`, `N = r + t + 2`, with
block sizes `(t + 1, r + 1)`, the logarithmic functional at the determinant character vanishes:
these points are the matrices `[[1, Y], [0, 1]]`, of determinant `1`. -/
theorem characterLog_determinantCharacter_twoBlockUnipotent
    (u : AdelicGroupPoints F (blockUnipotentScheme (Fin (r + t + 2)) (CommRingCat.of F)
      (Langlands.GeneralLinear.twoBlockWeight (hba_blockSwap r t)))) :
    characterLog F _ (map F _ _ (blockUnipotentHom (Fin (r + t + 2)) (CommRingCat.of F)
        (Langlands.GeneralLinear.twoBlockWeight (hba_blockSwap r t))) u)
      (determinantCharacter (Fin (r + t + 2)) (CommRingCat.of F)) = 0 := by
  have hmem : map F _ _ (blockUnipotentHom (Fin (r + t + 2)) (CommRingCat.of F)
        (Langlands.GeneralLinear.twoBlockWeight (hba_blockSwap r t))) u ∈
      AdelicSubgroupPoints.adelicPoints F _
        (GeneralLinearBlockUnipotent.subgroup F (hba_blockSwap r t)) := by
    rw [GeneralLinearBlockUnipotent.subgroup, ← (isRepresentedBy_blockUnipotent
      (n := Fin (r + t + 2)) (R := CommRingCat.of F)
      (e := Langlands.GeneralLinear.twoBlockWeight (hba_blockSwap r t))).2]
    exact ⟨u, rfl⟩
  let v : AdelicSubgroupPoints.adelicPoints F _
      (GeneralLinearBlockUnipotent.subgroup F (hba_blockSwap r t)) := ⟨_, hmem⟩
  have hmat : adelicHomeomorph F (r + t + 2) v.val =
      Langlands.GeneralLinear.blockUnipotent (hba_blockSwap r t) (Multiplicative.toAdd
        (GeneralLinearBlockUnipotent.adelicCoordinates F (hba_blockSwap r t) v)) := by
    conv_lhs => rw [← (GeneralLinearBlockUnipotent.adelicCoordinates F
      (hba_blockSwap r t)).symm_apply_apply v]
    exact MulEquiv.apply_symm_apply (affinePointsEquiv (Fin (r + t + 2)) (CommRingCat.of F)
      (CommAlgCat.of F (Adeles F))) _
  rw [characterLog_apply, characterNorm_determinantCharacter]
  change Real.log ((determinantNorm F _ (adelicHomeomorph F (r + t + 2) v.val) : NNReal) : ℝ) = 0
  rw [hmat]
  change Real.log ((IdeleAbsoluteValue.full F (Langlands.GeneralLinear.determinant
    (Langlands.GeneralLinear.blockUnipotent _ _)) : NNReal) : ℝ) = 0
  rw [Langlands.GeneralLinear.determinant_blockUnipotent, map_one]
  simp

/-- **Ambient shift of the standard block-swap integral.** For the two-block shape
`(r + 1, t + 1)` of `GL_N`, the standard block-swap integral at the parameter with exponents
`(s₁, s₂)` at the two block determinants is `|det g|^a` times the integral on the line
`(s₁ - s₂) λ₁`, where `a = ambientExponent r t s₁ s₂`. -/
theorem blockSwapStandardIntegral_determinantParameter
    (f : AdelicGroupPoints F (groupScheme (Fin (r + t + 2)) (CommRingCat.of F)) → ℂ)
    (s₁ s₂ : ℂ) (g : AdelicGroupPoints F (groupScheme (Fin (r + t + 2)) (CommRingCat.of F))) :
    blockSwapStandardIntegral F r t f (determinantParameter F (blockShape r t) ![s₁, s₂]) g =
      Complex.exp (ambientExponent r t s₁ s₂ *
          (characterLog F _ g (determinantCharacter (Fin (r + t + 2)) (CommRingCat.of F)) : ℂ)) *
        blockSwapStandardIntegral F r t f ((s₁ - s₂) • lineParameter F r t) g := by
  rw [determinantParameter_two_eq]
  exact intertwiningIntegral_add_determinantParameter_const (blockShape r t) _ _
    characterLog_determinantCharacter_twoBlockUnipotent _ _ _ _ _

end BlockSwap

end Langlands.Global.GeneralLinearIntertwiningLevi
