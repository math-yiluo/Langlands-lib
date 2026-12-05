import Langlands.Global.GeneralLinearStandardFamilyCompact
import Langlands.Global.AdelicBlockParabolicCharacters
import Langlands.Global.Factors.CuspidalPairLeviCoordinates
import Langlands.Global.Factors.CuspidalPairLineRegularity
import Langlands.Global.AdelicGLSplitCentreQuotient
import Langlands.Global.AdelicGLDeterminantNormOne
import Langlands.Global.AdelicParabolicSpectrum
import Langlands.Global.AdelicRelativeSplitIntegral
import Langlands.Representation.Parabolic.FlattenedRefinementModulusCalculation

/-! # Block determinant heights for the standard parabolic family of `GL_n`

For a block shape `B` of `n`, the standard parabolic `P = (family F n).P (blockIndex F n B)` of
the standard parabolic family of the group scheme `GL_n` carries the block determinant
characters `blockCharacter F B j`. Their logarithmic functionals are the logarithms of the
normalized idelic norms of the determinants of the diagonal blocks, and they compute the Iwasawa
height of `P`. The centred combinations `relativeBlockParameter F B j` lie in the relative
parameter space of `P`, and they detect the logarithmic functional of the points of the relative
positive split subgroup. -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField TensorProduct
open scoped CategoryTheory.MonObj NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.GeneralLinearStandardFamily

open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear AdelicGroupPoints
  GeneralLinearGroupPoints AdelicBlockEisensteinGeometry AdelicBlockDeterminantCharacter
  PositiveRealTorus
open Langlands.GeneralLinear (BlockShape)

variable (F : Type) [Field F] [NumberField F] {n : ℕ} (B : BlockShape n)

local notation "𝕜" => CommRingCat.of F
local notation "GLG" => groupScheme (Fin n) 𝕜
local notation "wt" => blockShapeWeight B
local notation "PB" => blockParabolicScheme (Fin n) 𝕜 wt
local notation "MB" => blockLeviScheme (Fin n) 𝕜 wt
local notation "pB" => blockParabolicHom (Fin n) 𝕜 wt
local notation "lB" => blockLeviInclusion F B
local notation "J" => blockIndex F n B
local notation "P" => StandardParabolicFamily.P (family F n) (blockIndex F n B)
local notation "M" => StandardParabolicFamily.M (family F n) (blockIndex F n B)
local notation "p" => StandardParabolicFamily.p (family F n) (blockIndex F n B)
local notation "l" => StandardParabolicFamily.l (family F n) (blockIndex F n B)

private local instance blockHeightsGLAffine : IsAffine (GLG).X.left :=
  isAffine_groupScheme (Fin n) _
private local instance blockHeightsGLFiniteType : LocallyOfFiniteType (GLG).X.hom :=
  have := (isConnectedReductive_generalLinear F (Fin n)).smooth
  inferInstance
private local instance blockHeightsParabolicAffine : IsAffine (PB).X.left :=
  blockParabolic_isAffine F B
private local instance blockHeightsParabolicFiniteType : LocallyOfFiniteType (PB).X.hom :=
  IsClosedSubgroup.locallyOfFiniteType (isClosedSubgroup_blockParabolicHom (Fin n) 𝕜 wt)
private local instance blockHeightsLeviAffine : IsAffine (MB).X.left :=
  have := (blockLevi_isConnectedReductive F B).isAffineHom
  isAffine_of_isAffineHom (MB).X.hom
private local instance blockHeightsLeviFiniteType : LocallyOfFiniteType (MB).X.hom :=
  have := (blockLevi_isConnectedReductive F B).smooth
  inferInstance

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

section Isomorphisms

/-- The standard parabolic of the block index is isomorphic to the scheme block parabolic, over
`GL_n`. -/
def parabolicIso : P ≅ PB :=
  ((family F n).isCompatible J).parabolic.isClosedSubgroup.sourceIsoOfRangeEq
    (isClosedSubgroup_blockParabolicHom (Fin n) 𝕜 wt) (by
      rw [range_p_blockIndex, (isRepresentedBy_blockParabolic (n := Fin n) (R := 𝕜) (e := wt)).2,
        blockParabolic_blockShapeWeight])

omit [NumberField F] in
theorem parabolicIso_hom_comp : (parabolicIso F B).hom ≫ pB = p :=
  IsClosedSubgroup.sourceIsoOfRangeEq_hom_comp _ _ _

omit [NumberField F] in
private theorem isClosedSubgroup_lB_comp_pB : IsClosedSubgroup (lB ≫ pB) := by
  rw [blockLeviInclusion_comp]
  exact isClosedSubgroup_blockLeviHom (Fin n) 𝕜 wt

/-- The standard Levi of the block index is isomorphic to the scheme block Levi, over `GL_n`. -/
def leviIso : M ≅ MB :=
  (((family F n).isCompatible J).levi.isClosedSubgroup.comp
    ((family F n).isCompatible J).parabolic.isClosedSubgroup).sourceIsoOfRangeEq
    (isClosedSubgroup_lB_comp_pB F B) (by
      rw [range_l_comp_p_blockIndex, blockLeviInclusion_comp,
        (isRepresentedBy_blockLevi (n := Fin n) (R := 𝕜) (e := wt)).2, blockLevi_blockShapeWeight])

omit [NumberField F] in
theorem leviIso_hom_comp : (leviIso F B).hom ≫ lB ≫ pB = l ≫ p :=
  IsClosedSubgroup.sourceIsoOfRangeEq_hom_comp _ _ _

/-- The scheme block Levi coordinates of the image of a point of the standard Levi are its
blocks. -/
theorem matrixLeviPoint_leviIso (m : AdelicGroupPoints F M) :
    matrixLeviPoint F B (map F M MB (leviIso F B).hom m) = leviPointsHom B m := by
  apply B.leviEmbedding_injective (Adeles F)
  rw [leviEmbedding_leviPointsHom, ← adelicHomeomorph_map_blockLevi, ← map_comp_apply_of_hom,
    ← map_comp_apply_of_hom, ← Category.assoc, Category.assoc, leviIso_hom_comp]

end Isomorphisms

section Characters

private theorem characterLog_characterRestrict {G H : GroupScheme (Spec 𝕜)} (f : G ⟶ H)
    (x : AdelicGroupPoints F G) (χ : rationalCharacters H) :
    characterLog F G x (characterRestrict f χ) = characterLog F H (map F G H f x) χ := by
  rw [characterLog_map]
  rfl

/-- The determinant of the `j`-th diagonal block, as a rational character of the standard
parabolic of the block index. -/
def blockCharacter (j : Fin B.length) : rationalCharacters P :=
  characterRestrict (parabolicIso F B).hom (parabolicBlockCharacter B 𝕜 j)

/-- The logarithmic functional of a point `x` of the standard parabolic at the `j`-th block
character is the logarithm of the normalized norm of the determinant of the `j`-th diagonal block
of the matrix of `x`. -/
theorem characterLog_blockCharacter (x : AdelicGroupPoints F P) (j : Fin B.length)
    (hx : adelicHomeomorph F n (map F P GLG p x) ∈ B.parabolic (Adeles F)) :
    characterLog F P x (blockCharacter F B j) =
      Real.log ((blockDeterminantNorm F B j (B.leviProjection (Adeles F) ⟨_, hx⟩) : ℝ≥0) : ℝ) := by
  have hq : blockParabolicPointsEquiv F B (CommAlgCat.of F (Adeles F)) (map F P PB (parabolicIso F B).hom x) = ⟨_, hx⟩ := by
    apply Subtype.ext
    rw [blockParabolicPointsEquiv_val]
    change adelicHomeomorph F n (map F PB GLG pB (map F P PB (parabolicIso F B).hom x)) = _
    rw [← map_comp_apply_of_hom, parabolicIso_hom_comp]
  rw [blockCharacter, characterLog_characterRestrict, characterLog_parabolicBlockCharacter]
  exact congrArg (fun q => Real.log ((blockDeterminantNorm F B j (B.leviProjection (Adeles F) q) :
    ℝ≥0) : ℝ)) hq

/-- On the image of a point `m` of the standard Levi, the logarithmic functional at the `j`-th
block character is the logarithm of the normalized determinant norm of the `j`-th block of `m`. -/
theorem characterLog_map_blockCharacter (m : AdelicGroupPoints F M) (j : Fin B.length) :
    characterLog F P (map F M P l m) (blockCharacter F B j) =
      Real.log ((determinantNorm F (B.size j) (leviPointsHom B m j) : ℝ≥0) : ℝ) := by
  have hx : adelicHomeomorph F n (map F P GLG p (map F M P l m)) ∈ B.parabolic (Adeles F) := by
    rw [← map_comp_apply_of_hom, ← leviEmbedding_leviPointsHom]
    exact (B.leviInParabolic (Adeles F) (leviPointsHom B m)).property
  rw [characterLog_blockCharacter F B _ j hx]
  have hq : (⟨_, hx⟩ : B.parabolic (Adeles F)) = B.leviInParabolic (Adeles F) (leviPointsHom B m) := by
    apply Subtype.ext
    change adelicHomeomorph F n (map F P GLG p (map F M P l m)) = _
    rw [B.leviInParabolic_val, leviEmbedding_leviPointsHom, map_comp_apply_of_hom]
  rw [hq, B.leviProjection_section]
  rfl

/-- The logarithmic functional of a point of the scheme block Levi at the `i`-th block
determinant character is the logarithm of the normalized norm of the determinant of its `i`-th
block. -/
private theorem characterLog_blockDeterminantCharacter (m : AdelicGroupPoints F MB)
    (i : Fin B.length) :
    characterLog F MB m (blockDeterminantCharacter 𝕜 B i) =
      Real.log ((determinantNorm F (B.size i) (matrixLeviPoint F B m i) : ℝ≥0) : ℝ) := by
  rw [← characterRestrict_blockLeviInclusion_parabolicBlockCharacter F B i,
    characterLog_characterRestrict, characterLog_parabolicBlockCharacter]
  have hq : blockParabolicPointsEquiv F B (CommAlgCat.of F (Adeles F)) (map F MB PB lB m) =
      B.leviInParabolic (Adeles F) (matrixLeviPoint F B m) :=
    blockParabolicPointsEquiv_blockLeviInclusion F B (CommAlgCat.of F (Adeles F)) m
  rw [hq, B.leviProjection_section]
  rfl

/-- A point of the scheme block Levi whose blocks all have determinant of norm one has trivial
logarithmic functional. -/
theorem characterLog_blockLevi_eq_zero (m : AdelicGroupPoints F MB)
    (h : ∀ i, determinantNorm F (B.size i) (matrixLeviPoint F B m i) = 1) :
    characterLog F MB m = 0 := by
  apply AddMonoidHom.ext
  intro χ
  rw [← (blockDeterminantBasis B 𝕜).sum_repr χ, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_zsmul, blockDeterminantBasis_apply, characterLog_blockDeterminantCharacter, h i]
  simp

/-- A point of the standard Levi whose blocks all have determinant of norm one has trivial
logarithmic functional. -/
theorem characterLog_eq_zero_of_determinantNorm (m : AdelicGroupPoints F M)
    (h : ∀ i, determinantNorm F (B.size i) (leviPointsHom B m i) = 1) :
    characterLog F M m = 0 := by
  have h0 := characterLog_blockLevi_eq_zero F B (map F M MB (leviIso F B).hom m)
    (fun i => by rw [matrixLeviPoint_leviIso]; exact h i)
  rw [characterLog_eq_zero_iff, mem_normOneSubgroup] at h0 ⊢
  intro χ
  have hχ := h0 ((leviIso F B).inv ≫ χ)
  rwa [← characterNorm_comp, Iso.hom_inv_id_assoc] at hχ

end Characters

section Height

variable {F B}

/-- The Iwasawa height of the standard parabolic of the block index at the `j`-th block character
is computed by any factorization `g = q k` of the matrix of `g`, with `q` block upper triangular
and `k` in the standard compact subgroup: it is the logarithm of the normalized norm of the
determinant of the `j`-th diagonal block of `q`. -/
theorem height_blockCharacter (hK : IsIwasawaCompact p (standardCompactPoints F n))
    (g : AdelicGroupPoints F GLG) (q : AdelicBlockParabolic.Full F B) {k : AdelicGL F n}
    (hk : k ∈ PrimitiveAdelicHeight.standardCompact F n) (hg : q.val * k = adelicHomeomorph F n g)
    (j : Fin B.length) :
    hK.height g (blockCharacter F B j) =
      Real.log ((blockDeterminantNorm F B j (B.leviProjection (Adeles F) q) : ℝ≥0) : ℝ) := by
  have hk' : (adelicHomeomorph F n).symm k ∈ standardCompactPoints F n := by
    change adelicHomeomorph F n ((adelicHomeomorph F n).symm k) ∈ PrimitiveAdelicHeight.standardCompact F n
    rw [ContinuousMulEquiv.apply_symm_apply]
    exact hk
  have hy : (adelicHomeomorph F n).symm q.val ∈
      (map F P GLG p).toMonoidHom.range := by
    refine (mem_range_map_p_blockIndex_iff B _).mpr ?_
    rw [ContinuousMulEquiv.apply_symm_apply]
    exact q.property
  refine hy.elim fun x hx => ?_
  have hx' : map F P GLG p x = (adelicHomeomorph F n).symm q.val := hx
  have hfac : map F P GLG p x * (adelicHomeomorph F n).symm k = g := by
    apply (adelicHomeomorph F n).injective
    rw [map_mul, hx', ContinuousMulEquiv.apply_symm_apply, ContinuousMulEquiv.apply_symm_apply, hg]
  have hmem : adelicHomeomorph F n (map F P GLG p x) ∈ B.parabolic (Adeles F) := by
    rw [hx', ContinuousMulEquiv.apply_symm_apply]
    exact q.property
  rw [hK.height_eq hk' hfac, characterLog_blockCharacter F B x j hmem]
  have hq : (⟨_, hmem⟩ : B.parabolic (Adeles F)) = q := by
    apply Subtype.ext
    change adelicHomeomorph F n (map F P GLG p x) = q.val
    rw [hx', ContinuousMulEquiv.apply_symm_apply]
  rw [hq]

end Height

section Relative

/-- The centred `j`-th block character `χ_j - (n_j / n) ∑_i χ_i`, as a real parameter of the
standard parabolic of the block index. -/
def relativeBlockParameter (j : Fin B.length) : RealCharacterParameter F P :=
  (1 : ℝ) ⊗ₜ[ℤ] blockCharacter F B j -
    ((B.size j : ℝ) / n) • ∑ i, (1 : ℝ) ⊗ₜ[ℤ] blockCharacter F B i

omit [NumberField F] in
theorem realParameterPairing_relativeBlockParameter (j : Fin B.length)
    (H : RealCharacterDual F P) :
    realParameterPairing F P (relativeBlockParameter F B j) H =
      H (blockCharacter F B j) - ((B.size j : ℝ) / n) * ∑ i, H (blockCharacter F B i) := by
  simp [relativeBlockParameter, map_sub, map_smul, map_sum, realParameterPairing_tmul]

private theorem size_le (j : Fin B.length) : B.size j ≤ n := by
  exact (Finset.single_le_sum (fun i _ => Nat.zero_le (B.size i)) (Finset.mem_univ j)).trans
    B.sum_eq.le

/-- The centred block characters lie in the relative parameter space `(𝔞_M^G)^*`: they vanish on
the heights of the points of `P` whose image lies in the positive scalar matrices. -/
theorem relativeBlockParameter_mem (j : Fin B.length) :
    relativeBlockParameter F B j ∈ relativeParameterSpace (F := F) p := by
  have hn : 0 < n := lt_of_lt_of_le (B.positive j) (size_le B j)
  simp only [relativeParameterSpace, Submodule.mem_iInf, LinearMap.mem_ker]
  intro x hx
  rw [LinearMap.flip_apply, realParameterPairing_relativeBlockParameter]
  have hs := (mem_splitCentre_iff F n hn (map F P GLG p x)).mpr hx
  refine hs.elim fun y hy => ?_
  have hyx : AdelicGL.scalar F n y = adelicHomeomorph F n (map F P GLG p x) := hy.2
  have hmem : adelicHomeomorph F n (map F P GLG p x) ∈ B.parabolic (Adeles F) :=
    (mem_range_map_p_blockIndex_iff B _).mp ⟨x, rfl⟩
  have hblock (i : Fin B.length) : characterLog F P x (blockCharacter F B i) =
      (B.size i : ℝ) * Real.log ((IdeleAbsoluteValue.full F y : ℝ≥0) : ℝ) := by
    rw [characterLog_blockCharacter F B x i hmem]
    have hi : B.leviProjection (Adeles F) ⟨_, hmem⟩ i = AdelicGL.scalar F (B.size i) y := by
      apply Units.ext
      ext a b
      rw [B.leviProjection_apply]
      change (adelicHomeomorph F n (map F P GLG p x)).val (B.index i a) (B.index i b) = _
      rw [← hyx]
      change (Matrix.GeneralLinearGroup.scalar (Fin n) y).val (B.index i a) (B.index i b) =
        (Matrix.GeneralLinearGroup.scalar (Fin (B.size i)) y).val a b
      rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.GeneralLinearGroup.coe_scalar,
        Matrix.scalar_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
      simp only [(B.index i).injective.eq_iff]
    change Real.log ((determinantNorm F (B.size i) (B.leviProjection (Adeles F) ⟨_, hmem⟩ i) :
      ℝ≥0) : ℝ) = _
    rw [hi, determinantNorm_scalar, Units.val_pow_eq_pow_val, NNReal.coe_pow, Real.log_pow]
  rw [hblock j, Finset.sum_congr rfl fun i _ => hblock i, ← Finset.sum_mul, ← Nat.cast_sum,
    B.sum_eq]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp
  ring

/-- If the centred block characters vanish on the height of a point of the relative positive
split subgroup, then its whole logarithmic functional vanishes. -/
theorem characterLog_relativeParabolicSplitPoint_eq_zero
    (b : relativePositiveSubgroup (l ≫ p) ((family F n).a J))
    (h : ∀ j, realParameterPairing F P (relativeBlockParameter F B j)
      (characterLog F P ((family F n).relativeParabolicSplitPoint J b)) = 0) :
    characterLog F P ((family F n).relativeParabolicSplitPoint J b) = 0 := by
  let m := positivePointMap F M ((family F n).A J) ((family F n).a J) b.val
  have hrel : (family F n).relativeParabolicSplitPoint J b = map F M P l m := rfl
  let N (i : Fin B.length) : ℝ := Real.log ((determinantNorm F (B.size i) (leviPointsHom B m i) :
    ℝ≥0) : ℝ)
  have hN (i : Fin B.length) : characterLog F P (map F M P l m) (blockCharacter F B i) = N i :=
    characterLog_map_blockCharacter F B m i
  have hnorm : map F M GLG (l ≫ p) m ∈ normOneSubgroup F GLG := b.property
  have hdet : determinantNorm F n (adelicHomeomorph F n (map F M GLG (l ≫ p) m)) = 1 :=
    (mem_normOneSubgroup_iff_determinantNorm F n _).mp hnorm
  have hsum : ∑ i, N i = 0 := by
    rw [← leviEmbedding_leviPointsHom] at hdet
    have hprod : determinantNorm F n (B.leviEmbedding (Adeles F) (leviPointsHom B m)) =
        ∏ i, determinantNorm F (B.size i) (leviPointsHom B m i) := by
      change IdeleAbsoluteValue.full F (GeneralLinear.determinant
        (B.leviEmbedding (Adeles F) (leviPointsHom B m))) = ∏ i, IdeleAbsoluteValue.full F
          (GeneralLinear.determinant (leviPointsHom B m i))
      rw [Parabolic.FlattenedModulusCalculation.determinant_leviEmbedding, map_prod]
    rw [hprod] at hdet
    have hpos (i : Fin B.length) :
        ((determinantNorm F (B.size i) (leviPointsHom B m i) : ℝ≥0) : ℝ) ≠ 0 := by
      exact_mod_cast (determinantNorm F (B.size i) (leviPointsHom B m i)).ne_zero
    simp only [N]
    rw [← Real.log_prod (fun i _ => hpos i)]
    have hc := congrArg (fun z : ℝ≥0ˣ => ((z : ℝ≥0) : ℝ)) hdet
    simp only [Units.coe_prod, NNReal.coe_prod, Units.val_one, NNReal.coe_one] at hc
    rw [hc, Real.log_one]
  have hzero (i : Fin B.length) : N i = 0 := by
    have hi := h i
    rw [realParameterPairing_relativeBlockParameter, hrel, hN i,
      Finset.sum_congr rfl fun i _ => hN i, hsum, mul_zero, sub_zero] at hi
    exact hi
  have hm : characterLog F M m = 0 := by
    apply characterLog_eq_zero_of_determinantNorm F B m
    intro i
    have hpos : 0 < ((determinantNorm F (B.size i) (leviPointsHom B m i) : ℝ≥0) : ℝ) := by
      exact_mod_cast pos_iff_ne_zero.mpr (determinantNorm F (B.size i) (leviPointsHom B m i)).ne_zero
    apply Units.ext
    apply NNReal.eq
    exact Real.eq_one_of_pos_of_log_eq_zero hpos (hzero i)
  rw [hrel, characterLog_map, hm, map_zero]

end Relative

end Langlands.Global.GeneralLinearStandardFamily
