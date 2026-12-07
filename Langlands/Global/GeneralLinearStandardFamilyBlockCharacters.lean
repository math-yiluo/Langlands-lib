import Langlands.Global.GeneralLinearStandardFamilyCompact
import Langlands.Global.AdelicBlockParabolicCharacters
import Langlands.Global.Factors.CuspidalPairLeviCoordinates
import Langlands.Global.Factors.CuspidalPairLineRegularity
import Langlands.Global.AdelicGLSplitCentreQuotient
import Langlands.Global.AdelicGLDeterminantNormOne
import Langlands.Global.AdelicParabolicSpectrum
import Langlands.Global.AdelicRelativeSplitIntegral
import Langlands.Representation.Parabolic.FlattenedRefinementModulusCalculation

/-! # Block determinant characters of the standard parabolic family of `GL_n`

For a block shape `B` of `n`, the standard parabolic `P = (family F n).P (blockIndex F n B)` of the
standard parabolic family of the group scheme `GL_n` is isomorphic over `GL_n` to the scheme block
parabolic, and its standard Levi to the scheme block Levi. Through this isomorphism `P` carries the
block determinant characters `blockCharacter F B j`, whose logarithmic functionals are the
logarithms of the normalized idelic norms of the determinants of the diagonal blocks, and which
compute the Iwasawa height of `P`. The number field may lie in any universe. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField TensorProduct
open scoped CategoryTheory.MonObj NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.GeneralLinearStandardFamily

open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear AdelicGroupPoints
  GeneralLinearGroupPoints AdelicBlockEisensteinGeometry AdelicBlockDeterminantCharacter
  PositiveRealTorus
open Langlands.GeneralLinear (BlockShape)

variable (F : Type u) [Field F] [NumberField F] {n : ℕ} (B : BlockShape n)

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

private local instance blockCharactersGLAffine : IsAffine (GLG).X.left :=
  isAffine_groupScheme (Fin n) _
private local instance blockCharactersGLFiniteType : LocallyOfFiniteType (GLG).X.hom :=
  have := (isConnectedReductive_generalLinear F (Fin n)).smooth
  inferInstance
private local instance blockCharactersParabolicAffine : IsAffine (PB).X.left :=
  blockParabolic_isAffine F B
private local instance blockCharactersParabolicFiniteType : LocallyOfFiniteType (PB).X.hom :=
  IsClosedSubgroup.locallyOfFiniteType (isClosedSubgroup_blockParabolicHom (Fin n) 𝕜 wt)
private local instance blockCharactersLeviAffine : IsAffine (MB).X.left :=
  have := (blockLevi_isConnectedReductive F B).isAffineHom
  isAffine_of_isAffineHom (MB).X.hom
private local instance blockCharactersLeviFiniteType : LocallyOfFiniteType (MB).X.hom :=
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

end Langlands.Global.GeneralLinearStandardFamily
