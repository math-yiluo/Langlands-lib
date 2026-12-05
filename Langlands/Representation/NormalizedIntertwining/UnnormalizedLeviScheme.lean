import Langlands.Representation.NormalizedIntertwining.UnnormalizedGroupData
import Langlands.Group.GL.AlgebraicPointTopology
import Langlands.AlgebraicGeometry.PointTopology.RepresentedSubgroup
import Langlands.GroupScheme.Dynamic.GeneralLinearRepresentability
import Langlands.GroupScheme.Rational.BlockCharacterProof
import Langlands.Global.AdelicBlockEisensteinRoots
import Langlands.Representation.Plancherel.CompactIntertwiningWeakRegularity
import Langlands.LocalField.PadicResidueNormalization

/-!
# The block Levi of `GL_N` as a group scheme

For a p-adic field `F` and a block shape `B` of `N`, the block Levi subgroup scheme `M` of
`GL_N` over `F` is connected reductive, and its rational points with their canonical topology
are the block diagonal matrices `B.leviSubgroup F`. Through this identification the norms of
the rational characters of `M` become characters of the block diagonal matrices; the norm of
the `i`-th block determinant character is `m ↦ |det m_i|`, and the common kernel of all these
norms is `{m | |det m_i| = 1 for all i}`. See the paired Markdown.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology
open scoped NNReal CategoryTheory.MonObj

namespace Langlands.NormalizedIntertwining.Unnormalized

open GeneralLinear Plancherel
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
open Langlands.AlgebraicGeometry.PointTopology

universe uF

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local instance leviSchemeFieldTopology : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology
local instance leviSchemeFieldValuativeRel : ValuativeRel F.Carrier :=
  F.canonicalTopologicalData.valuativeRel
local instance leviSchemeFieldLocal : IsNonarchimedeanLocalField F.Carrier :=
  F.canonicalTopologicalData.localField
local instance leviSchemeFieldTopologicalRing : IsTopologicalRing F.Carrier :=
  isTopologicalRing F.canonicalTopologicalData
local instance leviSchemeFieldT2 : T2Space F.Carrier :=
  F.canonicalTopologicalData.fieldT2

variable {N : ℕ} (B : BlockShape N)

/-- The block Levi subgroup scheme of `GL_N` over `F` attached to `B`. -/
abbrev leviScheme : GroupScheme (Spec (CommRingCat.of F.Carrier)) :=
  blockLeviScheme (Fin N) (CommRingCat.of F.Carrier) (blockShapeWeight B)

theorem leviScheme_isConnectedReductive : IsConnectedReductive (leviScheme F B) :=
  Global.AdelicBlockEisensteinGeometry.blockLevi_isConnectedReductive F.Carrier B

local instance leviSchemeAffineHom : IsAffineHom (leviScheme F B).X.hom :=
  (leviScheme_isConnectedReductive F B).isAffineHom

local instance leviSchemeAffine : IsAffine (leviScheme F B).X.left :=
  isAffine_of_isAffineHom (leviScheme F B).X.hom

local instance leviSchemeAmbientAffine :
    IsAffine (groupScheme (Fin N) (CommRingCat.of F.Carrier)).X.left :=
  isAffine_groupScheme (Fin N) (CommRingCat.of F.Carrier)

/-- The canonical topology of the rational points of `GL_N`. -/
local instance leviSchemeAmbientPointTopology :
    TopologicalSpace (RationalPoint F.Carrier (groupScheme (Fin N) (CommRingCat.of F.Carrier)).X) :=
  rationalPointTopology F.Carrier (groupScheme (Fin N) (CommRingCat.of F.Carrier)).X

local instance leviSchemeLocallyOfFiniteType : LocallyOfFiniteType (leviScheme F B).X.hom := by
  have := (leviScheme_isConnectedReductive F B).smooth
  infer_instance

/-- The canonical topology of the rational points of the block Levi scheme. -/
local instance leviSchemePointTopology : TopologicalSpace (rationalPoints (leviScheme F B)) :=
  rationalPointTopology F.Carrier (leviScheme F B).X

/-- The rational points of the block Levi scheme, with their canonical topology, are the block
diagonal matrices. -/
def leviPointEquiv : rationalPoints (leviScheme F B) ≃ₜ* B.leviSubgroup F.Carrier :=
  (rationalPointSubgroupHomeomorph F.Carrier
    (Dynamic.centralizer (blockShapeCocharacter B (CommRingCat.of F.Carrier)))
    (blockLeviHom (Fin N) (CommRingCat.of F.Carrier) (blockShapeWeight B))
    (isRepresentedBy_centralizer_diagonalCocharacter (Fin N) _ _)
    (isClosedSubgroup_blockLeviHom (Fin N) _ _)).trans
  (rationalLeviContinuousMulEquiv F.Carrier B)

theorem leviPointEquiv_coe (x : rationalPoints (leviScheme F B)) :
    (leviPointEquiv F B x : GeneralLinear N F.Carrier) =
      rationalPointsEquiv N (CommRingCat.of F.Carrier)
        (x ≫ (blockLeviHom (Fin N) (CommRingCat.of F.Carrier) (blockShapeWeight B)).hom.hom) :=
  rfl

theorem continuous_leviValuationImageProjection :
    Continuous (rationalValuationImageProjection (leviScheme F B)) :=
  continuous_rationalValuationImageProjection (leviScheme F B)

/-- The `i`-th diagonal block of a block diagonal matrix. -/
def leviBlock (i : Fin B.length) : B.leviSubgroup F.Carrier →* GeneralLinear (B.size i) F.Carrier :=
  (Pi.evalMonoidHom (fun j => GeneralLinear (B.size j) F.Carrier) i).comp
    (B.leviEquiv F.Carrier).symm.toMonoidHom

theorem leviBlock_apply (i : Fin B.length) (m : B.leviSubgroup F.Carrier)
    (a b : Fin (B.size i)) :
    leviBlock F B i m a b = (m : GeneralLinear N F.Carrier) (B.index i a) (B.index i b) :=
  rfl

/-- The block determinants `m ↦ (det m_i)_i` of a block diagonal matrix. -/
def blockDeterminants : B.leviSubgroup F.Carrier →* (Fin B.length → F.Carrierˣ) :=
  MonoidHom.pi fun i => GeneralLinear.determinant.comp (leviBlock F B i)

theorem blockDeterminants_apply (m : B.leviSubgroup F.Carrier) (i : Fin B.length) :
    ((blockDeterminants F B m i : F.Carrierˣ) : F.Carrier) =
      Matrix.det (((m : GeneralLinear N F.Carrier) : Matrix (Fin N) (Fin N) F.Carrier).submatrix
        (B.index i) (B.index i)) :=
  rfl

/-- The `i`-th block determinant character of the block Levi scheme evaluates at a rational
point to the determinant of the `i`-th block of its matrix. -/
theorem rationalCharacterEval_blockDeterminantCharacter (i : Fin B.length)
    (x : rationalPoints (leviScheme F B)) :
    rationalCharacterEval (blockDeterminantCharacter (CommRingCat.of F.Carrier) B i) x =
      blockDeterminants F B (leviPointEquiv F B x) i := by
  apply Units.ext
  rw [rationalCharacterEval_val, characterEval_blockDeterminantCharacter, blockDeterminants_apply,
    leviPointEquiv_coe]
  change globalSectionsEquiv (CommRingCat.of F.Carrier) _ = _
  rw [RingEquiv.map_det]
  rfl

/-- The norms of all rational characters of the block Levi scheme, as characters of the block
diagonal matrices. -/
def leviNorms (ψ : rationalCharacters (leviScheme F B)) :
    B.leviSubgroup F.Carrier →* ℝ≥0ˣ :=
  (rationalNormCharacters (leviScheme F B) ψ).toMul.comp
    (leviPointEquiv F B).symm.toMulEquiv.toMonoidHom

/-- The norm of the `i`-th block determinant character is `|det m_i|`. -/
theorem leviNorms_blockDeterminantCharacter (i : Fin B.length) (m : B.leviSubgroup F.Carrier) :
    leviNorms F B (blockDeterminantCharacter (CommRingCat.of F.Carrier) B i) m =
      F.canonicalTopologicalData.normalizedAbsUnits (blockDeterminants F B m i) := by
  apply Units.ext
  apply NNReal.eq
  change (((rationalNormCharacters (leviScheme F B) _).toMul
    ((leviPointEquiv F B).symm m) : ℝ≥0) : ℝ) = _
  rw [rationalNormCharacters_val, rationalCharacterEval_blockDeterminantCharacter,
    ContinuousMulEquiv.apply_symm_apply, PadicField.TopologicalData.normalizedAbsUnits_coe]
  exact F.canonicalTopologicalData.residueNormalizedAbsoluteValue_eq_normalizedAbs _

/-- The common kernel of the norms of all rational characters is the set of block diagonal
matrices whose blocks have determinants of norm one. -/
theorem mem_commonNormKernel_leviNorms (m : B.leviSubgroup F.Carrier) :
    m ∈ commonNormKernel (leviNorms F B) ↔
      ∀ i, F.canonicalTopologicalData.normalizedAbsUnits (blockDeterminants F B m i) = 1 := by
  rw [mem_commonNormKernel]
  constructor
  · intro h i
    rw [← leviNorms_blockDeterminantCharacter]
    exact h _
  · intro h ψ
    have hψ : ψ ∈ Submodule.span ℤ
        (Set.range (blockDeterminantBasis B (CommRingCat.of F.Carrier))) := by
      rw [(blockDeterminantBasis B (CommRingCat.of F.Carrier)).span_eq]
      exact Submodule.mem_top
    induction hψ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [blockDeterminantBasis_apply, leviNorms_blockDeterminantCharacter]
      exact h i
    | zero =>
      change (rationalNormCharacters (leviScheme F B) 0).toMul _ = 1
      rw [map_zero]
      rfl
    | add x y _ _ hx hy =>
      change (rationalNormCharacters (leviScheme F B) (x + y)).toMul _ = 1
      rw [map_add, toMul_add, MonoidHom.mul_apply]
      change leviNorms F B x m * leviNorms F B y m = 1
      rw [hx, hy, one_mul]
    | smul n x _ hx =>
      change (rationalNormCharacters (leviScheme F B) (n • x)).toMul _ = 1
      rw [map_zsmul, toMul_zsmul, MonoidHom.zpow_apply]
      change leviNorms F B x m ^ n = 1
      rw [hx, one_zpow]

end Langlands.NormalizedIntertwining.Unnormalized
