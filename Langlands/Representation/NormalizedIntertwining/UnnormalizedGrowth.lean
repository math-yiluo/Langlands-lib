import Langlands.Representation.NormalizedIntertwining.UnnormalizedDecay
import Langlands.Representation.Plancherel.RationalModerateGrowthUniformization
import Langlands.Representation.Plancherel.RationalCoefficientModerateGrowthProof
import Langlands.Representation.Plancherel.ParabolicLeviModerateGrowth
import Langlands.GroupScheme.Rational.GeneralLinearCanonicalPointsProof

/-!
# Moderate growth of coefficients on the block Levi subgroup

Every admissible smooth representation of finite length of the block diagonal subgroup has
coefficients bounded by a constant times a fixed power of the matrix norm
`max(|m_ij|, |(m⁻¹)_ij|)`. See the paired Markdown.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology
open scoped NNReal CategoryTheory.MonObj

namespace Langlands.NormalizedIntertwining.Unnormalized

open GeneralLinear Plancherel
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
open Langlands.GroupScheme.MatrixRepresentation
open Langlands.AlgebraicGeometry.PointTopology

universe uF uV

section Growth

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local instance growthFieldTopology : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology
local instance growthFieldValuativeRel : ValuativeRel F.Carrier :=
  F.canonicalTopologicalData.valuativeRel
local instance growthFieldLocal : IsNonarchimedeanLocalField F.Carrier :=
  F.canonicalTopologicalData.localField
local instance growthFieldTopologicalRing : IsTopologicalRing F.Carrier :=
  isTopologicalRing F.canonicalTopologicalData
local instance growthFieldT2 : T2Space F.Carrier :=
  F.canonicalTopologicalData.fieldT2

variable {N : ℕ} (B : BlockShape N)

local instance growthLeviAffineHom : IsAffineHom (leviScheme F B).X.hom :=
  (leviScheme_isConnectedReductive F B).isAffineHom

local instance growthLeviAffine : IsAffine (leviScheme F B).X.left :=
  isAffine_of_isAffineHom (leviScheme F B).X.hom

local instance growthLeviLocallyOfFiniteType : LocallyOfFiniteType (leviScheme F B).X.hom := by
  have := (leviScheme_isConnectedReductive F B).smooth
  infer_instance

local instance growthLeviPointTopology : TopologicalSpace (rationalPoints (leviScheme F B)) :=
  rationalPointTopology F.Carrier (leviScheme F B).X

/-- The matrices of the block Levi scheme, through its closed embedding into `GL_N`, are the
block diagonal matrices of the identification `leviPointEquiv`. -/
theorem rationalMatrix_blockLeviHom (y : rationalPoints (leviScheme F B)) :
    MatrixRepresentation.rationalMatrix
      (blockLeviHom (Fin N) (CommRingCat.of F.Carrier) (blockShapeWeight B)) y =
      (leviPointEquiv F B y : GeneralLinear N F.Carrier) := by
  rw [leviPointEquiv_coe, MatrixRepresentation.rationalMatrix_apply]
  exact (congrArg (fun f : _ →* _ => f (y ≫
    (blockLeviHom (Fin N) (CommRingCat.of F.Carrier) (blockShapeWeight B)).hom.hom))
    (rationalPointsEquiv_toMonoidHom N (CommRingCat.of F.Carrier))).symm

/-- **Moderate growth on the block Levi.** An admissible smooth representation of finite length
of the block diagonal subgroup has one exponent `D` such that every coefficient is bounded by a
constant times `‖m‖^D`, with the residue-normalized matrix norm of `m` in `GL_{m+1}`. -/
theorem exists_coefficientGrowth {m : ℕ} (B : BlockShape (m + 1))
    (A : SmoothRep.{0, uF, uV} ℂ (B.leviSubgroup F.Carrier)) (hadm : A.IsAdmissible)
    (hfin : A.HasFiniteLength) :
    ∃ D : ℕ, ∀ (v : A) (ℓ : SmoothDual A.representation), ∃ C : ℝ, 0 < C ∧
      ∀ x : B.leviSubgroup F.Carrier,
        ‖ℓ.val (A.representation x v)‖ ≤
          C * residueGLNorm F (x : GeneralLinear (m + 1) F.Carrier) ^ D := by
  let e := leviPointEquiv F B
  have hgrowth : RationalFiniteLengthModerateGrowthStatement.{uF, uV} :=
    rationalFiniteLengthModerateGrowth_of_coefficientGrowth rationalCoefficientModerateGrowth
  let A' := SmoothRep.pullback e A
  have hadm' : A'.IsAdmissible := isAdmissible_comp_continuousMulEquiv A.representation e hadm
  have hfin' : A'.HasFiniteLength := SmoothRep.pullbackFunctor_preservesFiniteLength e A hfin
  obtain ⟨d, hd⟩ := hgrowth F.Carrier (leviScheme F B) (leviScheme_isConnectedReductive F B)
    (Fin (m + 1)) (blockLeviHom (Fin (m + 1)) (CommRingCat.of F.Carrier) (blockShapeWeight B))
    (isClosedSubgroup_blockLeviHom (Fin (m + 1)) _ _) A' hadm' hfin'
  refine ⟨d, fun v ℓ => ?_⟩
  let φ : SmoothDual A'.representation :=
    ⟨ℓ.val, (isSmoothVector_dual_comp_continuousMulEquiv_iff A.representation e ℓ.val).mpr ℓ.2⟩
  obtain ⟨c, hc, hb⟩ := hd v φ
  refine ⟨c, hc, fun x => ?_⟩
  have h1 := hb (e.symm x)
  have h2 : (A'.representation (e.symm x) v) = A.representation x v := by
    change A.representation (e (e.symm x)) v = _
    rw [e.apply_symm_apply]
  have h3 : rationalMatrixNorm F.Carrier
      (blockLeviHom (Fin (m + 1)) (CommRingCat.of F.Carrier) (blockShapeWeight B)) (e.symm x) =
      residueGLNorm F (x : GeneralLinear (m + 1) F.Carrier) := by
    unfold rationalMatrixNorm residueGLNorm
    rw [rationalMatrix_blockLeviHom F B, e.apply_symm_apply]
  rw [h2, h3] at h1
  exact h1

end Growth

end Langlands.NormalizedIntertwining.Unnormalized
