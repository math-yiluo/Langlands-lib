import Langlands.Endoscopy.Classical.UnitaryMaximalSplit
import Langlands.Endoscopy.Classical.UnitaryJacquetCell
import Langlands.Endoscopy.CoTempered.StandardFlagModels
import Langlands.LocalField.PadicTowerModuleTopology

/-! # Rational chart and isotropic flags for the two unitary families -/

noncomputable section
set_option maxHeartbeats 1600000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical Langlands.PadicField.CanonicalLocalField

namespace Langlands.Endoscopy.QuasiSplitUnitary
open GroupScheme Langlands.Endoscopy.Classification CoTempered
open SplitBC (Family Index size cutLabel cutLabel_isSelfDual cutLabel_monotone)

universe u
variable {p : ℕ} [Fact p.Prime] (F E : PadicField.{u} p)
  [Algebra F.Carrier E.Carrier] [Algebra.IsQuadraticExtension F.Carrier E.Carrier]
  (b : Family) (n : ℕ)
attribute [local instance] SplitBC.padic_charZero
local notation "K" => F.Carrier
local notation "L" => E.Carrier
local notation "R" => CommRingCat.of K
local notation "J" => Index b n
local notation "σ" => conjugation F E
local notation "base" => Over.mk (𝟙 (Spec R))

/-- A basis for the restriction of scalars of the matrix algebra. -/
def matrixBasis := Module.Free.chooseBasis K (Matrix J J L)

local notation "v" => matrixBasis F E b n

/-- The quasi-split signed model, with its maximal split torus and regular cocharacter. -/
def chart : LocalGroup.RationalChart K where
  G := SignedUnitary.groupScheme v σ
  reductive := SignedUnitary.isConnectedReductive v σ (conjugation_ne_one F E)
  T := splitTorus.commGroupScheme (Spec R) (ULift (Fin n))
  i := SignedUnitary.diagonalTorus v σ
  maximal := SignedUnitary.isMaximalSplitTorus_diagonalTorus v σ (conjugation_ne_one F E)
  ν := SignedUnitary.weight (b := b) (n := n) K (SignedUnitary.regular (size b n))
  generic := by
    have := (SignedUnitary.isConnectedReductive v σ (conjugation_ne_one F E)).isAffineHom
    exact SignedUnitary.generic_regular v σ (conjugation_ne_one F E)

theorem chart_rank : splitTorusRank (chart F E b n).T = n := by
  change splitTorusRank (splitTorus.commGroupScheme (Spec R) (ULift.{u} (Fin n))) = n
  rw [splitTorusRank_splitTorus]
  simp [Nat.card_eq_fintype_card]

variable [IsScalarTower (Padic p) F.Carrier E.Carrier]

/-- Homeomorphic identification with the p-adic matrices in the signed basis. -/
def realization : RationalRealization K (points F E b n) := by
  letI : IsModuleTopology K L := PadicField.padicTowerModuleTopology p F E
  exact ⟨chart F E b n, SignedUnitary.rationalEquiv v σ⟩

variable {n} (c : EvenOrthogonal.Cuts n)

def flagHom : (Gm (Spec R)).toGrp ⟶ (chart F E b n).G :=
  SignedUnitary.diagonalCocharacter v σ (-cutLabel b c)

omit [IsScalarTower (Padic p) F.Carrier E.Carrier] in
theorem flag_standard :
    Dynamic.parabolic (CommGroupScheme.groupHom (chart F E b n).ν ≫ (chart F E b n).i) ≤
      Dynamic.parabolic (flagHom F E b c) := by
  refine SignedUnitary.parabolic_le v σ (conjugation_ne_one F E)
    (SignedUnitary.regular_selfDual _) (l := -cutLabel b c) ?_ ?_
  · exact fun i => congrArg Neg.neg (cutLabel_isSelfDual (b := b) c i)
  · intro i j h
    apply SignedUnitary.regular_strictAnti
    exact lt_of_not_ge fun hle => (not_lt_of_ge (cutLabel_monotone (b := b) c hle))
      (neg_lt_neg_iff.mp h)

theorem flag_membership (y : (chart F E b n).X) :
    let χ := flagHom F E b c
    let g := (realization F E b n).equiv y
    let P := standardParabolic F E b c
    (y ∈ (Dynamic.parabolic χ).carrier base ↔ g ∈ P.P) ∧
    (y ∈ (Dynamic.centralizer χ).carrier base ↔ g ∈ P.M) ∧
    (y ∈ (Dynamic.unipotent χ).carrier base ↔ g ∈ P.N) :=
  SignedUnitary.flag_membership v σ (conjugation_ne_one F E)
    (cutLabel_isSelfDual (b := b) c) (cutLabel_monotone c) y

theorem mem_flag_iff (y : (chart F E b n).X) :
    y ∈ (Dynamic.parabolic (flagHom F E b c)).carrier base ↔
      ∀ k ∈ c.ends, (SplitBC.flag b n L k).map
        (Matrix.toLin' ((realization F E b n).equiv y).val.val) = SplitBC.flag b n L k :=
  (flag_membership F E b c y).1.trans (mem_standardParabolic F E b c _)

theorem flag_eval (t : Kˣ) :
    ((realization F E b n).equiv ((Gm.affinePointsEquiv (𝟙 (Spec R))).symm t ≫
      (flagHom F E b c).hom.hom)).val.val =
      Matrix.diagonal fun j : J => algebraMap K L ((t ^ (-cutLabel b c j) : Kˣ) : K) := by
  have hd : SelfDualBlocks.IsSelfDual (-cutLabel b c) :=
    fun i => congrArg Neg.neg (cutLabel_isSelfDual (b := b) c i)
  have h := SignedUnitary.rationalMatrixCoordinates_cocharacter v σ hd
    ((Gm.affinePointsEquiv (𝟙 (Spec R))).symm t)
  rw [MulEquiv.apply_symm_apply] at h
  exact h

end Langlands.Endoscopy.QuasiSplitUnitary
