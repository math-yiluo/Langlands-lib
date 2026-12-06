import Langlands.GroupScheme.Rational.GeneralLinearProductPinning
import Langlands.GroupScheme.Reductive.AdjointWeightBasis
import Langlands.GroupScheme.Torus.ZeroDifferential
import Langlands.Shimura.PEL.HarrisSplitCoefficientRepresentation
import Langlands.Shimura.Unitary.HarrisActualComplexLieComparison

/-! # The Harris coefficient differential on actual complex tangent points -/

noncomputable section

open Algebra NumberField CategoryTheory Opposite AlgebraicGeometry Matrix Module
open scoped TensorProduct CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.CentralSimpleUnitaryData

open AlgebraInvolution

universe u v w a

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

local notation "σ" => D.rationalInvolution
local notation "σL" => (σ).baseChange L

omit [IsScalarTower E F A] in
include D in
private theorem towerPoints_complexLieTangentPoint (X : D.complexLieAlgebra) :
    (σ).towerPoints L (DualRing ℂ) (D.complexLieTangentPoint X) =
      (σL).tangentPoint (D.complexTowerLie L X).val
        (((σL).baseChange ℂ).lieMultiplier (D.injective_algebraMap_complex L)
          (D.complexTowerLie L X))
        (((σL).baseChange ℂ).add_apply_eq_lieMultiplier (D.injective_algebraMap_complex L)
          (D.complexTowerLie L X)) := by
  let Y := D.complexLieHom X
  have hν :
      ((σL).baseChange ℂ).lieMultiplier (D.injective_algebraMap_complex L)
        (D.complexTowerLie L X) =
      ((σ).baseChange ℂ).lieMultiplier D.injective_algebraMap_complexDirect Y := by
    apply ((σL).baseChange ℂ).lieMultiplier_eq (D.injective_algebraMap_complex L)
    change towerMap L ℂ Y.val + ((σL).baseChange ℂ) (towerMap L ℂ Y.val) = _
    rw [← towerMap_involution, ← map_add,
      ((σ).baseChange ℂ).add_apply_eq_lieMultiplier D.injective_algebraMap_complexDirect Y,
      towerMap_scalar]
  have hn := baseChangeTowerEquiv_naturality (R := ℚ) (A := A)
    (DualRing.inl (R := L) (S := ℂ)) Y.val
  have he := DFunLike.congr_fun
    (baseChangeTowerEquiv_toAlgHom_eq_towerMap (A := A) L (DualRing ℂ))
    (dualInclusion (R := ℚ) Y.val)
  have he' := DFunLike.congr_fun (baseChangeTowerEquiv_toAlgHom_eq_towerMap (A := A) L ℂ) Y.val
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    change towerMap L (DualRing ℂ) (1 + (DualRing.eps : DualRing ℂ) • dualInclusion Y.val) =
      1 + (DualRing.eps : DualRing ℂ) • dualInclusion (towerMap L ℂ Y.val)
    rw [_root_.map_add, _root_.map_one, map_smul]
    exact congrArg (fun z => 1 + (DualRing.eps : DualRing ℂ) • z)
      (he.symm.trans (hn.trans (congrArg (dualInclusion (R := L)) he')))
  · apply Units.ext
    change 1 + (((σ).baseChange ℂ).lieMultiplier D.injective_algebraMap_complexDirect Y) •
        (DualRing.eps : DualRing ℂ) =
      1 + (((σL).baseChange ℂ).lieMultiplier (D.injective_algebraMap_complex L)
        (D.complexTowerLie L X)) • (DualRing.eps : DualRing ℂ)
    rw [hν]

omit [IsScalarTower E F A] in
/-- In the directly complexified rational group, the tangent action is the
differential of the actual coefficient module after the coefficient-field tower map. -/
theorem act_complexLieTangentPoint_coefficientLie
    (X : D.complexLieAlgebra) (y : ℂ ⊗[L] W) :
    ρ.act (DualRing ℂ) ((σ).towerPoints L (DualRing ℂ) (D.complexLieTangentPoint X))
      (dualIncl W y) = dualIncl W y + dualEps W (D.coefficientLie ρ X y) := by
  rw [towerPoints_complexLieTangentPoint]
  exact D.act_tangentPoint_coefficientLie ρ X y

section Diagonal

open GroupScheme KottwitzReal
open scoped Classical

variable {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  (place : (E →+* ℝ) ≃ Fin (Nat.card (E →+* ℝ))) {m : ℕ} (b : Basis (Fin m) L W)

local notation "I" => (E →+* ℝ)
local notation "J" => Fin (Nat.card I)
local notation "ℂc" => CommRingCat.of ℂ
local notation "Γ" => harrisSplitGroup (E := E) (n := n)
local notation "T" => GeneralLinearProduct.diagonalFactorTorus n J ℂc
local notation "δ" => Option (J × Fin n)
local notation "j₀" => GeneralLinearProduct.diagonalFactorInclusion n J ℂc
local notation "S" => DualRing ℂ
local notation "K" => CommAlgCat.of ℂc S
local notation "Z" => (algSpec ℂc).obj (op K)

/-- Diagonal Lie coordinates, with `none` giving the multiplier differential. -/
def harrisSplitDiagonalLie (v : δ → ℂ) : D.complexLieAlgebra :=
  (D.complexLieChartEquiv C).symm
    (HarrisLieAlgebra.mk (v none) fun τ => Matrix.diagonal fun p => v (some (place τ, p)))

private def diagonalInfinitesimalUnit (c : ℂ) : Sˣ :=
  splitTorus.infinitesimalUnit ℂ c

private theorem coe_diagonalInfinitesimalUnit (c : ℂ) :
    (diagonalInfinitesimalUnit c : S) = 1 + c • (DualRing.eps : S) := by
  apply DualRing.ext
  · change (1 : ℂ) = _
    simp
  · change c = _
    simp

set_option maxRecDepth 1024 in
omit [NumberField E] [IsTotallyReal E] in
private theorem harrisSplitAffinePointCoordinates_infinitesimalDiagonal (v : δ → ℂ) :
    harrisSplitAffinePointCoordinates (E := E) (n := n) K
      ((splitTorus.infinitesimalPoint (R := ℂc) δ ℂ v).val ≫ (j₀).hom.hom) =
    (fun i => GeneralLinear.diagonalTorusUnits.{0, 0} (Fin n) S
      (fun p => diagonalInfinitesimalUnit (v (some (i, p.down)))),
      diagonalInfinitesimalUnit (v none)) := by
  let t : Z ⟶ (T).X := (splitTorus.infinitesimalPoint (R := ℂc) δ ℂ v).val
  let e := Corepresented.affineSectionsAlgEquiv K
  have hu (q : δ) :
      Units.map e.toAlgHom.toRingHom.toMonoidHom (splitTorus.pointsEquiv δ Z t q) =
        diagonalInfinitesimalUnit (v q) := by
    have h := congrFun
      ((splitTorus.algebraPointsEquiv (R := ℂc) δ (DualNumber ℂ)).apply_symm_apply
        (fun i => splitTorus.infinitesimalUnit ℂ (v i))) q
    apply Units.ext
    rw [show e.toAlgHom.toRingHom = (Scheme.ΓSpecIso (CommRingCat.of S)).hom.hom
      from Corepresented.affineSectionsIso_hom_ringHom K]
    exact congrArg Units.val h
  change ((MulEquiv.piCongrRight fun _ : J =>
      Units.mapEquiv (e.toRingEquiv.mapMatrix (m := Fin n)).toMulEquiv).prodCongr
      (Units.mapEquiv e.toRingEquiv.toMulEquiv))
    (GeneralLinearProduct.pointsEquiv n J ℂc Z (t ≫ (j₀).hom.hom)) = _
  rw [GeneralLinearProduct.pointsEquiv_diagonalFactorInclusion]
  apply Prod.ext
  · funext i
    change Matrix.GeneralLinearGroup.map e.toAlgHom.toRingHom
      (GeneralLinear.diagonalTorusUnits (Fin n) _ _) = _
    refine (GeneralLinear.map_diagonalTorusUnits e.toAlgHom.toRingHom _).trans ?_
    exact congrArg (GeneralLinear.diagonalTorusUnits.{0, 0} (Fin n) S) (funext fun p =>
      hu (some (i, p.down)))
  · exact hu none

omit [Algebra ℚ L] in
private theorem repr_dualIncl (y : ℂ ⊗[L] W) (p : Fin m) :
    (b.baseChange S).repr (dualIncl W y) p =
      algebraMap ℂ S ((b.baseChange ℂ).repr y p) := by
  induction y using TensorProduct.inductionOn with
  | tmul z w => simp [Algebra.smul_def, IsScalarTower.algebraMap_apply L ℂ S]
  | add y z hy hz => simp only [map_add, Finsupp.add_apply, hy, hz]

/-- The actual coefficient Lie action on a split torus weight vector is the
pairing of its integral weight with the diagonal tangent coordinates. -/
def HarrisCoefficientDiagonalWeightStatement : Prop :=
  ∀ (B : (GeneralLinearProduct.diagonalRootDatum n J ℂ).Base)
    (wt : characterLattice T) (v : δ → ℂ) (y : ℂ ⊗[L] W),
    (fun p => (b.baseChange ℂ).repr y p) ∈ SplitPinning.representationWeightSpace
      (GeneralLinearProduct.diagonalSplitPinning n J ℂ B)
      (harrisSplitCoefficientRepresentation D C ρ b place) wt →
      D.coefficientLie ρ (D.harrisSplitDiagonalLie C place v) y =
        (∑ q, (splitTorus.characterLatticeEquiv ℂ δ wt q : ℂ) * v q) • y

set_option maxRecDepth 1024 in
set_option maxHeartbeats 600000 in
theorem coefficientLie_harrisSplitDiagonalLie_of_mem_weightSpace :
    HarrisCoefficientDiagonalWeightStatement D ρ C place b := by
  intro B wt v y hy
  let : IsAffineHom (Γ).X.hom := harrisSplitGroup_isAffineHom
  let : IsScalarTower ℚ ℝ S := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let : IsScalarTower ℚ L S := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let X := D.harrisSplitDiagonalLie C place v
  let e := C.scalarGroupSplitting D.totallyRealBasis S
  let t : Z ⟶ (T).X := (splitTorus.infinitesimalPoint (R := ℂc) δ ℂ v).val
  let x := t ≫ (j₀).hom.hom
  let g := harrisSplitAffinePointCoordinates (E := E) (n := n) K x
  let c : ℂ := ∑ q, (splitTorus.characterLatticeEquiv ℂ δ wt q : ℂ) * v q
  have hX : D.complexLieChartEquiv C X =
      HarrisLieAlgebra.mk (v none) (fun τ => Matrix.diagonal fun p => v (some (place τ, p))) :=
    (D.complexLieChartEquiv C).apply_symm_apply _
  have hg : e (D.complexLieTangentPoint X) = ((fun τ => g.1 (place τ)), g.2) := by
    have hc := harrisSplitAffinePointCoordinates_infinitesimalDiagonal (E := E) (n := n) v
    change g = _ at hc
    rw [hc]
    apply Prod.ext
    · funext τ
      apply Units.ext
      change ((e (D.complexLieTangentPoint X)).1 τ : Matrix (Fin n) (Fin n) S) =
        Matrix.diagonal (fun p => (diagonalInfinitesimalUnit (v (some (place τ, p))) : S))
      rw [D.scalarGroupSplitting_complexLieTangentPoint_matrix C, hX]
      ext i j
      simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
        Matrix.diagonal_apply, coe_diagonalInfinitesimalUnit]
      split_ifs with h
      · simp [h, DualRing.eps_mul_algebraMap]
      · simp [h]
    · apply Units.ext
      change ((e (D.complexLieTangentPoint X)).2 : S) = (diagonalInfinitesimalUnit (v none) : S)
      rw [D.scalarGroupSplitting_complexLieTangentPoint_multiplier C X, hX,
        coe_diagonalInfinitesimalUnit]
      rfl
  have hpoint : e.symm ((fun τ => g.1 (place τ)), g.2) = D.complexLieTangentPoint X :=
    e.symm_apply_eq.mpr hg.symm
  have hχ : (Lie.characterValue (A := S) wt t).val =
      (1 : S) + c • (DualRing.eps : S) :=
    congrArg (fun z : (DualNumber ℂ)ˣ => show S from z.val)
      (splitTorus.characterValue_infinitesimalPoint (A := ℂ) δ wt v) |>.trans
        (coe_diagonalInfinitesimalUnit c)
  let r := harrisSplitCoefficientRepresentation D C ρ b place
  have hw := (SplitPinning.mem_representationWeightSpace_iff_affine
    (GeneralLinearProduct.diagonalSplitPinning n J ℂ B) r wt _).mp hy K t
  change ((r.affineMatrix K x : GL (Fin m) S) : Matrix (Fin m) (Fin m) S) *ᵥ
      (fun i => algebraMap ℂ S ((b.baseChange ℂ).repr y i)) =
    (Lie.characterValue (A := S) wt t).val •
      (fun i => algebraMap ℂ S ((b.baseChange ℂ).repr y i)) at hw
  simp_rw [← repr_dualIncl b y] at hw
  have hm := harrisSplitCoefficientRepresentation_affineMatrix_mulVec
    D C ρ b place S x (dualIncl W y)
  change ((r.affineMatrix K x : GL (Fin m) S) : Matrix (Fin m) (Fin m) S) *ᵥ
      (b.baseChange S).repr (dualIncl W y) =
    (b.baseChange S).repr (ρ.act S ((σ).towerPoints L S
      (e.symm ((fun τ => g.1 (place τ)), g.2))) (dualIncl W y)) at hm
  rw [hpoint, D.act_complexLieTangentPoint_coefficientLie ρ X y] at hm
  rw [hχ] at hw
  have hs : (1 + c • (DualRing.eps : S)) • dualIncl W y =
      dualIncl W y + dualEps W (c • y) := by
    rw [add_smul, one_smul, smul_assoc, eps_smul_dualIncl, map_smul]
  have he : dualIncl W y + dualEps W (D.coefficientLie ρ X y) =
      dualIncl W y + dualEps W (c • y) := by
    apply (b.baseChange S).repr.injective
    ext p
    rw [← hs, map_smul]
    exact (congrFun hm p).symm.trans (congrFun hw p)
  simpa only [map_add, dualSnd_dualIncl, dualSnd_dualEps, zero_add] using
    congrArg (dualSnd W) he

end Diagonal

end Langlands.Shimura.CentralSimpleUnitaryData
