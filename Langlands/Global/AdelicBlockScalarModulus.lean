import Langlands.Global.Factors.CuspidalPairLeviCoordinates
import Langlands.Global.Factors.CuspidalPairInducedIntegrability
import Langlands.Global.Factors.CuspidalPairPoleStatement
import Langlands.Global.Factors.CuspidalSplitCentreUnitaryProof
import Langlands.Global.AdelicBlockAutomorphicSections
import Langlands.Global.AdelicSquareIntegrableInducedForms
import Langlands.GroupScheme.Dynamic.RepresentedStructure
import Langlands.GroupScheme.Dynamic.CentralizerReductiveTransport
import Langlands.GroupScheme.Dynamic.ParabolicLieDecomposition
import Langlands.GroupScheme.Lie.AdjointDeterminantReductiveProof
import Langlands.GroupScheme.Lie.GeneralLinearAdjoint
import Langlands.BaseChange.TwistedLocalDescent.BlockDeterminant

/-! # The parabolic modulus at block scalars and square-integrable block sections

For a standard block shape `B` of `GL_n`, the half modulus `δ_P^{1/2}` of the block parabolic
scheme, evaluated at a Levi point whose blocks are scalars, is the positive matrix half character
`leviHalfCharacter` of the blocks. Consequently, a smooth `K`-finite section induced from cuspidal,
jointly admissible block realizations that are invariant under the positive real scalars is a
square-integrable induced form for the block parabolic. See the paired Markdown. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 120000

open CategoryTheory AlgebraicGeometry NumberField Opposite TensorProduct
open scoped CategoryTheory.MonObj NNReal TensorProduct

namespace Langlands.Global.AdelicBlockScalarModulus

open Langlands.Automorphic Langlands.Automorphic.GroupSchemeFunctions
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear Langlands.GroupScheme.Dynamic
open AdelicGroupPoints GeneralLinearGroupPoints AdelicBlockEisensteinGeometry
  AdelicBlockDeterminantCharacter AdelicBlockParabolic AdelicBlockScalarSections PrimitiveAdelicHeight

variable (F : Type) [Field F] [NumberField F] {n : ℕ} (B : Langlands.GeneralLinear.BlockShape n)

local notation "𝕜" => CommRingCat.of F
local notation "GLG" => groupScheme (Fin n) 𝕜
local notation "wt" => blockShapeWeight B
local notation "P" => blockParabolicScheme (Fin n) 𝕜 wt
local notation "U" => blockUnipotentScheme (Fin n) 𝕜 wt
local notation "M" => blockLeviScheme (Fin n) 𝕜 wt
local notation "p" => blockParabolicHom (Fin n) 𝕜 wt
local notation "mG" => blockLeviHom (Fin n) 𝕜 wt
local notation "uG" => blockUnipotentHom (Fin n) 𝕜 wt
local notation "l" => blockLeviInclusion F B
local notation "iU" => blockUnipotentInclusion F B
local notation "hP" => isRepresentedBy_parabolic_diagonalCocharacter (Fin n) 𝕜 wt
local notation "hM" => isRepresentedBy_centralizer_diagonalCocharacter (Fin n) 𝕜 wt
local notation "hU" => isRepresentedBy_unipotent_diagonalCocharacter (Fin n) 𝕜 wt

private local instance blockScalarModulusGLAffineHom : IsAffineHom (GLG).X.hom :=
  isAffineHom_groupScheme _ _
private local instance blockScalarModulusGLAffine : IsAffine (GLG).X.left :=
  isAffine_groupScheme (Fin n) _
private local instance blockScalarModulusGLFiniteType : LocallyOfFiniteType (GLG).X.hom :=
  have := (isConnectedReductive_generalLinear F (Fin n)).smooth
  inferInstance
private local instance blockScalarModulusUnipotentAffineHom : IsAffineHom (U).X.hom :=
  (isClosedSubgroup_blockUnipotentHom (Fin n) 𝕜 wt).isAffineHom
private local instance blockScalarModulusUnipotentAffine : IsAffine (U).X.left :=
  isAffine_of_isAffineHom (U).X.hom
private local instance blockScalarModulusParabolicAffine : IsAffine (P).X.left :=
  blockParabolic_isAffine F B
private local instance blockScalarModulusParabolicFiniteType : LocallyOfFiniteType (P).X.hom :=
  IsClosedSubgroup.locallyOfFiniteType (isClosedSubgroup_blockParabolicHom (Fin n) 𝕜 wt)
private local instance blockScalarModulusLeviAffine : IsAffine (M).X.left :=
  have := (blockLevi_isConnectedReductive F B).isAffineHom
  isAffine_of_isAffineHom (M).X.hom
private local instance blockScalarModulusLeviFiniteType : LocallyOfFiniteType (M).X.hom :=
  have := (blockLevi_isConnectedReductive F B).smooth
  inferInstance
private local instance blockScalarModulusUnipotentFiniteType : LocallyOfFiniteType (U).X.hom :=
  IsClosedSubgroup.locallyOfFiniteType (isClosedSubgroup_blockUnipotentHom (Fin n) 𝕜 wt)
private local instance blockScalarModulusUnipotentMono : Mono (uG).hom.hom := (hU).1

section Combinatorics

/-- The strictly block-upper positions `(a, b)`: the block of `a` precedes the block of `b`. -/
abbrev UpperEntries := {ij : Fin n × Fin n // wt ij.2 < wt ij.1}

/-- A product over the strictly block-upper positions of a quotient of block values, grouped by
pairs of blocks. -/
theorem prod_upperEntries {G : Type*} [CommGroup G] (x : Fin B.length → G) :
    ∏ ij : UpperEntries B, x (B.coordinateBlock ij.val.1) / x (B.coordinateBlock ij.val.2) =
      ∏ i, ∏ j ∈ Finset.univ.filter (fun j => i < j), (x i / x j) ^ (B.size i * B.size j) := by
  classical
  let f : Fin n × Fin n → G := fun ij => x (B.coordinateBlock ij.1) / x (B.coordinateBlock ij.2)
  have h1 : ∏ ij : UpperEntries B, f ij.val =
      ∏ ij : Fin n × Fin n, if wt ij.2 < wt ij.1 then f ij else 1 := by
    rw [← Finset.prod_filter]
    exact (Finset.prod_subtype _ (fun ij => by simp) f).symm
  change ∏ ij : UpperEntries B, f ij.val = _
  rw [h1, Fintype.prod_prod_type, ← B.indexEquiv.prod_comp, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h2 (a : Fin (B.size i)) : (∏ b : Fin n,
      if wt b < wt (B.indexEquiv ⟨i, a⟩) then f (B.indexEquiv ⟨i, a⟩, b) else 1) =
        ∏ j ∈ Finset.univ.filter (fun j => i < j), (x i / x j) ^ B.size j := by
    rw [← B.indexEquiv.prod_comp, Fintype.prod_sigma, Finset.prod_filter]
    refine Finset.prod_congr rfl fun j _ => ?_
    have h3 (b : Fin (B.size j)) :
        (if wt (B.indexEquiv ⟨j, b⟩) < wt (B.indexEquiv ⟨i, a⟩) then
          f (B.indexEquiv ⟨i, a⟩, B.indexEquiv ⟨j, b⟩) else 1) = if i < j then x i / x j else 1 := by
      change (if wt (B.index j b) < wt (B.index i a) then
        x (B.coordinateBlock (B.index i a)) / x (B.coordinateBlock (B.index j b)) else 1) = _
      rw [Langlands.BaseChange.TwistedLocalDescent.coordinateBlock_index, Langlands.BaseChange.TwistedLocalDescent.coordinateBlock_index]
      exact if_congr (blockShapeWeight_lt_iff B b a) rfl rfl
    rw [Finset.prod_congr rfl fun b _ => h3 b, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    split_ifs <;> simp
  rw [Finset.prod_congr rfl fun a _ => h2 a, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← pow_mul, Nat.mul_comm]

end Combinatorics

section Coordinates

variable (A : Type) [CommRing A] [Algebra F A]

local notation "DU" => Additive (lieKernel U A)
local notation "Mat" => Matrix (Fin n) (Fin n) A
local notation "Sε" => CommAlgCat.of F (DualNumber A)

private def radicalTangentMatrix : DU →ₗ[A] Mat :=
  (GeneralLinear.DualNumber.pointKernelLinearEquiv (R := 𝕜) (A := A)).symm.toLinearMap.comp
    (Lie.targetMapLinear uG A)

omit [NumberField F] in
private theorem radicalTangentMatrix_injective :
    Function.Injective (radicalTangentMatrix F B A) :=
  fun x y h => by
    let e := GeneralLinear.DualNumber.pointKernelLinearEquiv (R := 𝕜) (A := A) (n := Fin n)
    have he : e.symm (Lie.targetMapLinear uG A x) = e.symm (Lie.targetMapLinear uG A y) := h
    exact (Lie.targetMapLinear_injective uG A) (e.symm.injective he)

private theorem matrixUnit_mem_blockRadical (X : Mat) :
    GeneralLinear.DualNumber.matrixUnit X ∈ blockUnipotentSubgroup (DualNumber A) wt ↔
      ∀ i j, wt i ≤ wt j → X i j = 0 := by
  rw [mem_blockUnipotentSubgroup]
  simp only [GeneralLinear.DualNumber.matrixUnit_val, Matrix.add_apply,
    GeneralLinear.DualNumber.epsilonMatrix_apply]
  refine ⟨fun h i j hij => ?_, fun h i j hij => ?_⟩
  · exact congrArg TrivSqZeroExt.snd (add_left_cancel ((h i j hij).trans (add_zero _).symm))
  · rw [h i j hij, TrivSqZeroExt.inr_zero, add_zero]

omit [NumberField F] in
private theorem radicalTangentMatrix_mem_range (X : Mat) :
    X ∈ LinearMap.range (radicalTangentMatrix F B A) ↔ ∀ i j, wt i ≤ wt j → X i j = 0 := by
  let e := GeneralLinear.DualNumber.pointKernelLinearEquiv (R := 𝕜) (A := A) (n := Fin n)
  let x := (e X).toMul.val
  have hx : affinePointsEquiv (Fin n) 𝕜 Sε x = GeneralLinear.DualNumber.matrixUnit X :=
    GeneralLinear.DualNumber.pointUnit_matrix X
  have h : x ∈ (blockUnipotent (Fin n) 𝕜 wt).carrier _ ↔ ∀ i j, wt i ≤ wt j → X i j = 0 := by
    rw [blockUnipotent, mem_ofMatrixSubgroups_affinePoints_iff
      (hH := fun f _ hf => map_mem_blockUnipotentSubgroup wt f.hom hf), hx,
      matrixUnit_mem_blockRadical]
  refine ⟨?_, ?_⟩
  · rintro ⟨Y, rfl⟩
    apply h.mp
    change (e ((radicalTangentMatrix F B A) Y)).toMul.val ∈ _
    have he : e ((radicalTangentMatrix F B A) Y) = Lie.targetMapLinear uG A Y :=
      e.apply_symm_apply _
    rw [he, lieKernelTargetLinear_val, ← (isRepresentedBy_blockUnipotent (Fin n) 𝕜 wt).2]
    exact ⟨Y.toMul.val, rfl⟩
  · intro hX
    have hy := h.mpr hX
    rw [← (isRepresentedBy_blockUnipotent (Fin n) 𝕜 wt).2] at hy
    obtain ⟨y, hy⟩ := hy
    change y ≫ (uG).hom.hom = x at hy
    have hy' : y ∈ lieKernel U A := by
      apply mem_lieKernel_of_comp uG y
      rw [hy]
      exact (e X).toMul.property
    refine ⟨Additive.ofMul ⟨y, hy'⟩, ?_⟩
    apply e.injective
    change e (e.symm _) = _
    rw [e.apply_symm_apply]
    apply Additive.toMul.injective
    apply Subtype.ext
    exact hy

omit [NumberField F] in
private def radicalTangentCoordinates : DU ≃ₗ[A] (UpperEntries B → A) := by
  classical
  let T := radicalTangentMatrix F B A
  let L : DU →ₗ[A] (UpperEntries B → A) :=
    { toFun := fun x ij => T x ij.val.1 ij.val.2
      map_add' x y := by ext ij; exact congrArg (fun Z : Mat => Z ij.val.1 ij.val.2) (T.map_add x y)
      map_smul' c x := by
        ext ij
        exact congrArg (fun Z : Mat => Z ij.val.1 ij.val.2) (T.map_smul c x) }
  refine LinearEquiv.ofBijective L ⟨?_, ?_⟩
  · intro x y h
    apply radicalTangentMatrix_injective
    ext i j
    by_cases hij : wt j < wt i
    · exact congrFun h ⟨(i, j), hij⟩
    · exact ((radicalTangentMatrix_mem_range F B A (T x)).mp ⟨x, rfl⟩ i j
        (le_of_not_gt hij)).trans
        (((radicalTangentMatrix_mem_range F B A (T y)).mp ⟨y, rfl⟩ i j (le_of_not_gt hij)).symm)
  · intro f
    let X : Mat := Matrix.of fun i j => if hij : wt j < wt i then f ⟨(i, j), hij⟩ else 0
    obtain ⟨y, hy⟩ := (radicalTangentMatrix_mem_range F B A X).mpr
      (fun i j hij => dite_eq_right (not_lt_of_ge hij))
    refine ⟨y, funext fun ij => ?_⟩
    change T y ij.val.1 ij.val.2 = _
    rw [hy]
    exact dite_eq_left ij.property

omit [NumberField F] in
private theorem radicalTangentCoordinates_apply (x : DU) (ij : UpperEntries B) :
    radicalTangentCoordinates F B A x ij = radicalTangentMatrix F B A x ij.val.1 ij.val.2 := rfl

end Coordinates

section ScalarAction

variable (A : Type) [CommRing A] [Algebra F A]

local notation "S" => CommAlgCat.of F A
local notation "action" => centralizerAdjointAction (hM) (hU)
local notation "aGL" => affinePointsEquiv (Fin n) 𝕜 S

omit [NumberField F] in
private theorem radicalTangentMatrix_differential (m : Lie.AffinePoints M A)
    (x : Additive (lieKernel U A)) :
    radicalTangentMatrix F B A ((action).differential m x) =
      ((aGL) (m ≫ (mG).hom.hom)).val * radicalTangentMatrix F B A x *
        (((aGL) (m ≫ (mG).hom.hom))⁻¹ : GL (Fin n) A).val := by
  let e := GeneralLinear.DualNumber.pointKernelLinearEquiv (R := 𝕜) (A := A) (n := Fin n)
  have h (y : Additive (lieKernel U A)) :
      e (radicalTangentMatrix F B A y) = Lie.targetMapLinear uG A y := e.apply_symm_apply _
  apply e.injective
  rw [h, ← GeneralLinear.DualNumber.adjoint_pointKernelLinearEquiv, h]
  apply Additive.toMul.injective
  apply Subtype.ext
  rw [lieKernelTargetLinear_val, AutomorphicAction.differential_val,
    centralizerAdjointAction_act_comp, adjoint_val, lieKernelTargetLinear_val]
  rfl

omit [NumberField F] in
private theorem leviEmbedding_scalar_diagonal (z : Fin B.length → Aˣ) :
    (B.leviEmbedding A (fun i => Matrix.GeneralLinearGroup.scalar (Fin (B.size i)) (z i))).val =
      Matrix.diagonal (fun j => (z (B.coordinateBlock j)).val) := by
  ext i j
  obtain ⟨k, a, rfl⟩ := exists_eq_index B i
  obtain ⟨k', b, rfl⟩ := exists_eq_index B j
  by_cases h : k = k'
  · subst k'
    rw [B.leviEmbedding_apply_same, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
    change _ = if B.index k a = B.index k b then
      (z (B.coordinateBlock (B.index k a))).val else 0
    rw [Langlands.BaseChange.TwistedLocalDescent.coordinateBlock_index]
    change (if a = b then (z k).val else 0) = _
    by_cases hab : a = b
    · subst b
      simp only [ite_true]
    · simp only [hab, (B.index k).injective.ne hab, ite_false]
  · rw [B.leviEmbedding_apply_ne _ _ _ _ h, Matrix.diagonal_apply_ne]
    exact fun e => h (congrArg Sigma.fst ((index_eq_index_iff B a b).mp e))

omit [NumberField F] in
/-- In the coordinates of the strictly block-upper entries, a block scalar Levi point acts on the
Lie algebra of the unipotent radical by multiplying the entry `(a, b)` with `z_{[a]} / z_{[b]}`. -/
private theorem radicalTangentCoordinates_differential (m : Lie.AffinePoints M A)
    (z : Fin B.length → Aˣ)
    (hm : ∀ i : Fin B.length, blockLeviAffineEquiv F B S m i =
      Matrix.GeneralLinearGroup.scalar (Fin (B.size i)) (z i))
    (x : Additive (lieKernel U A)) (ij : UpperEntries B) :
    radicalTangentCoordinates F B A ((action).differential m x) ij =
      ((z (B.coordinateBlock ij.val.1) / z (B.coordinateBlock ij.val.2) : Aˣ) : A) *
        radicalTangentCoordinates F B A x ij := by
  have hdiag : ((aGL) (m ≫ (mG).hom.hom)).val =
      Matrix.diagonal (fun j => (z (B.coordinateBlock j)).val) := by
    change (affinePointsEquiv (Fin n) 𝕜 S ((M).affinePointsTarget mG S m)).val = _
    rw [← leviEmbedding_blockLeviAffineEquiv, funext hm, leviEmbedding_scalar_diagonal]
  have hdiag_inv : (((aGL) (m ≫ (mG).hom.hom))⁻¹ : GL (Fin n) A).val =
      Matrix.diagonal (fun j => ((z (B.coordinateBlock j))⁻¹).val) := by
    have hm' : blockLeviAffineEquiv F B S m⁻¹ = fun i =>
        Matrix.GeneralLinearGroup.scalar (Fin (B.size i)) ((z i)⁻¹) := by
      rw [map_inv, funext hm]
      funext i
      exact (map_inv _ _).symm
    change (((aGL) ((M).affinePointsTarget mG S m))⁻¹ : GL (Fin n) A).val = _
    rw [← map_inv, ← map_inv, ← leviEmbedding_blockLeviAffineEquiv, hm',
      leviEmbedding_scalar_diagonal]
  rw [radicalTangentCoordinates_apply, radicalTangentCoordinates_apply,
    radicalTangentMatrix_differential, hdiag, hdiag_inv, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [div_eq_mul_inv, Units.val_mul]
  ring

omit [NumberField F] in
/-- The determinant of the adjoint action of a block scalar Levi point on the Lie algebra of the
unipotent radical is the product of the entry factors. -/
private theorem det_radical_differential (m : Lie.AffinePoints M A) (z : Fin B.length → Aˣ)
    (hm : ∀ i : Fin B.length, blockLeviAffineEquiv F B S m i =
      Matrix.GeneralLinearGroup.scalar (Fin (B.size i)) (z i)) :
    LinearMap.det ((action).differential m).toLinearMap =
      ∏ ij : UpperEntries B,
        ((z (B.coordinateBlock ij.val.1) / z (B.coordinateBlock ij.val.2) : Aˣ) : A) := by
  classical
  let e := radicalTangentCoordinates F B A
  let c : UpperEntries B → A := fun ij =>
    ((z (B.coordinateBlock ij.val.1) / z (B.coordinateBlock ij.val.2) : Aˣ) : A)
  let D : (UpperEntries B → A) →ₗ[A] (UpperEntries B → A) := Matrix.toLin' (Matrix.diagonal c)
  have hconj : ((action).differential m).toLinearMap =
      (e.symm : (UpperEntries B → A) →ₗ[A] _) ∘ₗ D ∘ₗ (e.symm.symm : _ →ₗ[A] (UpperEntries B → A)) := by
    apply LinearMap.ext
    intro x
    apply e.injective
    funext ij
    simp only [LinearEquiv.coe_coe, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.symm_symm,
      LinearEquiv.apply_symm_apply, D, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
    exact radicalTangentCoordinates_differential F B A m z hm x ij
  rw [hconj, LinearMap.det_conj, LinearMap.det_toLin', Matrix.det_diagonal]

end ScalarAction

local notation "A" => Adeles F
local notation "S" => CommAlgCat.of F A

private theorem adjointDeterminant_at_blockScalar (m : AdelicGroupPoints F M)
    (z : Fin B.length → Ideles F)
    (hm : ∀ i : Fin B.length, matrixLeviPoint F B m i = AdelicGL.scalar F (B.size i) (z i)) :
    characterUnits F P (Lie.adjointDeterminantCharacter P).toMul S (map F M P l m) =
      ∏ ij : UpperEntries B, z (B.coordinateBlock ij.val.1) / z (B.coordinateBlock ij.val.2) := by
  classical
  let e := radicalTangentCoordinates F B A
  let c := Lie.finiteCoordinates M
  let : Module.Free A (Additive (lieKernel U A)) := Module.Free.of_equiv e.symm
  let : Module.Finite A (Additive (lieKernel U A)) := Module.Finite.equiv e.symm
  let : Module.Free A (Additive (lieKernel M A)) := Module.Free.of_equiv (c.equiv S).symm
  let : Module.Finite A (Additive (lieKernel M A)) := Module.Finite.equiv (c.equiv S).symm
  have hl : map F M P l m = m ≫ (centralizerToParabolic (hP) (hM)).hom.hom := by
    let : Mono (p).hom.hom := (hP).1
    apply (cancel_mono (p).hom.hom).mp
    change (m ≫ (l).hom.hom) ≫ (p).hom.hom =
      (m ≫ (centralizerToParabolic (hP) (hM)).hom.hom) ≫ (p).hom.hom
    simp only [Category.assoc, ← Grp.comp_hom_hom, blockLeviInclusion_comp,
      centralizerToParabolic_comp]
  have hMdet : LinearEquiv.det ((AutomorphicAction.conjugation (𝟙 M)).differential m) = 1 := by
    rw [← Lie.adjointDeterminantCharacter_affinePoints M S,
      Lie.connectedReductiveAdjointDeterminant F M (blockLevi_isConnectedReductive F B),
      rationalCharacters.comp_zero, map_one]
  change Gm.affinePointsEquiv ((algSpec 𝕜).obj (op S)).hom
    (map F M P l m ≫ (Lie.adjointDeterminantCharacter P).toMul.hom.hom) = _
  rw [Lie.adjointDeterminantCharacter_affinePoints P S, hl,
    det_conjugation_centralizerToParabolic (hP) (hM) (hU), hMdet, mul_one]
  apply Units.ext
  rw [LinearEquiv.coe_det, det_radical_differential F B A m z hm, Units.coe_prod]

/-- **Half modulus at block scalars.** On a Levi point of the block parabolic whose blocks are
scalars, the scheme half modulus `δ_P^{1/2}` is the positive matrix half character of the
blocks. -/
theorem parameterPower_halfModulus_of_blockScalar (m : AdelicGroupPoints F M)
    (z : Fin B.length → Ideles F)
    (hm : ∀ i : Fin B.length, matrixLeviPoint F B m i = AdelicGL.scalar F (B.size i) (z i)) :
    parameterPower F P (halfModulusParameter F P) (map F M P l m) =
      (leviHalfCharacter F B (matrixLeviPoint F B m) : ℂ) := by
  let q := map F M P l m
  have hchar : characterNorm F P (Lie.adjointDeterminantCharacter P).toMul q =
      leviCharacter F B (matrixLeviPoint F B m) := by
    change IdeleAbsoluteValue.full F
      (characterUnits F P (Lie.adjointDeterminantCharacter P).toMul S q) = _
    rw [adjointDeterminant_at_blockScalar F B m z hm, map_prod]
    simp only [map_div]
    rw [prod_upperEntries B (fun i => IdeleAbsoluteValue.full F (z i)), leviCharacter_apply]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    rw [hm i, hm j, determinantNorm_scalar, determinantNorm_scalar, ← pow_mul, ← pow_mul, div_pow,
      Nat.mul_comm (B.size j) (B.size i)]
  rw [parameterPower, halfModulusParameter, complexParameterPairing_tmul, characterLog_apply,
    hchar, coe_leviHalfCharacter, Real.coe_sqrt, Real.sqrt_eq_rpow]
  let s : ℝ := ((leviCharacter F B (matrixLeviPoint F B m) : ℝ≥0) : ℝ)
  have hs : 0 < s := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero _))
  change Complex.exp ((1 / 2) * ((Real.log s : ℝ) : ℂ)) = (↑(s ^ (1 / (2 : ℝ))) : ℂ)
  rw [Real.rpow_def_of_pos hs, Complex.ofReal_exp]
  push_cast
  ring_nf

section SquareIntegrable

local notation "K" => standardCompactPoints F n
local notation "hK" => isIwasawaCompact_blockParabolic F B
local notation "e" => adelicHomeomorph F n

variable {F B}

/-- **Split-component equivariance.** If every block realization is invariant under the positive
real scalars, every realized block section satisfies `φ(a g) = δ_P(a)^{1/2} φ(g)` on the
canonical split component `A_M` of the block Levi. -/
theorem splitEquivariant_of_fixedBlockScalars
    (T : ∀ i : Fin B.length, OperatorRealization F (B.size i))
    (hT : ∀ i (z : ℝ≥0ˣ) (v : (T i).Space) x,
      ContinuousRationalFunctions.evaluate F (B.size i) ((T i).toContinuous v)
        (AdelicGL.scalar F (B.size i) (PositiveRealIdeles.full F z) * x) =
        ContinuousRationalFunctions.evaluate F (B.size i) ((T i).toContinuous v) x)
    (f : RealizedSections F B T) : IsSplitComponentEquivariant p l (f.val ∘ e) := by
  intro a ha g
  choose z hz using fun i => exists_matrixLeviPoint_eq_positiveScalar F B ha i
  let m := matrixLeviPoint F B a
  have hfixed (w : FullLevi F B → ℂ) (hw : w ∈ coefficientValues F B T) (b : FullLevi F B) :
      w (m * b) = w b := by
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨v, rfl⟩ := hw
      unfold blockCoefficient
      refine Finset.prod_congr rfl fun i _ => ?_
      change ContinuousRationalFunctions.evaluate F (B.size i) ((T i).toContinuous (v i))
        (matrixLeviPoint F B a i * b i) = _
      rw [hz i, hT]
    | zero => rfl
    | add w w' _ _ hw hw' => simp only [Pi.add_apply, hw, hw']
    | smul c w _ hw => simp only [Pi.smul_apply, hw]
  obtain ⟨q, k, hk, rfl⟩ := (hK).exists_eq g
  let r₀ := blockParabolicPointsEquiv F B S (map F M P l a)
  let q₀ := blockParabolicPointsEquiv F B S q
  let k₀ : standardCompact F n := ⟨e k, hk⟩
  have hr₀ : r₀ = B.leviInParabolic (Adeles F) m :=
    blockParabolicPointsEquiv_blockLeviInclusion F B S a
  have hkq : e (map F P GLG p q * k) = q₀.val * k₀.val := by
    rw [map_mul]
    rfl
  have hkrq : e (map F P GLG p (map F M P l a) * (map F P GLG p q * k)) =
      (r₀ * q₀).val * k₀.val := by
    rw [map_mul, hkq, Subgroup.coe_mul, mul_assoc]
    rfl
  change f.val (e _) = _ * f.val (e _)
  rw [hkrq, hkq, scalarSection_apply_mul F B _ f (r₀ * q₀) k₀,
    scalarSection_apply_mul F B _ f q₀ k₀,
    parameterPower_halfModulus_of_blockScalar F B a (fun i => PositiveRealIdeles.full F (z i)) hz,
    map_mul, Units.val_mul, map_mul, hr₀, parabolicHalfCharacter_section, B.leviProjection_section,
    hfixed _ (f.property.2 k₀), mul_assoc]

/-- **Square-integrable block sections.** A smooth `K`-finite section induced from cuspidal,
jointly admissible block realizations that are invariant under the positive real scalars is a
square-integrable induced form (Lapid's space `A²_P`) for the block parabolic of `GL_n`. -/
theorem isSquareIntegrableInducedForm [CompactSpace (AdeleQuotient F)] (hn : 0 < n)
    (T : ∀ i : Fin B.length, OperatorRealization F (B.size i))
    (hcusp : ∀ i, (T i).IsCuspidal) (hadm : ∀ i, (T i).IsJointlyAdmissible)
    (hT : ∀ i (z : ℝ≥0ˣ) (v : (T i).Space) x,
      ContinuousRationalFunctions.evaluate F (B.size i) ((T i).toContinuous v)
        (AdelicGL.scalar F (B.size i) (PositiveRealIdeles.full F z) * x) =
        ContinuousRationalFunctions.evaluate F (B.size i) ((T i).toContinuous v) x)
    {d : ℕ} (hsmooth : SmoothOfRelativeDimension d (GLG).X.hom)
    (hcalc : AdelicDifferentialCommutator F GLG hsmooth) (f : smoothCompactFiniteSections F B T) :
    IsSquareIntegrableInducedForm K (hK).isCompact (MatrixRepresentation.standard (Fin n) 𝕜)
      hsmooth hcalc p iU l (smoothSectionOnScheme F B T f) := by
  have hauto : IsAutomorphicFunctionOn F GLG hsmooth hcalc (parabolicQuotientSubgroup F p iU l)
      ((K).comap (ofInfinite F GLG).toMonoidHom) (MatrixRepresentation.standard (Fin n) 𝕜)
      (smoothSectionOnScheme F B T f) := by
    rw [standardCompactPoints_comap_ofInfinite]
    exact SchemeSection.isAutomorphicFunctionOn F B T hn hadm hsmooth hcalc f
  have heq : IsSplitComponentEquivariant p l (smoothSectionOnScheme F B T f) :=
    splitEquivariant_of_fixedBlockScalars T hT f.val.val
  exact ⟨hauto, heq, integrable_weightedSquare_of_cuspidal F B T hcusp f _ rfl hauto.1 heq
    hauto.2.1.1⟩

end SquareIntegrable

end Langlands.Global.AdelicBlockScalarModulus
