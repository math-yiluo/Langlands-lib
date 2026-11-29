import Langlands.BaseChange.TwistedLocalDescent.ChartLinear
import Langlands.BaseChange.TwistedOrbitalFibreIntegration
import Langlands.Group.GL.UnipotentEntries

/-! # Linear coordinates for the two-block twisted radical fibre -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear TwistedLocalDescent

universe u v

variable {E : Type v} [Field E] {n : ℕ} (B : BlockShape n)

local notation "Mat" => Matrix (Fin n) (Fin n) E
local notation "L" => lowerLie (E := E) B
local notation "G" => GeneralLinear n E
local notation "U" => B.unipotentSubgroup E

private theorem transpose_mem_lowerLie_iff_upperBlocks (X : Mat) :
    X.transpose ∈ L ↔ X ∈ B.upperBlocks E E := by
  have hblock (x : B.Index) : B.coordinateBlock (B.indexEquiv x) = x.1 := by
    simp [BlockShape.coordinateBlock]
  rw [mem_lowerLie, BlockShape.mem_upperBlocks]
  constructor
  · intro h x y hxy
    exact h _ _ (by simpa only [hblock] using not_lt.mp hxy)
  · intro h a b hab
    obtain ⟨x, rfl⟩ := B.indexEquiv.surjective a
    obtain ⟨y, rfl⟩ := B.indexEquiv.surjective b
    exact h y x (not_lt.mpr (by simpa only [hblock] using hab))

private theorem transpose_sub_one_mem_lowerLie_iff (g : G) :
    (g.val - 1).transpose ∈ L ↔ g ∈ U :=
  (transpose_mem_lowerLie_iff_upperBlocks B _).trans
    (B.mem_unipotentSubgroup_iff_sub_one_mem E E g).symm

private theorem transpose_mul_transpose_eq_zero (hB : B.length ≤ 2) (X Y : L) :
    X.val.transpose * Y.val.transpose = 0 := by
  have hupper (Z : L) : Z.val.transpose ∈ B.upperBlocks E E :=
    (transpose_mem_lowerLie_iff_upperBlocks B Z.val.transpose).mp
      (by simpa only [Matrix.transpose_transpose] using Z.property)
  exact B.upperBlocks_mul_eq_zero E hB (hupper X) (hupper Y)

private def oneAddTranspose (hB : B.length ≤ 2) (X : L) : G where
  val := 1 + X.val.transpose
  inv := 1 - X.val.transpose
  val_inv := by
    rw [add_mul, one_mul, mul_sub, mul_one, transpose_mul_transpose_eq_zero B hB X X, sub_zero,
      sub_add_cancel]
  inv_val := by
    rw [mul_add, mul_one, sub_mul, one_mul, transpose_mul_transpose_eq_zero B hB X X, sub_zero,
      sub_add_cancel]

section Topology

variable [TopologicalSpace E] [IsTopologicalRing E]

/-- Coordinates `u ↦ (u − 1)ᵀ` identify the two-block radical with the additive strictly
block lower matrices, viewed multiplicatively. -/
def twoBlockRadicalCoordinates (hB : B.length ≤ 2) : U ≃ₜ* Multiplicative L where
  toFun u := Multiplicative.ofAdd ⟨(u.val.val - 1).transpose,
    (transpose_sub_one_mem_lowerLie_iff B u.val).mpr u.property⟩
  invFun X := ⟨oneAddTranspose B hB X.toAdd, by
    rw [← transpose_sub_one_mem_lowerLie_iff]
    change (1 + X.toAdd.val.transpose - 1).transpose ∈ L
    simp⟩
  left_inv u := by
    apply Subtype.ext
    apply Units.ext
    change 1 + (u.val.val - 1).transpose.transpose = u.val.val
    rw [Matrix.transpose_transpose, add_sub_cancel]
  right_inv X := by
    apply (Multiplicative.toAdd).injective
    apply Subtype.ext
    change (1 + X.toAdd.val.transpose - 1).transpose = X.toAdd.val
    rw [add_sub_cancel_left, Matrix.transpose_transpose]
  map_mul' u v := by
    apply (Multiplicative.toAdd).injective
    apply Subtype.ext
    let X : L := ⟨(u.val.val - 1).transpose,
      (transpose_sub_one_mem_lowerLie_iff B u.val).mpr u.property⟩
    let Y : L := ⟨(v.val.val - 1).transpose,
      (transpose_sub_one_mem_lowerLie_iff B v.val).mpr v.property⟩
    change (u.val.val * v.val.val - 1).transpose = X.val + Y.val
    have hX : u.val.val = 1 + X.val.transpose := by
      dsimp only [X]
      rw [Matrix.transpose_transpose, add_sub_cancel]
    have hY : v.val.val = 1 + Y.val.transpose := by
      dsimp only [Y]
      rw [Matrix.transpose_transpose, add_sub_cancel]
    rw [hX, hY, add_mul, one_mul, mul_add, mul_one, transpose_mul_transpose_eq_zero B hB X Y,
      add_zero, add_assoc, add_sub_cancel_left, Matrix.transpose_add, Matrix.transpose_transpose,
      Matrix.transpose_transpose, add_comm]
  continuous_toFun := by
    change Continuous (fun u : U => (⟨(u.val.val - 1).transpose, _⟩ : L))
    exact ((Units.continuous_val.comp continuous_subtype_val).sub continuous_const).matrix_transpose |>.subtype_mk _
  continuous_invFun := by
    change Continuous (fun X : L => (⟨oneAddTranspose B hB X, _⟩ : U))
    apply Continuous.subtype_mk
    apply Units.continuous_iff.mpr
    exact ⟨continuous_const.add continuous_subtype_val.matrix_transpose,
      continuous_const.sub continuous_subtype_val.matrix_transpose⟩

end Topology

variable {F : Type u} [Field F] [Algebra F E] (σ : E ≃ₐ[F] E)

local notation "Lt" => Submodule.restrictScalars F L
local notation "Pt" => Submodule.restrictScalars F (lowerParabolicLie (E := E) B)

private theorem transpose_matrixSigma_mem_lowerLie (X : L) :
    (matrixSigma σ X.val.transpose).transpose ∈ L := by
  intro a b hab
  rw [Matrix.transpose_apply, matrixSigma_apply, Matrix.transpose_apply, X.property a b hab,
    map_zero]

private theorem transpose_linearAdjoint_mem_lowerLie (d : B.Levi E) (X : L) :
    (linearAdjoint (B.leviEmbedding E d) X.val.transpose).transpose ∈ L := by
  intro a b hab
  rw [Matrix.transpose_apply]
  apply linearAdjoint_leviEmbedding_apply_eq_zero
  intro c e hc he
  exact X.property e c (by rwa [he, hc])

/-- The operator `σ − Ad(d)⁻¹` on the upper nilradical, in transposed coordinates. -/
def twistedUpperRadicalOperator (d : B.Levi E) : Module.End F Lt :=
  let t := (Matrix.transposeLinearEquiv (Fin n) (Fin n) F E).toLinearMap
  (t ∘ₗ twistedOperator B σ d ∘ₗ t).restrict (p := Lt) (q := Lt) (fun X hX => by
    change (matrixSigma σ X.transpose -
      linearAdjoint (B.leviEmbedding E d⁻¹) X.transpose).transpose ∈ L
    rw [Matrix.transpose_sub]
    exact sub_mem (transpose_matrixSigma_mem_lowerLie B σ ⟨_, hX⟩)
      (transpose_linearAdjoint_mem_lowerLie B d⁻¹ ⟨_, hX⟩))

@[simp]
theorem twistedUpperRadicalOperator_apply (d : B.Levi E) (X : Lt) :
    (twistedUpperRadicalOperator B σ d X).val =
      (twistedOperator B σ d X.val.transpose).transpose := rfl

/-- The quotient by the opposite parabolic Lie algebra has the same coordinates as the
upper nilradical, given by inclusion of the transpose of a strictly block lower matrix. -/
private def upperRadicalQuotientEquiv : Lt ≃ₗ[F] Mat ⧸ Pt := by
  let t := (Matrix.transposeLinearEquiv (Fin n) (Fin n) F E).toLinearMap
  let i : Lt →ₗ[F] Mat ⧸ Pt := Submodule.mkQ Pt ∘ₗ t ∘ₗ Submodule.subtype Lt
  refine LinearEquiv.ofBijective i ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro X hX
    change (Submodule.Quotient.mk X.val.transpose : Mat ⧸ Pt) = 0 at hX
    have h := (Submodule.Quotient.mk_eq_zero Pt).mp hX
    apply Subtype.ext
    ext a b
    rcases lt_or_ge (B.coordinateBlock b) (B.coordinateBlock a) with hab | hab
    · exact h b a hab
    · exact X.property a b hab
  · intro q
    refine Submodule.Quotient.induction_on Pt q (fun X => ?_)
    refine ⟨⟨lowerPartLinear (F := F) B X.transpose, lowerPartLinear_apply_mem B _⟩, ?_⟩
    change Submodule.Quotient.mk (lowerPartLinear (F := F) B X.transpose).transpose =
      (Submodule.Quotient.mk X : Mat ⧸ Pt)
    rw [Submodule.Quotient.eq]
    intro a b hab
    simp [lowerPartLinear, hab]

private theorem upperRadicalQuotientEquiv_apply (X : Lt) :
    upperRadicalQuotientEquiv (F := F) B X = Submodule.Quotient.mk X.val.transpose := rfl

/-- The relative discriminant is the product of the twisted determinants on the
strictly block lower and upper nilradicals. -/
theorem twistedRelativeParabolicDiscriminant_eq_det_lower_mul_det_upper [FiniteDimensional F E]
    (d : B.Levi E) :
    twistedRelativeParabolicDiscriminant B σ d =
      LinearMap.det ((twistedOperator B σ d).restrict (twistedOperator_le_lowerLie B σ d)) *
        (twistedUpperRadicalOperator B σ d).det := by
  rw [twistedRelativeParabolicDiscriminant_eq_mul_det_quotient]
  congr 1
  let e : Lt ≃ₗ[F] Mat ⧸ Pt := upperRadicalQuotientEquiv (E := E) (F := F) B
  rw [← LinearMap.det_conj (twistedUpperRadicalOperator B σ d) e]
  congr 1
  apply LinearMap.ext
  intro q
  obtain ⟨X, rfl⟩ := e.surjective q
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearEquiv.symm_apply_apply]
  dsimp only [e]
  rw [upperRadicalQuotientEquiv_apply, Submodule.mapQ_apply, upperRadicalQuotientEquiv_apply,
    twistedUpperRadicalOperator_apply, Matrix.transpose_transpose]

section Fibre

variable [TopologicalSpace F] [TopologicalSpace E] [ValuativeRel E]
  [IsNonarchimedeanLocalField E] [IsModuleTopology F E]

/-- The actual radical fibre is `σ − Ad(d)⁻¹` in the linear coordinates. -/
theorem twoBlockRadicalCoordinates_twistedRadicalFibre (hB : B.length ≤ 2)
    (d : B.Levi E) (u : U) :
    (twoBlockRadicalCoordinates B hB (twistedRadicalFibre σ B d u)).toAdd =
      twistedUpperRadicalOperator B σ d (twoBlockRadicalCoordinates B hB u).toAdd := by
  let X : Lt := (twoBlockRadicalCoordinates B hB u).toAdd
  have hu : u.val = oneAddTranspose B hB X :=
    (congrArg Subtype.val ((twoBlockRadicalCoordinates B hB).symm_apply_apply u)).symm
  let D := B.leviEmbedding E d
  let A := linearAdjoint (B.leviEmbedding E d⁻¹) X.val.transpose
  let S := matrixSigma σ X.val.transpose
  have hA : A.transpose ∈ L := transpose_linearAdjoint_mem_lowerLie B d⁻¹ X
  have hS : S.transpose ∈ L := transpose_matrixSigma_mem_lowerLie B σ X
  have hAS := transpose_mul_transpose_eq_zero B hB (⟨A.transpose, hA⟩ : L) ⟨S.transpose, hS⟩
  change A.transpose.transpose * S.transpose.transpose = 0 at hAS
  simp only [Matrix.transpose_transpose] at hAS
  have hconj : D⁻¹.val * (1 - X.val.transpose) * D.val = 1 - A := by
    rw [mul_sub, mul_one, sub_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_assoc]
    simp only [A, D, map_inv, inv_inv, linearAdjoint]
    rfl
  apply Subtype.ext
  change ((twistedRadicalFibre σ B d u).val.val - 1).transpose =
    (twistedUpperRadicalOperator B σ d X).val
  rw [coe_twistedRadicalFibre, twistedUpperRadicalOperator_apply]
  congr 1
  change D⁻¹.val * u.val⁻¹.val * D.val * (u.val.val.map σ) - 1 = S - A
  rw [hu]
  change D⁻¹.val * (1 - X.val.transpose) * D.val * ((1 + X.val.transpose).map σ) - 1 = _
  have hmap : (1 + X.val.transpose).map σ = 1 + S := by
    change (RingHom.mapMatrix (σ : E →+* E)) (1 + X.val.transpose) = 1 + S
    rw [map_add, map_one]
    rfl
  rw [hconj, hmap, sub_mul, one_mul, mul_add, mul_one, hAS, add_zero]
  abel

end Fibre

end Langlands.BaseChange
