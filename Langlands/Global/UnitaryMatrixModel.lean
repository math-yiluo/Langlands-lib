import Langlands.Global.UnitaryRealization
import Langlands.GroupScheme.HermitianIsometry
import Langlands.Endoscopy.Classical.UnitaryJacquetCell
import Langlands.Global.AdelicGroupLocalPoints

/-!
# The signed unitary group in base-field coordinates

Use the signed antidiagonal of `QuasiSplitUnitary.groupOf` and replace each
matrix entry by a two by two block. The isometry equation on the underlying
vector space uses the trace form. Commutation with the two basis scalars
imposes linearity over the quadratic extension.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped Matrix Kronecker CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.UnitaryMatrixModel

open _root_.Langlands.GroupScheme _root_.Langlands.GroupScheme.GeneralLinear
open _root_.Langlands.Endoscopy _root_.Langlands.Endoscopy.SelfDualBlocks
open _root_.Langlands.Shimura.KottwitzDual (signedAntidiagonal)

variable {F L : Type u} [Field F] [Field L] [Algebra F L]
  (β : Module.Basis (Fin 2) F L) (σ : L ≃ₐ[F] L) (d : ℕ)

/-- Base-field coordinates for a vector of length `d` over the extension. -/
abbrev Coord := Fin d × Fin 2

/-- Gram matrix of the trace of the signed form, linear in the first variable. -/
def gram : Matrix (Coord d) (Coord d) F :=
  signedAntidiagonal d F ⊗ₖ traceGram β σ

/-- Matrices of the action of the two basis scalars. -/
def basisScalars (k : Fin 2) : Matrix (Coord d) (Coord d) F :=
  realize β d (Matrix.scalar (Fin d) (β k))

/-- For a separable quadratic extension and its nonidentity automorphism,
the quasi-split signed unitary model over the base field. -/
abbrev groupScheme : GroupScheme (Spec (CommRingCat.of F)) :=
  HermitianIsometry.groupScheme (R := CommRingCat.of F) (gram β σ d) (basisScalars β d)

/-- The base-field matrix subgroup of the scheme. -/
abbrev matrixGroup : Subgroup (GL (Coord d) F) :=
  HermitianIsometry.subgroup (R := CommRingCat.of F) (gram β σ d) (basisScalars β d) F

/-- Realization on invertible matrices. -/
def realizeGL : GL (Fin d) L →* GL (Coord d) F :=
  Units.map (realize β d).toMonoidHom

theorem realizeGL_val (g : GL (Fin d) L) :
    (realizeGL β d g).val = realize β d g.val := rfl

theorem mem_matrixGroup_iff (g : GL (Coord d) F) :
    g ∈ matrixGroup β σ d ↔
      g.valᵀ * gram β σ d * g.val = gram β σ d ∧
        ∀ k, g.val * basisScalars β d k = basisScalars β d k * g.val := by
  have h : ∀ X : Matrix (Coord d) (Coord d) F, X.map (algebraMap F F) = X := by
    intro X
    ext i j
    rfl
  rw [matrixGroup, HermitianIsometry.mem_subgroup_iff]
  simp only [h]

theorem realizeGL_injective : Function.Injective (realizeGL β d) := by
  intro x y h
  exact Units.ext (realize_injective (β := β) (d := d) (congrArg Units.val h))

/-- For a unit in the commutant, apply the matrix image criterion also
to its inverse. This recovers an invertible matrix over the extension. -/
theorem exists_realizeGL_eq (g : GL (Coord d) F) (hg : g ∈ matrixGroup β σ d) :
    ∃ x, realizeGL β d x = g := by
  obtain ⟨X, hX⟩ := (exists_realize_eq_iff (β := β) (d := d) g.val).2
    ((mem_matrixGroup_iff β σ d g).1 hg).2
  obtain ⟨Y, hY⟩ := (exists_realize_eq_iff (β := β) (d := d) (g⁻¹).val).2
    ((mem_matrixGroup_iff β σ d g⁻¹).1 ((matrixGroup β σ d).inv_mem hg)).2
  have hXY : X * Y = 1 := by
    apply realize_injective (β := β) (d := d)
    rw [map_mul, hX, hY, map_one]
    exact g.val_inv
  have hYX : Y * X = 1 := by
    apply realize_injective (β := β) (d := d)
    rw [map_mul, hY, hX, map_one]
    exact g.inv_val
  exact ⟨⟨X, Y, hXY, hYX⟩, Units.ext hX⟩

section Separable

variable [Algebra.IsSeparable F L]

theorem realizeGL_mem_iff (g : GL (Fin d) L) :
    realizeGL β d g ∈ matrixGroup β σ d ↔ g ∈ QuasiSplitUnitary.groupOf σ d := by
  have hJ : (signedAntidiagonal d F).map (algebraMap F L) = signedAntidiagonal d L := by
    ext i j
    simp [signedAntidiagonal, apply_ite (algebraMap F L)]
  have hc : ∀ k, (realizeGL β d g).val * basisScalars β d k =
      basisScalars β d k * (realizeGL β d g).val :=
    (exists_realize_eq_iff (β := β) (d := d) (realize β d g.val)).1 ⟨_, rfl⟩
  rw [mem_matrixGroup_iff, and_iff_left hc, realizeGL_val, gram, realize_isometry_iff,
    hJ, QuasiSplitUnitary.mem_groupOf]
  rfl

/-- Realization restricted to the signed unitary group. -/
def matrixHom : QuasiSplitUnitary.groupOf σ d →* matrixGroup β σ d where
  toFun x := ⟨realizeGL β d x.val, (realizeGL_mem_iff β σ d x.val).2 x.property⟩
  map_one' := Subtype.ext (map_one (realizeGL β d))
  map_mul' x y := Subtype.ext (map_mul (realizeGL β d) x.val y.val)

theorem matrixHom_bijective : Function.Bijective (matrixHom β σ d) := by
  constructor
  · intro x y h
    exact Subtype.ext (realizeGL_injective β d (congrArg Subtype.val h))
  · intro g
    obtain ⟨x, hx⟩ := exists_realizeGL_eq β σ d g.val g.property
    have h : x ∈ QuasiSplitUnitary.groupOf σ d :=
      (realizeGL_mem_iff β σ d x).1 (hx.symm ▸ g.property)
    exact ⟨⟨x, h⟩, Subtype.ext hx⟩

/-- Algebraic comparison with the matrix subgroup over the ground field. -/
def matrixEquiv : QuasiSplitUnitary.groupOf σ d ≃* matrixGroup β σ d :=
  MulEquiv.ofBijective (matrixHom β σ d) (matrixHom_bijective β σ d)

/-- The signed unitary matrices are the base-field points of the scheme. -/
def pointsEquiv : QuasiSplitUnitary.groupOf σ d ≃*
    (groupScheme β σ d).affinePoints (CommAlgCat.of F F) :=
  (matrixEquiv β σ d).trans
    (HermitianIsometry.affinePointsEquiv (R := CommRingCat.of F)
      (gram β σ d) (basisScalars β d) (CommAlgCat.of F F)).symm

theorem affinePointsEquiv_pointsEquiv (g : QuasiSplitUnitary.groupOf σ d) :
    (HermitianIsometry.affinePointsEquiv (R := CommRingCat.of F)
      (gram β σ d) (basisScalars β d) (CommAlgCat.of F F)
      (pointsEquiv β σ d g)).val = realizeGL β d g.val := by
  rw [pointsEquiv, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  rfl

end Separable

/-- An entry condition on the original matrix is equivalent to the
corresponding condition on every entry of the two by two block. -/
theorem realizeGL_entries_iff (R : Fin d → Fin d → Prop) (g : GL (Fin d) L)
    (Y : Matrix (Fin d) (Fin d) L) :
    (∀ i j : Coord d, R i.1 j.1 →
      (realizeGL β d g).val i j = realize β d Y i j) ↔
    (∀ i j, R i j → g.val i j = Y i j) := by
  constructor
  · intro h i j hij
    exact (realize_block_eq_iff (β := β) g.val Y i j).1 fun k l => h (i, k) (j, l) hij
  · intro h i j hij
    exact (realize_block_eq_iff (β := β) g.val Y i.1 j.1).2 (h i.1 j.1 hij) i.2 j.2

section Flags

variable (b : SplitBC.Family) (n : ℕ) (c : EvenOrthogonal.Cuts n)

/-- The weight of an extension-field coordinate is repeated on both
coordinates in the chosen basis. -/
def cutWeight (i : Coord (SplitBC.size b n)) : ℤ := -SplitBC.cutLabel b c i.1

/-- The block subgroup for the standard isotropic flag of cuts `c`. -/
abbrev standardParabolic : GroupScheme (Spec (CommRingCat.of F)) :=
  HermitianIsometry.parabolic (R := CommRingCat.of F)
    (gram β σ (SplitBC.size b n)) (basisScalars β (SplitBC.size b n)) (cutWeight b n c)

/-- The subgroup preserving the associated block decomposition. -/
abbrev standardLevi : GroupScheme (Spec (CommRingCat.of F)) :=
  HermitianIsometry.levi (R := CommRingCat.of F)
    (gram β σ (SplitBC.size b n)) (basisScalars β (SplitBC.size b n)) (cutWeight b n c)

/-- The intersection with the general linear block unipotent group. -/
abbrev standardUnipotent : GroupScheme (Spec (CommRingCat.of F)) :=
  HermitianIsometry.unipotent (R := CommRingCat.of F)
    (gram β σ (SplitBC.size b n)) (basisScalars β (SplitBC.size b n)) (cutWeight b n c)

abbrev standardParabolicHom :
    standardParabolic β σ b n c ⟶ groupScheme β σ (SplitBC.size b n) :=
  HermitianIsometry.parabolicHom _ _ _

abbrev standardLeviHom : standardLevi β σ b n c ⟶ standardParabolic β σ b n c :=
  HermitianIsometry.leviHom _ _ _

abbrev standardUnipotentHom : standardUnipotent β σ b n c ⟶ standardParabolic β σ b n c :=
  HermitianIsometry.unipotentHom _ _ _

theorem realizeGL_mem_parabolic_iff (g : GL (SplitBC.Index b n) L) :
    realizeGL β (SplitBC.size b n) g ∈ blockParabolicSubgroup F (cutWeight b n c) ↔
      g ∈ (shape (SplitBC.cutLabel b c)).parabolic L := by
  rw [mem_blockParabolicSubgroup, mem_parabolic_iff L (SplitBC.cutLabel_monotone c)]
  simpa only [map_zero, Matrix.zero_apply, cutWeight, neg_lt_neg_iff, SelfDualBlocks.IsUpper]
    using realizeGL_entries_iff β (SplitBC.size b n)
      (fun i j => SplitBC.cutLabel b c j < SplitBC.cutLabel b c i) g 0

theorem realizeGL_mem_levi_iff (g : GL (SplitBC.Index b n) L) :
    realizeGL β (SplitBC.size b n) g ∈ blockLeviSubgroup F (cutWeight b n c) ↔
      g ∈ (shape (SplitBC.cutLabel b c)).leviSubgroup L := by
  rw [mem_blockLeviSubgroup, mem_leviSubgroup_iff L (SplitBC.cutLabel_monotone c)]
  simpa only [map_zero, Matrix.zero_apply, cutWeight, ne_eq, neg_inj,
    SelfDualBlocks.IsBlockDiagonal] using realizeGL_entries_iff β (SplitBC.size b n)
      (fun i j => SplitBC.cutLabel b c i ≠ SplitBC.cutLabel b c j) g 0

theorem realizeGL_mem_unipotent_iff (g : GL (SplitBC.Index b n) L) :
    realizeGL β (SplitBC.size b n) g ∈ blockUnipotentSubgroup F (cutWeight b n c) ↔
      g ∈ (shape (SplitBC.cutLabel b c)).unipotentSubgroup L := by
  rw [mem_blockUnipotentSubgroup, mem_unipotentSubgroup_iff L (SplitBC.cutLabel_monotone c)]
  have h := realizeGL_entries_iff β (SplitBC.size b n)
    (fun i j => SplitBC.cutLabel b c j ≤ SplitBC.cutLabel b c i) g 1
  rw [map_one] at h
  simp only [cutWeight, neg_le_neg_iff]
  refine h.trans ?_
  constructor
  · intro hg
    refine ⟨fun x y hxy => ?_, fun x y hxy => hg x y hxy.ge⟩
    rw [hg x y hxy.le, Matrix.one_apply_ne
      (fun he => hxy.ne (congrArg (SplitBC.cutLabel b c) he.symm))]
  · rintro ⟨hu, hd⟩ x y hyx
    rcases hyx.eq_or_lt with e | l
    · exact hd x y e.symm
    · rw [hu x y l, Matrix.one_apply_ne (fun he => l.ne (congrArg (SplitBC.cutLabel b c) he.symm))]

end Flags

section Padic

open scoped Langlands.PadicField.CanonicalLocalField

attribute [local instance] SplitBC.padic_charZero

variable {p : ℕ} [Fact p.Prime] (K E : PadicField.{u} p)
  [Algebra K.Carrier E.Carrier] [Algebra.IsQuadraticExtension K.Carrier E.Carrier]
  (B : Module.Basis (Fin 2) K.Carrier E.Carrier)
  (b : SplitBC.Family) (n : ℕ) (c : EvenOrthogonal.Cuts n)

local notation "δ" => QuasiSplitUnitary.conjugation K E
local notation "A₀" => CommAlgCat.of K.Carrier K.Carrier

/-- The Library's p-adic signed matrix model as points of the scheme
defined over that p-adic field. -/
def padicPointsEquiv : QuasiSplitUnitary.points K E b n ≃*
    (groupScheme B δ (SplitBC.size b n)).affinePoints A₀ :=
  pointsEquiv B δ (SplitBC.size b n)

theorem affinePointsEquiv_padicPointsEquiv (g : QuasiSplitUnitary.points K E b n) :
    (HermitianIsometry.affinePointsEquiv (R := CommRingCat.of K.Carrier)
      (gram B δ (SplitBC.size b n)) (basisScalars B (SplitBC.size b n)) A₀
      (padicPointsEquiv K E B b n g)).val = realizeGL B (SplitBC.size b n) g.val :=
  affinePointsEquiv_pointsEquiv B δ (SplitBC.size b n) g

theorem padicPointsEquiv_mem_parabolic_iff (g : QuasiSplitUnitary.points K E b n) :
    padicPointsEquiv K E B b n g ∈
      ((standardParabolic B δ b n c).affinePointsTarget
        (standardParabolicHom B δ b n c) A₀).range ↔
      g ∈ (QuasiSplitUnitary.standardParabolic K E b c).P := by
  rw [HermitianIsometry.mem_range_parabolicHom_iff, affinePointsEquiv_padicPointsEquiv]
  exact realizeGL_mem_parabolic_iff B b n c g.val

theorem padicPointsEquiv_mem_levi_iff (g : QuasiSplitUnitary.points K E b n) :
    padicPointsEquiv K E B b n g ∈
      ((standardLevi B δ b n c).affinePointsTarget
        (standardLeviHom B δ b n c ≫ standardParabolicHom B δ b n c) A₀).range ↔
      g ∈ (QuasiSplitUnitary.standardParabolic K E b c).M := by
  rw [HermitianIsometry.mem_range_levi_iff, affinePointsEquiv_padicPointsEquiv]
  exact realizeGL_mem_levi_iff B b n c g.val

theorem padicPointsEquiv_mem_unipotent_iff (g : QuasiSplitUnitary.points K E b n) :
    padicPointsEquiv K E B b n g ∈
      ((standardUnipotent B δ b n c).affinePointsTarget
        (standardUnipotentHom B δ b n c ≫ standardParabolicHom B δ b n c) A₀).range ↔
      g ∈ (QuasiSplitUnitary.standardParabolic K E b c).N := by
  rw [HermitianIsometry.mem_range_unipotent_iff, affinePointsEquiv_padicPointsEquiv]
  exact realizeGL_mem_unipotent_iff B b n c g.val

end Padic

end Langlands.Global.UnitaryMatrixModel
