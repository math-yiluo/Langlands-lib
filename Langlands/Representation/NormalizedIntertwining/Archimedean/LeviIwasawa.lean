import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviTensor
import Langlands.Representation.Archimedean.PrincipalSeriesExtension
import Langlands.Representation.Archimedean.ComplexPrincipalSeriesExtension
import Langlands.Representation.Archimedean.PrincipalSeriesAdmissible
import Langlands.Global.ArchimedeanBlockCompactLevi
import Langlands.Group.GL.TriangularParabolic

/-!
# Smooth compact Iwasawa factors and the block decomposition `G = P K`

For `F = ℝ` or `ℂ` this file packages a smooth choice `x ↦ κ(x)` of an element of the maximal
compact subgroup `K` of `GL_n(F)` with `x κ(x)⁻¹` upper triangular (a `CompactFactor`), and
constructs one for `ℝ` (the Library's signed orthogonal part) and one for `ℂ` (the Library's
unitary Iwasawa factor). For a block shape it gives the decomposition `x = p(x) κ(x)` with
`p(x)` in the standard parabolic, the Levi part `m(x)` of `p(x)`, the comparison with any other
decomposition `x = p k` (the two differ by an element of `K_M = P ∩ K`), and the smoothness of
`x ↦ h(y κ(x))` and of `x ↦ φ(m(x))` for smooth `h` and for sums of products `φ` of smooth
functions on the blocks. See the paired Markdown.
-/

noncomputable section

open Matrix
open scoped Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

set_option backward.isDefEq.respectTransparency false

namespace LeviTensor

/-! ### Smoothness on matrices -/

section MatrixSmooth

variable {F : Type} [RCLike F]

/-- A matrix-valued function is smooth on a set when its entries are. -/
theorem contDiffOn_matrix_of_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} {M : E → Matrix (Fin m) (Fin n) F} {s : Set E}
    (h : ∀ i j, ContDiffOn ℝ ∞ (fun x => M x i j) s) : ContDiffOn ℝ ∞ M s := by
  let e : Matrix (Fin m) (Fin n) F ≃L[ℝ] (Fin m → Fin n → F) :=
    (Matrix.ofLinearEquiv ℝ).symm.toContinuousLinearEquiv
  rw [← e.comp_contDiffOn_iff]
  exact contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => h i j

theorem contDiff_matrixEntry {m n : ℕ} (i : Fin m) (j : Fin n) :
    ContDiff ℝ ∞ (fun y : Matrix (Fin m) (Fin n) F => y i j) :=
  (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ F i j)).contDiff

theorem contDiff_star_field : ContDiff ℝ ∞ (fun z : F => star z) := by
  have h : (fun z : F => star z) = (RCLike.conjCLE (K := F) : F → F) := by
    rw [RCLike.conjCLE_apply]
    rfl
  rw [h]
  exact (RCLike.conjCLE (K := F)).contDiff

/-- The product of two smooth complex functions on `GL_n(F)` is smooth. -/
theorem contMDiff_mul_fun {n : ℕ} {f g : Langlands.GeneralLinear n F → ℂ}
    (hf : ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ f)
    (hg : ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ g) :
    ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ (fun x => f x * g x) :=
  (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp (hf.prodMk_space hg)

/-- A constant multiple of a smooth complex function on `GL_n(F)` is smooth. -/
theorem contMDiff_const_mul_fun {n : ℕ} {f : Langlands.GeneralLinear n F → ℂ}
    (hf : ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ f) (c : ℂ) :
    ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ (fun x => c * f x) :=
  ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).contDiff.contMDiff.comp hf

theorem isUpperTriangular_mul_star_diagonal_mul {n : ℕ} {x b κ : Matrix (Fin n) (Fin n) F}
    (d : Fin n → F) (hx : x = b * κ) (hb : b.IsUpperTriangular) (hκ : κ * star κ = 1) :
    (x * star (Matrix.diagonal d * κ)).IsUpperTriangular := by
  have h : x * star (Matrix.diagonal d * κ) = b * Matrix.diagonal (star d) := by
    rw [hx, star_mul, Matrix.mul_assoc, ← Matrix.mul_assoc κ, hκ, Matrix.one_mul,
      Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  rw [h]
  exact hb.mul (Matrix.blockTriangular_diagonal _)

theorem inv_val_eq_star {n : ℕ} {a : Langlands.GeneralLinear n F} (ha : a ∈ unitaryCompact F n) :
    ((a⁻¹ : Langlands.GeneralLinear n F) : Matrix (Fin n) (Fin n) F) = star (a : Matrix _ _ F) :=
  Units.inv_eq_of_mul_eq_one_right (Matrix.mem_unitaryGroup_iff.mp ha)

end MatrixSmooth

/-! ### Smooth compact factors -/

variable (F : Type) [RCLike F] in
/-- A smooth compact Iwasawa factor of `GL_n(F)`: a map `κ` on matrices, smooth on the
invertible matrices, with `κ(x)` in the unitary group and `x κ(x)^*` upper triangular for every
`x ∈ GL_n(F)`. -/
structure CompactFactor (n : ℕ) where
  /-- The factor, on all matrices. -/
  toFun : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F
  contDiffOn : ∀ i j, ContDiffOn ℝ ∞ (fun y => toFun y i j) {y | IsUnit y}
  mem : ∀ x : Langlands.GeneralLinear n F, toFun x ∈ Matrix.unitaryGroup (Fin n) F
  upper : ∀ x : Langlands.GeneralLinear n F,
    ((x : Matrix (Fin n) (Fin n) F) * star (toFun x)).IsUpperTriangular

/-- The real compact factor: the signed orthogonal part. -/
def realCompactFactor (n : ℕ) : CompactFactor ℝ n where
  toFun := PrincipalSeriesExtension.signedOrthogonal
  contDiffOn i j := by
    intro y hy
    refine ContDiffAt.contDiffWithinAt ?_
    have hpos : ∀ l : ℕ, 0 < GramFormula.gram l y := fun l => by
      have h := GramFormula.gram_pos hy.unit l
      rwa [IsUnit.unit_spec] at h
    have hG : ∀ l : ℕ, ContDiffAt ℝ ∞
        (fun z : Matrix (Fin n) (Fin n) ℝ => (Real.sqrt (GramFormula.gram l z))⁻¹) y := fun l =>
      ((PrincipalSeriesExtension.contDiff_gram l).contDiffAt.sqrt (hpos l).ne').inv
        (Real.sqrt_pos.mpr (hpos l)).ne'
    simp only [PrincipalSeriesExtension.signedOrthogonal, Matrix.of_apply]
    exact ((PrincipalSeriesExtension.contDiff_gramColumn i j).contDiffAt.mul (hG _)).mul (hG _)
  mem x := PrincipalSeriesExtension.signedOrthogonal_mem x
  upper x := by
    obtain ⟨a, u, k, hk, rfl⟩ :=
      PrincipalSeries.exists_diagonalUnits_mul_upperUnipotent_mul_unitaryCompact x
    have hb := GramFormula.isUpperTriangular_diagonal_mul a u
    have hd : ∀ l, (Matrix.diagonal (fun l => (a l : ℝ)) *
        ((u : Langlands.GeneralLinear n ℝ) : Matrix (Fin n) (Fin n) ℝ)) l l ≠ 0 := fun l => by
      rw [GramFormula.diagonal_mul_apply_self]
      exact (a l).ne_zero
    change ((Matrix.diagonal (fun l => (a l : ℝ)) *
        ((u : Langlands.GeneralLinear n ℝ) : Matrix (Fin n) (Fin n) ℝ)) *
          (k : Matrix (Fin n) (Fin n) ℝ)) * star (PrincipalSeriesExtension.signedOrthogonal
        ((Matrix.diagonal (fun l => (a l : ℝ)) *
          ((u : Langlands.GeneralLinear n ℝ) : Matrix (Fin n) (Fin n) ℝ)) *
            (k : Matrix (Fin n) (Fin n) ℝ))) |>.IsUpperTriangular
    rw [PrincipalSeriesExtension.signedOrthogonal_mul hb hd
      (GramFormula.mul_transpose_eq_one_of_mem hk)]
    exact isUpperTriangular_mul_star_diagonal_mul _ rfl hb (Matrix.mem_unitaryGroup_iff.mp hk)

/-- The complex compact factor: the unitary Iwasawa factor. -/
def complexCompactFactor (n : ℕ) : CompactFactor ℂ n where
  toFun := ComplexPrincipalSeriesExtension.phaseOrth
  contDiffOn i j := by
    refine (ComplexPrincipalSeriesExtension.contDiffOn_gramExpression 0
      (MvPolynomial.X (Sum.inl (i, j)))).congr fun y _ => ?_
    simp [ComplexGramFormula.gramExpression, ComplexPrincipalSeriesExtension.phaseOrth]
  mem x := ComplexPrincipalSeriesExtension.phaseOrth_mem x
  upper x := by
    obtain ⟨a, u, k, hk, rfl⟩ :=
      PrincipalSeries.exists_diagonalUnits_mul_upperUnipotent_mul_unitaryCompact x
    have hb := ComplexGramFormula.isUpperTriangular_diagonal_mul a u
    have hd : ∀ l, (Matrix.diagonal (fun l => (a l : ℂ)) *
        ((u : Langlands.GeneralLinear n ℂ) : Matrix (Fin n) (Fin n) ℂ)) l l ≠ 0 := fun l => by
      rw [ComplexGramFormula.diagonal_mul_apply_self]
      exact (a l).ne_zero
    change ((Matrix.diagonal (fun l => (a l : ℂ)) *
        ((u : Langlands.GeneralLinear n ℂ) : Matrix (Fin n) (Fin n) ℂ)) *
          (k : Matrix (Fin n) (Fin n) ℂ)) * star (ComplexPrincipalSeriesExtension.phaseOrth
        ((Matrix.diagonal (fun l => (a l : ℂ)) *
          ((u : Langlands.GeneralLinear n ℂ) : Matrix (Fin n) (Fin n) ℂ)) *
            (k : Matrix (Fin n) (Fin n) ℂ))) |>.IsUpperTriangular
    rw [ComplexPrincipalSeriesExtension.phaseOrth_mul hb hd
      (ComplexGramFormula.mul_conj_transpose_eq_one_of_mem hk)]
    exact isUpperTriangular_mul_star_diagonal_mul _ rfl hb (Matrix.mem_unitaryGroup_iff.mp hk)

namespace CompactFactor

variable {F : Type} [RCLike F] {n : ℕ} (κ : CompactFactor F n)

/-- `κ(x)` as an element of `K`. -/
def part (x : Langlands.GeneralLinear n F) : Langlands.GeneralLinear n F :=
  Unitary.toUnits ⟨κ.toFun x, κ.mem x⟩

theorem part_val (x : Langlands.GeneralLinear n F) :
    (κ.part x : Matrix (Fin n) (Fin n) F) = κ.toFun x :=
  rfl

theorem part_mem (x : Langlands.GeneralLinear n F) : κ.part x ∈ unitaryCompact F n :=
  κ.mem x

theorem upper_part (x : Langlands.GeneralLinear n F) :
    ((x * (κ.part x)⁻¹ : Langlands.GeneralLinear n F) :
      Matrix (Fin n) (Fin n) F).IsUpperTriangular := by
  rw [Units.val_mul, inv_val_eq_star (κ.part_mem x), part_val]
  exact κ.upper x

variable (B : BlockShape n)

/-- The parabolic part `p(x) = x κ(x)⁻¹`. -/
def parabolicPart (x : Langlands.GeneralLinear n F) : B.parabolic F :=
  ⟨x * (κ.part x)⁻¹, B.mem_parabolic_of_isUpperTriangular _ (κ.upper_part x)⟩

/-- The Levi part `m(x)` of `p(x)`. -/
def leviPart (x : Langlands.GeneralLinear n F) : B.Levi F :=
  B.leviProjection F (κ.parabolicPart B x)

theorem parabolicPart_mul_part (x : Langlands.GeneralLinear n F) :
    (κ.parabolicPart B x : Langlands.GeneralLinear n F) * κ.part x = x := by
  simp [parabolicPart]

/-- **Comparison of decompositions.** If `x = p k` with `p ∈ P` and `k ∈ K`, then
`κ(x) = q k` and `m(x) = m_p q⁻¹` for some `q ∈ K_M`. -/
theorem exists_leviCompact_of_eq_mul {x : Langlands.GeneralLinear n F} (p : B.parabolic F)
    {k : Langlands.GeneralLinear n F} (hk : k ∈ unitaryCompact F n)
    (hx : x = (p : Langlands.GeneralLinear n F) * k) :
    ∃ q : B.Levi F, q ∈ leviCompact F B ∧ κ.part x = B.leviEmbedding F q * k ∧
      κ.leviPart B x = B.leviProjection F p * q⁻¹ := by
  have h1 := κ.parabolicPart_mul_part B x
  have hc : κ.part x * k⁻¹ = (κ.parabolicPart B x : Langlands.GeneralLinear n F)⁻¹ * p := by
    calc κ.part x * k⁻¹ = (κ.parabolicPart B x : Langlands.GeneralLinear n F)⁻¹ *
          ((κ.parabolicPart B x : Langlands.GeneralLinear n F) * κ.part x) * k⁻¹ := by group
      _ = _ := by rw [h1, hx]; group
  have hcK : κ.part x * k⁻¹ ∈ unitaryCompact F n := mul_mem (κ.part_mem x) (inv_mem hk)
  have hcP : κ.part x * k⁻¹ ∈ B.parabolic F := by
    rw [hc]
    exact mul_mem (inv_mem (κ.parabolicPart B x).2) p.2
  let c : B.parabolic F := ⟨_, hcP⟩
  have hq := congrArg Subtype.val
    (Langlands.Global.ArchimedeanCompactBlocks.compactLeviEmbedding_projection F B c hcK)
  rw [Langlands.Global.ArchimedeanCompactBlocks.compactLeviEmbedding_val] at hq
  have hemb : B.leviEmbedding F (B.leviProjection F c) = κ.part x * k⁻¹ := hq
  have hpc : κ.parabolicPart B x = p * c⁻¹ := by
    apply Subtype.ext
    change (κ.parabolicPart B x : Langlands.GeneralLinear n F) = p * (κ.part x * k⁻¹)⁻¹
    rw [hc]
    group
  refine ⟨B.leviProjection F c, ?_, ?_, ?_⟩
  · rw [leviCompact, Subgroup.mem_pi]
    intro i _
    exact (Langlands.Global.ArchimedeanCompactBlocks.compactLeviProjection F B c hcK i).2
  · rw [hemb]
    group
  · rw [leviPart, hpc, map_mul, map_inv]

/-! ### Smoothness of the factors -/

/-- The diagonal block `i` of `X κ(X)^*`. -/
def leviMatrix (X : Matrix (Fin n) (Fin n) F) (i : Fin B.length) :
    Matrix (Fin (B.size i)) (Fin (B.size i)) F :=
  (X * star (κ.toFun X)).submatrix (B.index i) (B.index i)

theorem leviMatrix_val (x : Langlands.GeneralLinear n F) (i : Fin B.length) :
    κ.leviMatrix B x i = ((κ.leviPart B x i : Langlands.GeneralLinear (B.size i) F) :
      Matrix (Fin (B.size i)) (Fin (B.size i)) F) := by
  ext a b
  rw [leviPart, BlockShape.leviProjection_apply]
  change (x * star (κ.toFun x)) (B.index i a) (B.index i b) =
    ((x * (κ.part x)⁻¹ : Langlands.GeneralLinear n F) : Matrix (Fin n) (Fin n) F)
      (B.index i a) (B.index i b)
  rw [Units.val_mul, inv_val_eq_star (κ.part_mem x), part_val]

theorem contDiffOn_leviMatrix (i : Fin B.length) :
    ContDiffOn ℝ ∞ (fun X => κ.leviMatrix B X i) {X | IsUnit X} := by
  refine contDiffOn_matrix_of_entries fun a b => ?_
  simp only [leviMatrix, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.star_apply]
  exact ContDiffOn.sum fun l _ => (contDiff_matrixEntry _ _).contDiffOn.mul
    (contDiff_star_field.comp_contDiffOn (κ.contDiffOn _ _))

theorem contDiffOn_unitsExtension_leviMatrix (i : Fin B.length)
    {w : Langlands.GeneralLinear (B.size i) F → ℂ}
    (hw : ContMDiff (matrixModel F (B.size i)) 𝓘(ℝ, ℂ) ∞ w) :
    ContDiffOn ℝ ∞ (fun X => unitsExtension w (κ.leviMatrix B X i)) {X | IsUnit X} := by
  refine (contDiffOn_unitsExtension hw).comp (κ.contDiffOn_leviMatrix B i) ?_
  intro X hX
  obtain ⟨u, rfl⟩ := hX
  change IsUnit (κ.leviMatrix B u i)
  rw [leviMatrix_val]
  exact Units.isUnit _

/-- `x ↦ h(y κ(x))` is smooth for smooth `h`. -/
theorem contMDiff_comp_mul_part {h : Langlands.GeneralLinear n F → ℂ}
    (hh : ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ h) (y : Langlands.GeneralLinear n F) :
    ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ (fun x => h (y * κ.part x)) := by
  refine contMDiff_of_contDiffOn
    (ψ := fun X => unitsExtension h ((y : Matrix (Fin n) (Fin n) F) * κ.toFun X)) ?_ fun x => ?_
  · refine (contDiffOn_unitsExtension hh).comp
      (contDiffOn_const.mul (contDiffOn_matrix_of_entries κ.contDiffOn)) ?_
    intro X hX
    obtain ⟨u, rfl⟩ := hX
    change IsUnit ((y : Matrix (Fin n) (Fin n) F) * κ.toFun u)
    rw [← κ.part_val]
    exact y.isUnit.mul (κ.part u).isUnit
  · rw [← κ.part_val, ← Units.val_mul, unitsExtension_val]

/-- `x ↦ w(m(x)_i)` is smooth for smooth `w`. -/
theorem contMDiff_comp_leviPart (i : Fin B.length) {w : Langlands.GeneralLinear (B.size i) F → ℂ}
    (hw : ContMDiff (matrixModel F (B.size i)) 𝓘(ℝ, ℂ) ∞ w) :
    ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ (fun x => w (κ.leviPart B x i)) :=
  contMDiff_of_contDiffOn (κ.contDiffOn_unitsExtension_leviMatrix B i hw) fun x => by
    rw [leviMatrix_val, unitsExtension_val]

/-- `x ↦ φ(m(x))` is smooth for `φ` a sum of products of smooth functions on the blocks. -/
theorem contMDiff_comp_leviPart_of_mem
    {U : ∀ i : Fin B.length, Submodule ℂ (Langlands.GeneralLinear (B.size i) F → ℂ)}
    (hU : ∀ i, ∀ v ∈ U i, ContMDiff (matrixModel F (B.size i)) 𝓘(ℝ, ℂ) ∞ v)
    {φ : B.Levi F → ℂ} (hφ : φ ∈ leviSpan U) :
    ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ (fun x => φ (κ.leviPart B x)) := by
  refine leviSpan_induction
    (p := fun φ => ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ (fun x => φ (κ.leviPart B x)))
    (fun w hw => ?_) contMDiff_const (fun φ ψ hφ hψ => hφ.add hψ)
    (fun c φ hφ => contMDiff_const_mul_fun hφ c) hφ
  refine contMDiff_of_contDiffOn
    (ψ := fun X => ∏ i, unitsExtension (w i) (κ.leviMatrix B X i))
    (contDiffOn_prod fun i _ => κ.contDiffOn_unitsExtension_leviMatrix B i (hU i _ (hw i)))
    fun x => ?_
  change ∏ i, w i (κ.leviPart B x i) = ∏ i, unitsExtension (w i) (κ.leviMatrix B x i)
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [leviMatrix_val, unitsExtension_val]

end CompactFactor

end LeviTensor

end Langlands.NormalizedIntertwining.Archimedean
