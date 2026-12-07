import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviProductFormula
import Langlands.Representation.NormalizedIntertwining.Archimedean.GridInterpolation
import Langlands.Representation.Jacquet.CoprimeBlockConjugation
import Langlands.Representation.Geometric.WeylMinimalRepresentativeProof

/-!
# Block restrictions of inductions of characters are principal series

Let `f` be a `K`-finite function of the induction from the Borel subgroup of the characters
`g ↦ χ_{i,a}(det g)` of the coordinates `(i, a)` of the blocks of a shape `B`. Its slice at
`κ ∈ K` for the shape `B`, restricted to one block `i` of the Levi, is a `K_i`-finite function of
the principal series of `GL_{N_i}(F)` of the characters `χ_{i,0}, …, χ_{i,N_i-1}`. See the paired
Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator NNReal
open MeasureTheory

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis BlockShape
  FlatSection

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

/-! ### The slice through a flat weight -/

variable (B) in
/-- The exponent `t_i = -(s_i + ρ_i)` for which the flat weight cancels the inducing character
of the slice. -/
def sliceExponent (s : Fin B.length → ℂ) : Fin B.length → ℂ :=
  fun i => -(s i + (blockHalfExponent B.size i : ℂ))

theorem leviPower_sliceExponent (s : Fin B.length → ℂ) (m : B.Levi F) :
    leviPower B (sliceExponent B s) m = (inducingCharacter B s m)⁻¹ := by
  have h1 : inducingCharacter B (s + sliceExponent B s) m = 1 := by
    unfold inducingCharacter
    refine Finset.prod_eq_one fun i _ => ?_
    have : (s + sliceExponent B s) i + (blockHalfExponent B.size i : ℂ) = 0 := by
      simp only [Pi.add_apply, sliceExponent]
      ring
    rw [this, Complex.cpow_zero]
  rw [inducingCharacter_add] at h1
  exact eq_inv_of_mul_eq_one_left h1

/-- The slice at `κ ∈ K` is the restriction to the Levi of the flat section
`h_t f` (`t = sliceExponent B s`), translated by `κ`. -/
theorem slice_eq_flat (s : Fin B.length → ℂ) (f : Langlands.GeneralLinear N F → ℂ)
    {κ : Langlands.GeneralLinear N F} (hκ : κ ∈ unitaryCompact F N) (m : B.Levi F) :
    slice B s f κ m =
      (blockFlatWeight F B).flat (sliceExponent B s) f (B.leviEmbedding F m * κ) := by
  simp only [slice, FlatWeight.flat]
  rw [FlatWeight.apply_mul_left_levi, FlatWeight.apply_compact _ _ hκ, mul_one,
    leviPower_sliceExponent]

/-! ### Smoothness of block restrictions -/

/-- The block embedding of a single block as an `ℝ`-linear map. -/
def blockLieEmbeddingLinear (B : BlockShape N) (l : Fin B.length) :
    Matrix (Fin (B.size l)) (Fin (B.size l)) F →ₗ[ℝ] Matrix (Fin N) (Fin N) F where
  toFun := blockLieEmbedding B l
  map_add' Y Z := by
    simp only [blockLieEmbedding_eq_blockLieMatrix, blockLieMatrix, Pi.single_add,
      Matrix.blockDiagonal'_add, Matrix.reindex_apply, Matrix.submatrix_add]
    rfl
  map_smul' c Y := by
    simp only [blockLieEmbedding_eq_blockLieMatrix, blockLieMatrix, Pi.single_smul,
      Matrix.blockDiagonal'_smul, Matrix.reindex_apply, Matrix.submatrix_smul, RingHom.id_apply]
    rfl

theorem leviEmbedding_mulSingle_val (l : Fin B.length) (x : Langlands.GeneralLinear (B.size l) F) :
    ((B.leviEmbedding F (Pi.mulSingle l x) : Langlands.GeneralLinear N F) :
        Matrix (Fin N) (Fin N) F) =
      blockLieMatrix B 1 + blockLieEmbedding B l ((x : Matrix _ _ F) - 1) := by
  rw [leviEmbedding_val, blockLieEmbedding_eq_blockLieMatrix]
  have h : (fun i => ((Pi.mulSingle (M := fun i => Langlands.GeneralLinear (B.size i) F) l x i :
      Langlands.GeneralLinear (B.size i) F) : Matrix (Fin (B.size i)) (Fin (B.size i)) F)) =
      1 + Pi.single (M := fun i => Matrix (Fin (B.size i)) (Fin (B.size i)) F) l
        ((x : Matrix _ _ F) - 1) := by
    funext i
    by_cases hi : i = l
    · subst hi
      simp
    · simp [Pi.mulSingle_eq_of_ne hi, Pi.single_eq_of_ne hi]
  rw [h]
  simp only [blockLieMatrix, Matrix.blockDiagonal'_add, Matrix.reindex_apply,
    Matrix.submatrix_add]
  rfl

/-- The map `x ↦ ι(x at l) κ` from `GL_{N_l}(F)` to `GL_N(F)` is smooth. -/
theorem contMDiff_leviEmbedding_mulSingle_mul (l : Fin B.length) (κ : Langlands.GeneralLinear N F) :
    ContMDiff (matrixModel F (B.size l)) (matrixModel F N) ∞
      (fun x : Langlands.GeneralLinear (B.size l) F => B.leviEmbedding F (Pi.mulSingle l x) * κ) := by
  apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
  have hL : ContDiff ℝ ∞ (fun y : Matrix (Fin (B.size l)) (Fin (B.size l)) F =>
      (blockLieMatrix B 1 + blockLieEmbedding B l (y - 1)) * (κ : Matrix (Fin N) (Fin N) F)) := by
    have hlin := (LinearMap.toContinuousLinearMap (blockLieEmbeddingLinear (F := F) B l)).contDiff
      (n := ∞)
    have h1 : ContDiff ℝ ∞ (fun y : Matrix (Fin (B.size l)) (Fin (B.size l)) F =>
        blockLieEmbedding B l (y - 1)) :=
      hlin.comp (contDiff_id.sub contDiff_const)
    exact (contDiff_const.add h1).mul contDiff_const
  have hcomp := hL.contMDiff.comp (Units.contMDiff_val (𝕜 := ℝ) (n := ∞)
    (R := Matrix (Fin (B.size l)) (Fin (B.size l)) F))
  refine hcomp.congr fun x => ?_
  simp only [Function.comp_apply, Units.val_mul, leviEmbedding_mulSingle_val]

/-- The restriction of the slice at `κ ∈ K` of a smooth function to the block `l` is smooth. -/
theorem contMDiff_slice_mulSingle (s : Fin B.length → ℂ) {f : Langlands.GeneralLinear N F → ℂ}
    (hf : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f) {κ : Langlands.GeneralLinear N F}
    (hκ : κ ∈ unitaryCompact F N) (l : Fin B.length) :
    ContMDiff (matrixModel F (B.size l)) 𝓘(ℝ, ℂ) ∞
      (fun x : Langlands.GeneralLinear (B.size l) F => slice B s f κ (Pi.mulSingle l x)) := by
  have h := ((blockFlatWeight F B).smooth_flat (sliceExponent B s) hf).comp
    (contMDiff_leviEmbedding_mulSingle_mul l κ)
  refine h.congr fun x => ?_
  rw [Function.comp_apply, slice_eq_flat s f hκ]

/-! ### Characters of one block -/

theorem inducingCharacter_mul' (s : Fin B.length → ℂ) (m a : B.Levi F) :
    inducingCharacter B s (m * a) = inducingCharacter B s m * inducingCharacter B s a := by
  unfold inducingCharacter
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  exact congrArg Units.val (map_mul
    (Shahidi.complexPower (normalizedDeterminantAbs F (B.size i))
      (s i + (blockHalfExponent B.size i : ℂ))) (m i) (a i))

/-- The inducing character at an element of a single block. -/
theorem inducingCharacter_mulSingle (s : Fin B.length → ℂ) (l : Fin B.length)
    (y : Langlands.GeneralLinear (B.size l) F) :
    inducingCharacter B s (Pi.mulSingle l y) =
      ((((normalizedDeterminantAbs F (B.size l) y : ℝ≥0ˣ) : ℝ≥0) : ℝ) : ℂ) ^
        (s l + (blockHalfExponent B.size l : ℂ)) := by
  unfold inducingCharacter
  rw [Finset.prod_eq_single l (fun j _ hj => ?_) (fun h => absurd (Finset.mem_univ l) h),
    Pi.mulSingle_eq_same]
  rw [Pi.mulSingle_eq_of_ne hj, map_one]
  simp

/-- A positive real power of a finite product of nonnegative reals. -/
theorem ofReal_prod_cpow {ι : Type*} (S : Finset ι) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (z : ℂ) :
    (((∏ i ∈ S, r i : ℝ) : ℂ)) ^ z = ∏ i ∈ S, ((r i : ℝ) : ℂ) ^ z := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (hr a) (Finset.prod_nonneg fun i _ => hr i), ih]

theorem normalizedDeterminantAbs_diagonalUnits {n : ℕ} (a : Fin n → Fˣ) :
    (((normalizedDeterminantAbs F n (Iwasawa.diagonalUnits a) : ℝ≥0ˣ) : ℝ≥0) : ℝ) =
      ∏ c, ‖(a c : F)‖ ^ Module.finrank ℝ F := by
  rw [normalizedDeterminantAbs_apply, Iwasawa.diagonalUnits_val, Matrix.det_diagonal, norm_prod,
    Finset.prod_pow]

theorem normalizedDeterminantAbs_upperUnipotent {n : ℕ} {u : Langlands.GeneralLinear n F}
    (hu : u ∈ upperUnipotent n F) : normalizedDeterminantAbs F n u = 1 := by
  apply Units.ext
  apply NNReal.coe_injective
  rw [normalizedDeterminantAbs_apply]
  have hu' := (mem_upperUnipotent_iff (g := u)).mp hu
  have hdet : Matrix.det (u : Matrix (Fin n) (Fin n) F) = 1 := by
    rw [Matrix.det_of_isUpperTriangular (fun i j hji => hu'.1 i j hji)]
    exact Finset.prod_eq_one fun i _ => hu'.2 i
  simp [hdet]

/-- The block embedding of an upper unipotent matrix of one block is upper unipotent. -/
theorem leviEmbedding_mulSingle_mem_upperUnipotent (l : Fin B.length)
    {u : Langlands.GeneralLinear (B.size l) F} (hu : u ∈ upperUnipotent (B.size l) F) :
    B.leviEmbedding F (Pi.mulSingle l u) ∈ upperUnipotent N F := by
  rw [mem_upperUnipotent_iff] at hu ⊢
  constructor
  · intro p q hqp
    obtain ⟨⟨a, x⟩, rfl⟩ := B.indexEquiv.surjective p
    obtain ⟨⟨b, y⟩, rfl⟩ := B.indexEquiv.surjective q
    change B.leviEmbedding F (Pi.mulSingle l u) (B.index a x) (B.index b y) = 0
    by_cases hab : a = b
    · subst hab
      rw [BlockShape.leviEmbedding_apply_same]
      have hyx : y < x := (Geometric.index_strictMono B a).lt_iff_lt.mp hqp
      by_cases hal : a = l
      · subst hal
        rw [Pi.mulSingle_eq_same]
        exact hu.1 x y hyx
      · rw [Pi.mulSingle_eq_of_ne hal]
        exact Matrix.one_apply_ne (ne_of_gt hyx)
    · exact BlockShape.leviEmbedding_apply_ne B F _ x y hab
  · intro p
    obtain ⟨⟨a, x⟩, rfl⟩ := B.indexEquiv.surjective p
    change B.leviEmbedding F (Pi.mulSingle l u) (B.index a x) (B.index a x) = 1
    rw [BlockShape.leviEmbedding_apply_same]
    by_cases hal : a = l
    · subst hal
      rw [Pi.mulSingle_eq_same]
      exact hu.2 x
    · rw [Pi.mulSingle_eq_of_ne hal]
      exact Matrix.one_apply_eq x

/-- The block embedding of a diagonal matrix of one block is diagonal. -/
theorem leviEmbedding_mulSingle_diagonalUnits (l : Fin B.length) (a : Fin (B.size l) → Fˣ) :
    B.leviEmbedding F (Pi.mulSingle l (Iwasawa.diagonalUnits a)) =
      Iwasawa.diagonalUnits fun p =>
        Pi.mulSingle (M := fun j => Fin (B.size j) → Fˣ) l a (B.indexEquiv.symm p).1
          (B.indexEquiv.symm p).2 := by
  rw [← Jacquet.leviEmbedding_diagonalUnits]
  congr 1
  funext j
  by_cases hj : j = l
  · subst hj
    simp
  · rw [Pi.mulSingle_eq_of_ne hj, Pi.mulSingle_eq_of_ne hj, map_one]

/-- The coordinates of a block in the standard numbering. -/
theorem index_val (l : Fin B.length) (c : Fin (B.size l)) :
    ((B.index l c : Fin N) : ℕ) = RealLeviChart.start B.size l + c := by
  change ((finSigmaFinEquiv ⟨l, c⟩ : Fin (∑ i, B.size i)) : ℕ) = _
  exact RealLeviChart.val_pos B.size l c

theorem start_singletons (p : Fin N) : RealLeviChart.start (singletons N).size p = (p : ℕ) := by
  rw [RealLeviChart.start]
  calc
    _ = ∑ b ∈ Finset.range (p : ℕ), (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [dite_eq_left ((Finset.mem_range.mp hb).trans p.isLt), singletons_size]
    _ = _ := by simp

/-- The half-modulus exponent of a coordinate of the Borel subgroup is the half-modulus exponent
of its block plus the half-modulus exponent of the coordinate in the Borel subgroup of the
block. -/
theorem blockHalfExponent_singletons_index (l : Fin B.length) (c : Fin (B.size l)) :
    blockHalfExponent (singletons N).size (B.index l c) =
      blockHalfExponent B.size l + (((B.size l : ℝ) - 1) / 2 - (c : ℕ)) := by
  rw [blockHalfExponent_eq_rank, blockHalfExponent_eq_rank, start_singletons, index_val]
  have h1 : (∑ j, (singletons N).size j) = N := by simp
  have h2 : (∑ j, B.size j) = N := B.sum_eq
  rw [h1, h2, singletons_size]
  push_cast
  ring

/-! ### Covariance of block restrictions -/

section Covariance

variable {πt : Blocks F (singletons N)}
  (χt : ∀ p : Fin (singletons N).length, Langlands.GeneralLinear ((singletons N).size p) F →* ℂˣ)
  (χ : Fin B.length → ℕ → Fˣ → ℂ)

/-- The character of the Borel induction at the diagonal of one block is the inducing character
of the block times the principal-series character of the block. -/
theorem characterInducingMultiplier_mulSingle_diagonal
    (hχχ : ∀ l (c : Fin (B.size l)) (x : Fˣ),
      (χt (B.index l c) (GeneralLinear.scalar x) : ℂ) = χ l c x)
    (s : Fin B.length → ℂ) (l : Fin B.length) (a : Fin (B.size l) → Fˣ) :
    characterInducingMultiplier χt (fun p => s (B.coordinateBlock p))
        (singletonLevi F fun p => Pi.mulSingle (M := fun j => Fin (B.size j) → Fˣ) l a
          (B.indexEquiv.symm p).1 (B.indexEquiv.symm p).2) =
      inducingCharacter B s (Pi.mulSingle l (Iwasawa.diagonalUnits a)) *
        principalSeriesCharacter F (B.size l) (χ l) a := by
  classical
  rw [characterInducingMultiplier_singletonLevi, inducingCharacter_mulSingle,
    normalizedDeterminantAbs_diagonalUnits, ofReal_prod_cpow _ _ (fun c => by positivity),
    principalSeriesCharacter, ← Finset.prod_mul_distrib]
  set G : Fin N → ℂ := fun p => singletonCoordinateWeight χt (fun p => s (B.coordinateBlock p))
    (fun k => (blockHalfExponent (singletons N).size k : ℂ)) p
    (Pi.mulSingle (M := fun j => Fin (B.size j) → Fˣ) l a (B.indexEquiv.symm p).1
      (B.indexEquiv.symm p).2) with hG
  rw [(Fintype.prod_equiv B.indexEquiv (fun q => G (B.indexEquiv q)) G (fun q => rfl)).symm,
    Fintype.prod_sigma]
  rw [Finset.prod_eq_single l (fun j _ hj => ?_) (fun h => absurd (Finset.mem_univ l) h)]
  · refine Finset.prod_congr rfl fun c _ => ?_
    have hcb : B.coordinateBlock (B.indexEquiv ⟨l, c⟩) = l := by
      simp [BlockShape.coordinateBlock]
    have hx : ((((normalizedAbsUnits F (a c) : ℝ≥0) : ℝ)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr (normalizedAbsUnits F (a c)).ne_zero)
    simp only [hG, singletonCoordinateWeight, hcb]
    rw [Equiv.symm_apply_apply]
    simp only [Pi.mulSingle_eq_same]
    rw [show B.indexEquiv ⟨l, c⟩ = B.index l c from rfl, hχχ, blockHalfExponent_singletons_index]
    rw [show s l + (((blockHalfExponent B.size l : ℝ) + (((B.size l : ℝ) - 1) / 2 - (c : ℝ)) : ℝ)
        : ℂ) = (s l + (blockHalfExponent B.size l : ℂ)) + (((B.size l : ℂ) - 1) / 2 - (c : ℂ)) by
        push_cast; ring,
      Complex.cpow_add _ _ hx]
    rw [← normalizedAbsUnits_apply]
    ring
  · refine Finset.prod_eq_one fun c _ => ?_
    simp only [hG, singletonCoordinateWeight]
    rw [Equiv.symm_apply_apply]
    simp only [Pi.mulSingle_eq_of_ne hj]
    simp [GeneralLinear.scalar]

/-- The block restriction of a slice transforms under the Borel subgroup of the block like the
principal series of the characters `χ_{l,0}, …, χ_{l,N_l-1}`. -/
theorem slice_mulSingle_covariance
    (hχt : ∀ p (v : (πt p).KFinite) g, v.val g = (χt p g : ℂ) * v.val 1)
    (hχχ : ∀ l (c : Fin (B.size l)) (x : Fˣ),
      (χt (B.index l c) (GeneralLinear.scalar x) : ℂ) = χ l c x)
    (s : Fin B.length → ℂ) {f : Langlands.GeneralLinear N F → ℂ}
    (hf : f ∈ inducedKFinite πt (fun p => s (B.coordinateBlock p)))
    (κ : Langlands.GeneralLinear N F) (l : Fin B.length) (a : Fin (B.size l) → Fˣ)
    (u : upperUnipotent (B.size l) F) (x : Langlands.GeneralLinear (B.size l) F) :
    slice B s f κ (Pi.mulSingle l ((Iwasawa.diagonalUnits a : Langlands.GeneralLinear (B.size l) F) *
        (u : Langlands.GeneralLinear (B.size l) F) * x)) =
      principalSeriesCharacter F (B.size l) (χ l) a * slice B s f κ (Pi.mulSingle l x) := by
  set ã : Fin N → Fˣ := fun p => Pi.mulSingle (M := fun j => Fin (B.size j) → Fˣ) l a
    (B.indexEquiv.symm p).1 (B.indexEquiv.symm p).2 with hã
  have hm : (Pi.mulSingle l ((Iwasawa.diagonalUnits a : Langlands.GeneralLinear (B.size l) F) *
        (u : Langlands.GeneralLinear (B.size l) F) * x) : B.Levi F) =
      Pi.mulSingle l (Iwasawa.diagonalUnits a) * Pi.mulSingle l (u : Langlands.GeneralLinear _ F) *
        Pi.mulSingle l x := by
    simp only [Pi.mulSingle_mul]
  have h1 : B.leviEmbedding F (Pi.mulSingle l (Iwasawa.diagonalUnits a)) =
      (singletons N).leviEmbedding F (singletonLevi F ã) := by
    rw [leviEmbedding_singletonLevi, leviEmbedding_mulSingle_diagonalUnits]
  have h2 : B.leviEmbedding F (Pi.mulSingle l (u : Langlands.GeneralLinear (B.size l) F)) ∈
      (singletons N).unipotentSubgroup F := by
    rw [singletons_unipotentSubgroup]
    exact leviEmbedding_mulSingle_mem_upperUnipotent l u.2
  have hcov : f ∈ covariantFunctions πt (fun p => s (B.coordinateBlock p)) := hf.1.2 []
  have hf' : f (B.leviEmbedding F (Pi.mulSingle l (Iwasawa.diagonalUnits a) *
        Pi.mulSingle l (u : Langlands.GeneralLinear (B.size l) F) * Pi.mulSingle l x) * κ) =
      characterInducingMultiplier χt (fun p => s (B.coordinateBlock p)) (singletonLevi F ã) *
        f (B.leviEmbedding F (Pi.mulSingle l x) * κ) := by
    have hcc := inducedKFinite_character_covariance χt hχt ⟨f, hf⟩ (singletonLevi F ã)
      (B.leviEmbedding F (Pi.mulSingle l (u : Langlands.GeneralLinear (B.size l) F)) *
        (B.leviEmbedding F (Pi.mulSingle l x) * κ))
    rw [map_mul, map_mul, h1, mul_assoc, mul_assoc]
    refine hcc.trans ?_
    congr 1
    exact hcov.1 _ h2 _
  have hu1 : inducingCharacter B s (Pi.mulSingle l (u : Langlands.GeneralLinear (B.size l) F)) =
      1 := by
    rw [inducingCharacter_mulSingle, normalizedDeterminantAbs_upperUnipotent u.2]
    simp
  have hne := PrincipalSeries.inducingCharacter_ne_zero s
    (Pi.mulSingle l (Iwasawa.diagonalUnits a) : B.Levi F)
  simp only [slice]
  rw [hm, hf', characterInducingMultiplier_mulSingle_diagonal χt χ hχχ, inducingCharacter_mul',
    inducingCharacter_mul', hu1, mul_one, mul_inv]
  field_simp

/-- For `κ ∈ K`, the restriction of the slice at `κ` to the block `l` lies in the principal
series of the characters `χ_{l,0}, …, χ_{l,N_l-1}`. -/
theorem slice_mulSingle_mem_principalSeries
    (hχt : ∀ p (v : (πt p).KFinite) g, v.val g = (χt p g : ℂ) * v.val 1)
    (hχχ : ∀ l (c : Fin (B.size l)) (x : Fˣ),
      (χt (B.index l c) (GeneralLinear.scalar x) : ℂ) = χ l c x)
    (s : Fin B.length → ℂ) {f : Langlands.GeneralLinear N F → ℂ}
    (hf : f ∈ inducedKFinite πt (fun p => s (B.coordinateBlock p)))
    {κ : Langlands.GeneralLinear N F} (hκ : κ ∈ unitaryCompact F N) (l : Fin B.length) :
    (fun x => slice B s f κ (Pi.mulSingle l x)) ∈ principalSeries F (B.size l) (χ l) :=
  ⟨contMDiff_slice_mulSingle s hf.1.1 hκ l, fun a u x =>
    slice_mulSingle_covariance χt χ hχt hχχ s hf κ l a u x⟩

end Covariance

end Langlands.NormalizedIntertwining.Archimedean
