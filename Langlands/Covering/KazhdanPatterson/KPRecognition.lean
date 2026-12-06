import Langlands.Covering.KazhdanPatterson.ComparisonFromCorootDefects
import Langlands.Covering.KazhdanPatterson.TrivialDefectBruhatSplitting
import Langlands.Covering.KazhdanPatterson.SteinbergPushout
import Langlands.Covering.KazhdanPatterson.SteinbergCoordinatePullback
import Langlands.Covering.KazhdanPatterson.DeterminantBruhatFactors

/-! # Recognizing the Kazhdan–Patterson covers of `GL_r` -/

noncomputable section

namespace Langlands.CentralTwoCocycle

open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

universe uG uA uH uK

variable {G : Type uG} [Group G] {A : Type uA} [CommGroup A]

/-- The point of the ratio extension determined by two points over the same base point. -/
def comparisonRatioPoint (σ τ : CentralTwoCocycle G A) (x : σ.Extension) (y : τ.Extension) :
    (comparisonRatio σ τ).Extension :=
  ⟨y.left / x.left, x.right⟩

@[simp]
theorem comparisonRatioPoint_right (σ τ : CentralTwoCocycle G A) (x : σ.Extension)
    (y : τ.Extension) : (comparisonRatioPoint σ τ x y).right = x.right := rfl

theorem comparisonRatioPoint_mul (σ τ : CentralTwoCocycle G A) {x x' : σ.Extension}
    {y y' : τ.Extension} (h : x.right = y.right) (h' : x'.right = y'.right) :
    comparisonRatioPoint σ τ x y * comparisonRatioPoint σ τ x' y' =
      comparisonRatioPoint σ τ (x * x') (y * y') := by
  apply NormalizedTwoCocycle.Extension.ext
  · change (y.left / x.left) * (y'.left / x'.left) * comparisonRatio σ τ (x.right, x'.right) =
      (y.left * y'.left * τ (y.right, y'.right)) / (x.left * x'.left * σ (x.right, x'.right))
    rw [comparisonRatio_apply, h, h', div_mul_div_comm, div_mul_div_comm]
  · rfl

theorem comparisonRatioPoint_inl_mul (σ τ : CentralTwoCocycle G A) (a : A) (x : σ.Extension)
    (y : τ.Extension) :
    comparisonRatioPoint σ τ (inl σ a * x) (inl τ a * y) = comparisonRatioPoint σ τ x y := by
  apply NormalizedTwoCocycle.Extension.ext
  · change (a * y.left * τ (1, y.right)) / (a * x.left * σ (1, x.right)) = y.left / x.left
    rw [NormalizedTwoCocycle.one_left, NormalizedTwoCocycle.one_left, mul_one, mul_one,
      mul_div_mul_left_eq_div]
  · exact one_mul x.right

/-- The coefficient ratio of two homomorphisms to a central extension over the same base map. -/
def leftRatioHom {K : Type uK} [Group K] (σ : CentralTwoCocycle G A) (φ ψ : K →* σ.Extension)
    (h : ∀ k, (φ k).right = (ψ k).right) : K →* A :=
  MonoidHom.mk' (fun k => (ψ k).left / (φ k).left) fun k k' => by
    have hφ := congrArg NormalizedTwoCocycle.Extension.left (map_mul φ k k')
    have hψ := congrArg NormalizedTwoCocycle.Extension.left (map_mul ψ k k')
    change (φ (k * k')).left = (φ k).left * (φ k').left * σ ((φ k).right, (φ k').right) at hφ
    change (ψ (k * k')).left = (ψ k).left * (ψ k').left * σ ((ψ k).right, (ψ k').right) at hψ
    change (ψ (k * k')).left / (φ (k * k')).left =
      (ψ k).left / (φ k).left * ((ψ k').left / (φ k').left)
    rw [hφ, hψ, h k, h k', mul_div_mul_right_eq_div, div_mul_div_comm]

theorem eq_of_leftRatioHom_eq_one {K : Type uK} [Group K] (σ : CentralTwoCocycle G A)
    (φ ψ : K →* σ.Extension) (h : ∀ k, (φ k).right = (ψ k).right)
    (h1 : leftRatioHom σ φ ψ h = 1) : φ = ψ := by
  ext k
  · have hk := DFunLike.congr_fun h1 k
    change (ψ k).left / (φ k).left = 1 at hk
    exact (div_eq_one.mp hk).symm
  · exact h k

variable {H : Type uH} [Group H]

theorem pullbackExtensionMap_injective (σ : CentralTwoCocycle G A) (j : H →* G)
    (hj : Function.Injective j) : Function.Injective (pullbackExtensionMap σ j) := by
  intro x y h
  apply NormalizedTwoCocycle.Extension.ext
  · have hl := congrArg NormalizedTwoCocycle.Extension.left h
    change x.left * 1 = y.left * 1 at hl
    simpa only [mul_one] using hl
  · exact hj (congrArg NormalizedTwoCocycle.Extension.right h)

/-- A point of the extension over the image of `j` comes from the pullback along `j`. -/
theorem exists_pullbackExtensionMap_eq (σ : CentralTwoCocycle G A) (j : H →* G)
    (x : σ.Extension) (h : H) (hx : x.right = j h) :
    ∃ z : (σ.pullback j).Extension, pullbackExtensionMap σ j z = x ∧ z.right = h := by
  refine ⟨⟨x.left, h⟩, ?_, rfl⟩
  apply NormalizedTwoCocycle.Extension.ext
  · exact mul_one _
  · exact hx.symm

/-- The commutator with a point of a central extension depends only on the base point. -/
theorem commutator_eq_of_right_eq (σ : CentralTwoCocycle G A) (g f f' : σ.Extension)
    (h : f.right = f'.right) : g * f * g⁻¹ * f⁻¹ = g * f' * g⁻¹ * f'⁻¹ := by
  obtain ⟨a, ha⟩ : f⁻¹ * f' ∈ (inl σ).range := by
    rw [NormalizedTwoCocycle.Extension.range_inl_eq_ker_projection, MonoidHom.mem_ker, map_mul,
      map_inv]
    change (f.right)⁻¹ * f'.right = 1
    rw [h, inv_mul_cancel]
  have hf' : f' = f * inl σ a := by rw [ha, mul_inv_cancel_left]
  have hc : inl σ a * g⁻¹ = g⁻¹ * inl σ a :=
    (Subgroup.mem_center_iff.mp (σ.inl_mem_center a) g⁻¹).symm
  rw [hf']
  calc g * f * g⁻¹ * f⁻¹ = g * f * (g⁻¹ * inl σ a) * (inl σ a)⁻¹ * f⁻¹ := by group
    _ = g * (f * inl σ a) * g⁻¹ * (f * inl σ a)⁻¹ := by rw [← hc]; group

/-- Cochain-free map data when the source values are the target values at the images. -/
def mapDataOfEq {σ : CentralTwoCocycle H A} {τ : CentralTwoCocycle G A} (j : H →* G)
    (h : ∀ x y, σ (x, y) = τ (j x, j y)) :
    NormalizedTwoCocycle.MapData σ τ (MonoidHom.id A) j where
  cochain _ := 1
  equivariant _ _ := rfl
  compatible x y := by
    change σ (x, y) * 1 = 1 * 1 * τ (j x, j y)
    rw [h, mul_one, mul_one, one_mul]

/-- Map data over the identities restricts along a homomorphism to the pullbacks, followed by
an identification of the pulled-back target. -/
def mapDataPullback {σ τ : CentralTwoCocycle G A}
    (m : NormalizedTwoCocycle.MapData σ τ (MonoidHom.id A) (MonoidHom.id G)) (j : H →* G)
    {τ' : CentralTwoCocycle H A} (h : ∀ x y, τ (j x, j y) = τ' (x, y)) :
    NormalizedTwoCocycle.MapData (σ.pullback j) τ' (MonoidHom.id A) (MonoidHom.id H) where
  cochain x := m.cochain (j x)
  equivariant _ _ := rfl
  compatible x y := by
    have hm := m.compatible (j x) (j y)
    change σ (j x, j y) * m.cochain (j x * j y) =
      m.cochain (j x) * m.cochain (j y) * τ (j x, j y) at hm
    change σ (j x, j y) * m.cochain (j (x * y)) = m.cochain (j x) * m.cochain (j y) * τ' (x, y)
    rw [map_mul, hm, h]

end Langlands.CentralTwoCocycle

namespace Langlands.KazhdanPatterson

open Matrix (SpecialLinearGroup)
open Matrix.SpecialLinearGroup (toGL toGL_injective transvection transvection_add)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection projection_surjective)

attribute [local instance] trivialCoefficientAction

universe u v w

variable {F : Type u} [Field F] {A : Type v} [CommGroup A]

private theorem sl_transvection_pow' {m : ℕ} {i j : Fin m} (hij : i ≠ j) (a : F) (e : ℕ) :
    (transvection hij a) ^ e = transvection hij ((e : F) * a) := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ, ih, ← transvection_add, Nat.cast_succ, add_mul, one_mul]

/-- A homomorphism from `SL_{m+1}(F)` to a group of exponent dividing `n`, with `n` invertible
in `F`, is trivial: every root transvection is an `n`-th power of a root transvection. -/
theorem specialLinear_hom_eq_one {m n : ℕ} (hn : (n : F) ≠ 0) (hA : ∀ a : A, a ^ n = 1)
    (χ : SpecialLinearGroup (Fin (m + 1)) F →* A) : χ = 1 := by
  have h : χ.comp (typeASteinbergProjection m F) = 1 := by
    apply Covering.BrylinskiDeligne.SteinbergGroup.hom_ext
    intro α t
    rw [MonoidHom.comp_apply, typeASteinbergProjection_rootGenerator, MonoidHom.one_apply]
    have ht : typeARootPoint α t = transvection α.property ((n : F)⁻¹ * t) ^ n := by
      rw [sl_transvection_pow', ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
      rfl
    rw [ht, map_pow, hA]
  ext g
  obtain ⟨x, rfl⟩ := typeASteinbergProjection_surjective m F g
  exact DFunLike.congr_fun h x

/-! ### Assembling a section of `GL_r` from `SL_r` and a torus line -/

section Assembly

variable {m : ℕ}

/-- The torus line `x ↦ diag(x, 1, …, 1)` in `GL_{m+1}`. -/
def firstTorusLine (m : ℕ) : Fˣ →* GeneralLinear (m + 1) F :=
  diagonalUnits.comp (MonoidHom.mulSingle (fun _ : Fin (m + 1) => Fˣ) 0)

theorem firstTorusLine_apply (x : Fˣ) :
    firstTorusLine m x = diagonalUnits (Pi.mulSingle (0 : Fin (m + 1)) x) := rfl

@[simp]
theorem determinant_firstTorusLine (x : Fˣ) :
    GeneralLinear.determinant (firstTorusLine m x) = x := by
  rw [firstTorusLine_apply, determinant_diagonalUnits, diagonalDeterminant_apply,
    Fintype.prod_pi_mulSingle']

/-- Conjugation of a root transvection by a diagonal matrix scales its parameter. -/
theorem diagonalUnits_conj_transvection {n : ℕ} (d : Fin n → Fˣ) {i j : Fin n} (hij : i ≠ j)
    (a : F) :
    diagonalUnits d * toGL (transvection hij a) * (diagonalUnits d)⁻¹ =
      toGL (transvection hij ((↑(d i / d j) : F) * a)) := by
  rw [mul_inv_eq_iff_eq_mul]
  apply Units.ext
  ext u v
  change (Matrix.diagonal (fun k => ((d k : Fˣ) : F)) * Matrix.transvection i j a) u v =
    (Matrix.transvection i j ((↑(d i / d j) : F) * a) *
      Matrix.diagonal (fun k => ((d k : Fˣ) : F))) u v
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  rcases eq_or_ne u v with rfl | huv
  · have h : ¬ (i = u ∧ j = u) := fun h => hij (h.1.trans h.2.symm)
    simp [Matrix.transvection, h]
  · by_cases h : i = u ∧ j = v
    · obtain ⟨rfl, rfl⟩ := h
      simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_ne hij, zero_add,
        Matrix.single_apply_same, Units.val_div_eq_div_val]
      rw [mul_right_comm ((d i : F) / (d j : F)) a, div_mul_cancel₀ _ (d j).ne_zero]
    · simp [Matrix.transvection, h, huv]

/-- Conjugation by `diag(v, 1, …, 1)` multiplies the parameter of `x_{0b}` by `v`. -/
theorem firstTorusLine_conj_transvection (v : Fˣ) {b : Fin (m + 1)} (h0b : (0 : Fin (m + 1)) ≠ b)
    (a : F) :
    firstTorusLine m v * toGL (transvection h0b a) * (firstTorusLine m v)⁻¹ =
      toGL (transvection h0b ((v : F) * a)) := by
  rw [firstTorusLine_apply, diagonalUnits_conj_transvection, Pi.mulSingle_eq_same,
    Pi.mulSingle_eq_of_ne h0b.symm, div_one]

/-- Conjugation by `diag(v, 1, …, 1)` multiplies the parameter of `x_{b0}` by `v⁻¹`. -/
theorem firstTorusLine_conj_transvection_symm (v : Fˣ) {b : Fin (m + 1)}
    (h0b : (0 : Fin (m + 1)) ≠ b) (a : F) :
    firstTorusLine m v * toGL (transvection h0b.symm a) * (firstTorusLine m v)⁻¹ =
      toGL (transvection h0b.symm ((↑v⁻¹ : F) * a)) := by
  rw [firstTorusLine_apply, diagonalUnits_conj_transvection, Pi.mulSingle_eq_same,
    Pi.mulSingle_eq_of_ne h0b.symm, one_div]

/-- Conjugation of `SL_n` by an element of `GL_n`. -/
def slConj {n : ℕ} (g : GeneralLinear n F) :
    SpecialLinearGroup (Fin n) F →* SpecialLinearGroup (Fin n) F where
  toFun h := ⟨(g * toGL h * g⁻¹).val, by
    rw [← Matrix.GeneralLinearGroup.val_det_apply, map_mul, map_mul, map_inv,
      Matrix.SpecialLinearGroup.coeToGL_det, mul_one, mul_inv_cancel, Units.val_one]⟩
  map_one' := by
    apply Subtype.ext
    simp
  map_mul' h h' := by
    apply Subtype.ext
    change (g * toGL (h * h') * g⁻¹).val = (g * toGL h * g⁻¹).val * (g * toGL h' * g⁻¹).val
    rw [← Units.val_mul, map_mul]
    congr 1
    group

@[simp]
theorem toGL_slConj {n : ℕ} (g : GeneralLinear n F) (h : SpecialLinearGroup (Fin n) F) :
    toGL (slConj g h) = g * toGL h * g⁻¹ := Units.ext rfl

/-- The determinant-one part `g · diag(det g, 1, …, 1)⁻¹` of an element of `GL_{m+1}`. -/
def slPart (g : GeneralLinear (m + 1) F) : SpecialLinearGroup (Fin (m + 1)) F :=
  ⟨(g * (firstTorusLine m (GeneralLinear.determinant g))⁻¹).val, by
    rw [← Matrix.GeneralLinearGroup.val_det_apply, map_mul, map_inv, determinant_firstTorusLine,
      mul_inv_cancel, Units.val_one]⟩

@[simp]
theorem toGL_slPart (g : GeneralLinear (m + 1) F) :
    toGL (slPart g) = g * (firstTorusLine m (GeneralLinear.determinant g))⁻¹ := Units.ext rfl

theorem slPart_mul (g h : GeneralLinear (m + 1) F) :
    slPart (g * h) =
      slPart g * slConj (firstTorusLine m (GeneralLinear.determinant g)) (slPart h) := by
  apply toGL_injective
  rw [map_mul, toGL_slPart, toGL_slPart, toGL_slConj, toGL_slPart, map_mul, map_mul]
  group

variable {n : ℕ} (hn : (n : F) ≠ 0) (hA : ∀ a : A, a ^ n = 1)
  (R : CentralTwoCocycle (GeneralLinear (m + 1) F) A)
  (σS : SpecialLinearGroup (Fin (m + 1)) F →* R.Extension) (hσS : ∀ g, (σS g).right = toGL g)
  (τ : Fˣ →* R.Extension) (hτ : ∀ x, (τ x).right = firstTorusLine m x)

include hn hA hσS hτ in
/-- The torus line normalizes the splitting over `SL_{m+1}`: the discrepancy is a homomorphism
from `SL_{m+1}(F)` to the coefficients, hence trivial. -/
theorem torusLine_conj_section (x : Fˣ) (g : SpecialLinearGroup (Fin (m + 1)) F) :
    τ x * σS g * (τ x)⁻¹ = σS (slConj (firstTorusLine m x) g) := by
  let φ := (MulAut.conj (τ x)).toMonoidHom.comp σS
  let ψ := σS.comp (slConj (firstTorusLine m x))
  have h (k : SpecialLinearGroup (Fin (m + 1)) F) : (φ k).right = (ψ k).right := by
    change (τ x * σS k * (τ x)⁻¹).right = (σS (slConj (firstTorusLine m x) k)).right
    rw [hσS, toGL_slConj, NormalizedTwoCocycle.Extension.mul_right,
      NormalizedTwoCocycle.Extension.mul_right, NormalizedTwoCocycle.Extension.inv_right, hσS, hτ]
  have hφψ := CentralTwoCocycle.eq_of_leftRatioHom_eq_one R φ ψ h
    (specialLinear_hom_eq_one hn hA _)
  exact DFunLike.congr_fun hφψ g

/-- The section `g ↦ σ_SL(g · t(det g)⁻¹) · τ(det g)`. -/
def assembledSection : GeneralLinear (m + 1) F →* R.Extension :=
  MonoidHom.mk' (fun g => σS (slPart g) * τ (GeneralLinear.determinant g)) fun g h => by
    have hc := torusLine_conj_section hn hA R σS hσS τ hτ (GeneralLinear.determinant g) (slPart h)
    rw [slPart_mul, map_mul, map_mul, map_mul, ← hc]
    group

include hσS hτ in
theorem projection_assembledSection (g : GeneralLinear (m + 1) F) :
    projection R (assembledSection hn hA R σS hσS τ hτ g) = g := by
  change (σS (slPart g) * τ (GeneralLinear.determinant g)).right = g
  rw [NormalizedTwoCocycle.Extension.mul_right, hσS, hτ, toGL_slPart, inv_mul_cancel_right]

end Assembly

/-! ### Coroot defects of the two covers restricted to `SL_{m+1}` -/

section Defects

open CentralTwoCocycle (pullbackExtensionMap pullbackExtensionMap_inl)

variable {m : ℕ} {F : Type u} [Field F] {A : Type v} [CommGroup A] {n : ℕ}
  (hn : (n : F) ≠ 0) (hA : ∀ a : A, a ^ n = 1)

/-- Two central covers of `SL_{m+1}` with the same coroot defects at every root have a ratio
cover with trivial coroot defects. -/
theorem comparisonRatio_rootCorootPowerDefect_of_eq
    (σ τ : CentralTwoCocycle (SpecialLinearGroup (Fin (m + 1)) F) A) (B : Fˣ →* Fˣ →* A)
    (hσ : ∀ {i j : Fin (m + 1)} (hij : i ≠ j) (x y : Fˣ),
      (rootCorootPowerDefect n (projection_surjective σ) hn σ.ker_projection_le_center
        (σ.ker_projection_pow n hA) hij x y).val = inl σ (B x y))
    (hτ : ∀ {i j : Fin (m + 1)} (hij : i ≠ j) (x y : Fˣ),
      (rootCorootPowerDefect n (projection_surjective τ) hn τ.ker_projection_le_center
        (τ.ker_projection_pow n hA) hij x y).val = inl τ (B x y))
    {i j : Fin (m + 1)} (hij : i ≠ j) (x y : Fˣ) :
    (rootCorootPowerDefect n (projection_surjective (CentralTwoCocycle.comparisonRatio σ τ)) hn
      (CentralTwoCocycle.comparisonRatio σ τ).ker_projection_le_center
      ((CentralTwoCocycle.comparisonRatio σ τ).ker_projection_pow n hA) hij x y).val = 1 := by
  let f := typeASteinbergCoverHom n (projection_surjective σ) hn σ.ker_projection_le_center
    (σ.ker_projection_pow n hA)
  let g := typeASteinbergCoverHom n (projection_surjective τ) hn τ.ker_projection_le_center
    (τ.ker_projection_pow n hA)
  have hf : (projection σ).comp f = typeASteinbergProjection m F :=
    typeASteinbergCoverHom_projection n (projection_surjective σ) hn σ.ker_projection_le_center
      (σ.ker_projection_pow n hA)
  have hg : (projection τ).comp g = typeASteinbergProjection m F :=
    typeASteinbergCoverHom_projection n (projection_surjective τ) hn τ.ker_projection_le_center
      (τ.ker_projection_pow n hA)
  have h (α : TypeARoot (m + 1)) (a b : Fˣ) : (f (typeASteinbergDefect α a b).val).left =
      (g (typeASteinbergDefect α a b).val).left := by
    rw [typeASteinberg_map_defect_eq_rootCoroot n (projection_surjective σ) hn
        σ.ker_projection_le_center (σ.ker_projection_pow n hA) f hf α a b,
      typeASteinberg_map_defect_eq_rootCoroot n (projection_surjective τ) hn
        τ.ker_projection_le_center (τ.ker_projection_pow n hA) g hg α a b,
      hσ, hτ, NormalizedTwoCocycle.Extension.inl_left, NormalizedTwoCocycle.Extension.inl_left]
  exact comparisonRatio_rootCorootPowerDefect hn hA σ τ f g hf hg h ⟨(i, j), hij⟩ x y

include hA in
/-- Conjugation by a point of a central cover of `GL_{m+1}` that scales a root transvection
scales the canonical power lifts of the restriction to `SL_{m+1}`. -/
theorem conj_pullback_transvectionPowerLift
    (σ : CentralTwoCocycle (GeneralLinear (m + 1) F) A) (g : σ.Extension) {i j : Fin (m + 1)}
    (hij : i ≠ j) (d : F)
    (hg : ∀ a : F, g.right * toGL (transvection hij a) * g.right⁻¹ =
      toGL (transvection hij (d * a))) (a : F) :
    g * pullbackExtensionMap σ toGL
        (transvectionPowerLift n (projection_surjective (σ.pullback toGL)) hij a) * g⁻¹ =
      pullbackExtensionMap σ toGL
        (transvectionPowerLift n (projection_surjective (σ.pullback toGL)) hij (d * a)) := by
  let σ' := σ.pullback toGL
  let y := (projection_surjective σ' (transvection hij ((n : F)⁻¹ * a))).choose
  have hy : y.right = transvection hij ((n : F)⁻¹ * a) :=
    (projection_surjective σ' (transvection hij ((n : F)⁻¹ * a))).choose_spec
  obtain ⟨z, hz, hzr⟩ := CentralTwoCocycle.exists_pullbackExtensionMap_eq σ toGL
    (g * pullbackExtensionMap σ toGL y * g⁻¹) (transvection hij ((n : F)⁻¹ * (d * a))) (by
      rw [NormalizedTwoCocycle.Extension.mul_right, NormalizedTwoCocycle.Extension.mul_right,
        NormalizedTwoCocycle.Extension.inv_right, CentralTwoCocycle.pullbackExtensionMap_right, hy, hg,
        mul_left_comm])
  have h1 : transvectionPowerLift n (projection_surjective σ') hij (d * a) = z ^ n :=
    transvectionPowerLift_eq_pow n (projection_surjective σ') σ'.ker_projection_le_center
      (σ'.ker_projection_pow n hA) hij (d * a) z hzr
  change g * pullbackExtensionMap σ toGL (y ^ n) * g⁻¹ = _
  rw [h1, map_pow, map_pow, hz, conj_pow]

/-- **The coroot defects of a cover of `GL_{m+1}` from a torus commutator.** Let `T(v)` lift
`diag(v, 1, …, 1)` and `ℓ(x)` lift the coroot point `diag(x, x⁻¹)` in the coordinates `0, b` of
a central cover of `GL_{m+1}(F)`. If their commutators are `T(v) ℓ(x) T(v)⁻¹ ℓ(x)⁻¹ =
B(x, v)⁻¹` for a bimultiplicative `B`, then the restriction of the cover to `SL_{m+1}(F)` has
coroot defect `B` at every root. -/
theorem pullback_rootCorootPowerDefect_of_commutator
    (σ : CentralTwoCocycle (GeneralLinear (m + 1) F) A) (B : Fˣ →* Fˣ →* A)
    {b : Fin (m + 1)} (h0b : (0 : Fin (m + 1)) ≠ b) (T ℓ : Fˣ → σ.Extension)
    (hT : ∀ v, (T v).right = firstTorusLine m v)
    (hℓ : ∀ x, (ℓ x).right =
      diagonalUnits (fun k => if k = 0 then x else if k = b then x⁻¹ else 1))
    (hcomm : ∀ v x, T v * ℓ x * (T v)⁻¹ * (ℓ x)⁻¹ = inl σ (B x v)⁻¹)
    {i j : Fin (m + 1)} (hij : i ≠ j) (x y : Fˣ) :
    (rootCorootPowerDefect n (projection_surjective (σ.pullback toGL)) hn
      (σ.pullback toGL).ker_projection_le_center ((σ.pullback toGL).ker_projection_pow n hA)
      hij x y).val = inl (σ.pullback toGL) (B x y) := by
  let σ' := σ.pullback toGL
  let P := pullbackExtensionMap σ toGL
  have hX (v : Fˣ) (a : F) :
      T v * P (transvectionPowerLift n (projection_surjective σ') h0b a) * (T v)⁻¹ =
        P (transvectionPowerLift n (projection_surjective σ') h0b ((v : F) * a)) :=
    conj_pullback_transvectionPowerLift hA σ (T v) h0b (v : F)
      (fun a => by rw [hT]; exact firstTorusLine_conj_transvection v h0b a) a
  have hY (v : Fˣ) (a : F) :
      T v * P (transvectionPowerLift n (projection_surjective σ') h0b.symm a) * (T v)⁻¹ =
        P (transvectionPowerLift n (projection_surjective σ') h0b.symm ((↑v⁻¹ : F) * a)) :=
    conj_pullback_transvectionPowerLift hA σ (T v) h0b.symm (↑v⁻¹ : F)
      (fun a => by rw [hT]; exact firstTorusLine_conj_transvection_symm v h0b a) a
  let Wl := rootWeylPowerLift n (projection_surjective σ') 0 b h0b
  have hW (v z : Fˣ) : T v * P (Wl z) * (T v)⁻¹ = P (Wl (v * z)) := by
    change T v * P (transvectionPowerLift n (projection_surjective σ') h0b (z : F) *
      (transvectionPowerLift n (projection_surjective σ') h0b.symm (-(↑z⁻¹ : F)) *
        transvectionPowerLift n (projection_surjective σ') h0b (z : F))) * (T v)⁻¹ =
      P (transvectionPowerLift n (projection_surjective σ') h0b (↑(v * z) : F) *
        (transvectionPowerLift n (projection_surjective σ') h0b.symm (-(↑(v * z)⁻¹ : F)) *
          transvectionPowerLift n (projection_surjective σ') h0b (↑(v * z) : F)))
    have hvz : (-(↑(v * z)⁻¹ : F)) = (↑v⁻¹ : F) * -(↑z⁻¹ : F) := by
      rw [mul_inv_rev, Units.val_mul]
      ring
    rw [hvz, Units.val_mul, map_mul, map_mul, map_mul, map_mul, ← hX, ← hY]
    group
  let L := rootCorootPowerLift n (projection_surjective σ') h0b
  have hL (v x : Fˣ) : T v * P (L x) * (T v)⁻¹ = P (L (v * x)) * (P (L v))⁻¹ := by
    change T v * P (Wl x * (Wl 1)⁻¹) * (T v)⁻¹ =
      P (Wl (v * x) * (Wl 1)⁻¹) * (P (Wl v * (Wl 1)⁻¹))⁻¹
    rw [map_mul, map_mul, map_mul, map_inv]
    calc T v * (P (Wl x) * (P (Wl 1))⁻¹) * (T v)⁻¹ =
        (T v * P (Wl x) * (T v)⁻¹) * (T v * P (Wl 1) * (T v)⁻¹)⁻¹ := by group
      _ = _ := by rw [hW, hW, mul_one]; group
  have hP0 (x v : Fˣ) :
      P (rootCorootPowerDefect n (projection_surjective σ') hn σ'.ker_projection_le_center
        (σ'.ker_projection_pow n hA) h0b x v).val = inl σ (B x v) := by
    have h1 : T v * P (L x) * (T v)⁻¹ * (P (L x))⁻¹ = T v * ℓ x * (T v)⁻¹ * (ℓ x)⁻¹ :=
      CentralTwoCocycle.commutator_eq_of_right_eq σ _ _ _ (by
        rw [CentralTwoCocycle.pullbackExtensionMap_right, hℓ]
        exact toGL_rootCorootPowerLift n (projection_surjective σ') hn
          σ'.ker_projection_le_center (σ'.ker_projection_pow n hA) h0b x)
    rw [hcomm, hL] at h1
    change P (L x * L v * (L (x * v))⁻¹) = _
    rw [mul_comm x v, map_mul, map_mul, map_inv, ← inv_inv (B x v), map_inv (inl σ), ← h1]
    group
  have h0 (x y : Fˣ) : (rootCorootPowerDefect n (projection_surjective σ') hn
      σ'.ker_projection_le_center (σ'.ker_projection_pow n hA) h0b x y).val =
        inl σ' (B x y) := by
    apply CentralTwoCocycle.pullbackExtensionMap_injective σ toGL toGL_injective
    rw [pullbackExtensionMap_inl]
    exact hP0 x y
  exact rootCorootPowerDefect_eq_of_bilinear n (projection_surjective σ') hn
    σ'.ker_projection_le_center (σ'.ker_projection_pow n hA) (inl σ') σ'.inl_mem_center B h0b
    h0 hij x y

end Defects

section KPDefects

open CentralTwoCocycle (pullbackExtensionMap pullbackExtensionMap_inl)

variable {m : ℕ} {F A : Type u} [Field F] [CommGroup A]

/-- **The coroot defects of the Kazhdan–Patterson cover restricted to `SL_{m+1}`.** If the
Steinberg coefficient map sends the torus defects of the first simple root to `B`, then the
restriction of `steinbergKPCocycle` along `SL_{m+1}(F) ⊆ GL_{m+1}(F)` has coroot defect `B` at
every root. -/
theorem steinbergKPCocycle_pullback_rootCorootPowerDefect
    (hc : (typeASteinbergProjection (m + 1) F).ker ≤
      Subgroup.center (TypeASteinbergGroup (m + 1) F))
    (ρ : (typeASteinbergProjection (m + 1) F).ker →* A) (n : ℕ) (hn : (n : F) ≠ 0)
    (hA : ∀ a : A, a ^ n = 1) (H B : Fˣ →* Fˣ →* A) (c : ℤ)
    (hρ : ∀ x y, ρ (typeASteinbergDefect (TypeARoot.simple 0) x y) = B x y)
    {i j : Fin (m + 1)} (hij : i ≠ j) (x y : Fˣ) :
    let σ' := (steinbergKPCocycle (r := m + 1) hc ρ n hn hA H c).pullback toGL
    (rootCorootPowerDefect n (projection_surjective σ') hn σ'.ker_projection_le_center
      (σ'.ker_projection_pow n hA) hij x y).val = inl σ' (B x y) := by
  intro σ'
  let σP := steinbergPushoutCocycle (r := m + 1) (F := F) (A := A) hc ρ
  let emb := slCoordinateEmbedding (R := F) (Fin.castSuccEmb : Fin (m + 1) ↪ Fin (m + 1 + 1))
  let τ' := σP.pullback emb
  have hpull (g h : SpecialLinearGroup (Fin (m + 1)) F) :
      kpPullbackCocycle σP H c (toGL g, toGL h) = τ' (g, h) := by
    rw [kpPullbackCocycle, twistedPullbackCocycle, CentralTwoCocycle.pointwiseMul_apply,
      CentralTwoCocycle.pullback_apply, determinantTwist_apply, determinantEmbedding_toGL,
      determinantEmbedding_toGL]
    have hdet (k : SpecialLinearGroup (Fin (m + 1)) F) : GeneralLinear.determinant (toGL k) = 1 :=
      Matrix.SpecialLinearGroup.coeToGL_det k
    rw [hdet, hdet, map_one, one_zpow, mul_one]
    rfl
  let md := CentralTwoCocycle.mapDataPullback
    (steinbergKPCocycleMapData (r := m + 1) hc ρ n hn hA H c) toGL hpull
  let φ := md.toMonoidHom
  let α : TypeARoot (m + 1) := ⟨(i, j), hij⟩
  let β := typeARootCoordinate (Fin.castSuccEmb : Fin (m + 1) ↪ Fin (m + 1 + 1)) α
  let g := typeASteinbergCoverHom n (projection_surjective σ') hn σ'.ker_projection_le_center
    (σ'.ker_projection_pow n hA)
  have hg : (projection σ').comp g = typeASteinbergProjection m F :=
    typeASteinbergCoverHom_projection n (projection_surjective σ') hn σ'.ker_projection_le_center
      (σ'.ker_projection_pow n hA)
  let cP := coordinateSteinbergPullback (Fin.castSuccEmb : Fin (m + 1) ↪ Fin (m + 1 + 1)) σP n hn hA
  have hcP : (projection τ').comp cP = typeASteinbergProjection m F :=
    MonoidHom.ext fun k => coordinateSteinbergPullback_right _ σP n hn hA k
  have hφg : (projection τ').comp (φ.comp g) = typeASteinbergProjection m F := hg
  let d := rootCorootPowerDefect n (projection_surjective σ') hn σ'.ker_projection_le_center
    (σ'.ker_projection_pow n hA) hij x y
  have hd : g (typeASteinbergDefect α x y).val = d.val :=
    typeASteinberg_map_defect_eq_rootCoroot n (projection_surjective σ') hn
      σ'.ker_projection_le_center (σ'.ker_projection_pow n hA) g hg α x y
  have hφd : φ d.val = cP (typeASteinbergDefect α x y).val := by
    rw [← hd]
    exact (typeASteinberg_map_defect_eq_rootCoroot n (projection_surjective τ') hn
      τ'.ker_projection_le_center (τ'.ker_projection_pow n hA) (φ.comp g) hφg α x y).trans
      (typeASteinberg_map_defect_eq_rootCoroot n (projection_surjective τ') hn
        τ'.ker_projection_le_center (τ'.ker_projection_pow n hA) cP hcP α x y).symm
  have hP : (rootCorootPowerDefect n (projection_surjective σP) hn σP.ker_projection_le_center
      (σP.ker_projection_pow n hA) β.property x y).val = inl σP (B x y) := by
    rw [← typeASteinberg_map_defect_eq_rootCoroot n (projection_surjective σP) hn
      σP.ker_projection_le_center (σP.ker_projection_pow n hA) (steinbergPushoutHom hc ρ) rfl
      β x y, steinbergPushoutHom_kernel,
      steinbergDefectCoefficient_of_one hc ρ n hn hA B (TypeARoot.simple 0) hρ β x y]
  have key : pullbackExtensionMap σP emb (φ d.val) = inl σP (B x y) := by
    rw [hφd]
    exact (coordinateSteinbergHom_torusDefect _ σP n hn hA α x y).trans hP
  have hl := congrArg NormalizedTwoCocycle.Extension.left key
  have hr : d.val.right = 1 := MonoidHom.mem_ker.mp d.property
  change d.val.left * md.cochain d.val.right * 1 = B x y at hl
  rw [hr, md.cochain_one, mul_one, mul_one] at hl
  exact NormalizedTwoCocycle.Extension.ext hl hr

end KPDefects

/-! ### Recognizing the Kazhdan–Patterson cover of `GL_{m+1}` -/

section Recognition

open GroupExtensionPushout (Section)
open NormalizedTwoCocycle.Extension (sectionMap sectionMap_mul inl_injective inl_mul_sectionMap)

variable {m : ℕ} {F A : Type u} [Field F] [CommGroup A]

private theorem specialLinear_fin_one_eq_one (g : SpecialLinearGroup (Fin 1) F) : g = 1 := by
  ext i j
  obtain rfl := Subsingleton.elim i 0
  obtain rfl := Subsingleton.elim j 0
  have h := g.property
  rw [Matrix.det_fin_one] at h
  rw [Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_eq]
  exact h

private theorem specialLinear_eq_one_of_eq_zero (hm : m = 0)
    (g : SpecialLinearGroup (Fin (m + 1)) F) : g = 1 := by
  subst hm
  exact specialLinear_fin_one_eq_one g

/-- **Recognition of the Kazhdan–Patterson cover of `GL_{m+1}`.** Let `W` be a central extension
of `GL_{m+1}(F)` by `A` (an injective `ι : A → W` onto the kernel of a surjective
`q : W → GL_{m+1}(F)`, with central image), where `A` has exponent dividing `n` and `n` is
invertible in `F`. Let `H` be a skew-symmetric bimultiplicative pairing on `Fˣ` and let the
Steinberg coefficient map `ρ` send the torus defects of the simple roots to `H⁻¹`. Suppose

* the torus line `x ↦ diag(x, 1, …, 1)` lifts to `τ₁` with `τ₁(x) τ₁(y) = ι(H(x, y)^c) τ₁(xy)`;
* when `m > 0`, for some coordinate `b ≠ 0` the coroot points `diag(x, x⁻¹)` in the coordinates
  `0, b` lift to `ℓ(x)` with commutators `τ₁(v) ℓ(x) τ₁(v)⁻¹ ℓ(x)⁻¹ = ι(H(x, v))`.

Then `W` is isomorphic to the extension of `steinbergKPCocycle hc ρ n hn hA H c` by an
isomorphism that is the identity on `A` and lies over the identity of `GL_{m+1}(F)`. -/
theorem exists_mulEquiv_steinbergKPCocycle {W : Type w} [Group W]
    (ι : A →* W) (hι : Function.Injective ι) (q : W →* GeneralLinear (m + 1) F)
    (hq : Function.Surjective q) (hrange : ι.range = q.ker)
    (hcen : ∀ a, ι a ∈ Subgroup.center W)
    (hc : (typeASteinbergProjection (m + 1) F).ker ≤
      Subgroup.center (TypeASteinbergGroup (m + 1) F))
    (ρ : (typeASteinbergProjection (m + 1) F).ker →* A) (n : ℕ) (hn : (n : F) ≠ 0)
    (hA : ∀ a : A, a ^ n = 1) (H : Fˣ →* Fˣ →* A) (c : ℤ)
    (hρ : ∀ i x y, ρ (typeASteinbergDefect (TypeARoot.simple i) x y) = (H x y)⁻¹)
    (hskew : ∀ x y, H x y * H y x = 1)
    (τ₁ : Fˣ → W) (hτ₁ : ∀ x, q (τ₁ x) = firstTorusLine m x)
    (hτ₁mul : ∀ x y, τ₁ x * τ₁ y = ι (H x y ^ c) * τ₁ (x * y))
    (hcoroot : 0 < m → ∃ (b : Fin (m + 1)) (_ : (0 : Fin (m + 1)) ≠ b) (ℓ : Fˣ → W),
      (∀ x, q (ℓ x) = diagonalUnits (fun k => if k = 0 then x else if k = b then x⁻¹ else 1)) ∧
      ∀ v x, τ₁ v * ℓ x * (τ₁ v)⁻¹ * (ℓ x)⁻¹ = ι (H x v)) :
    ∃ Φ : W ≃* (steinbergKPCocycle (r := m + 1) hc ρ n hn hA H c).Extension,
      (∀ a, Φ (ι a) = inl _ a) ∧ ∀ w, projection _ (Φ w) = q w := by
  -- The cocycle coordinates of `W`.
  let eK : A ≃* q.ker := (MonoidHom.ofInjective hι).trans (MulEquiv.subgroupCongr hrange)
  have heK (a : A) : ((eK a : q.ker) : W) = ι a := rfl
  have hcW : q.ker ≤ Subgroup.center W := by
    rw [← hrange]
    rintro _ ⟨a, rfl⟩
    exact hcen a
  let sec := Section.ofSurjective hq
  let ρ₁ : q.ker →* A := eK.symm.toMonoidHom
  let σ₁ := sec.centralCocycle ρ₁ hcW
  let Φ₁ : W →* σ₁.Extension := sec.centralPushoutHom ρ₁ hcW
  have hΦ₁ι (a : A) : Φ₁ (ι a) = inl σ₁ a := by
    rw [← heK]
    exact (sec.centralPushoutHom_kernel ρ₁ hcW (eK a)).trans
      (congrArg (inl σ₁) (eK.symm_apply_apply a))
  have hΦ₁bij : Function.Bijective Φ₁ := by
    constructor
    · rw [injective_iff_map_eq_one]
      intro w hw
      have hwk : w ∈ q.ker := by
        rw [MonoidHom.mem_ker]
        exact congrArg NormalizedTwoCocycle.Extension.right hw
      have h1 := sec.centralPushoutHom_kernel ρ₁ hcW ⟨w, hwk⟩
      change Φ₁ w = _ at h1
      rw [hw] at h1
      have h2 : ρ₁ ⟨w, hwk⟩ = 1 := inl_injective σ₁ (h1.symm.trans (map_one (inl σ₁)).symm)
      have h3 : (⟨w, hwk⟩ : q.ker) = 1 := eK.symm.injective (by rw [map_one]; exact h2)
      exact congrArg Subtype.val h3
    · intro z
      refine ⟨(eK z.left : W) * sec z.right, ?_⟩
      rw [map_mul, heK, hΦ₁ι, sec.centralPushoutHom_section ρ₁ hcW]
      exact inl_mul_sectionMap σ₁ z
  -- The ratio with the Kazhdan–Patterson cocycle.
  let σ₂ := steinbergKPCocycle (r := m + 1) hc ρ n hn hA H c
  let R := CentralTwoCocycle.comparisonRatio σ₁ σ₂
  have hs : ∀ i x y, ρ (typeASteinbergDefect (TypeARoot.simple i) x y) = H⁻¹ x y := hρ
  have hskew' : ∀ x y, H⁻¹ x y * H⁻¹ y x = 1 := by
    intro x y
    change (H x y)⁻¹ * (H y x)⁻¹ = 1
    rw [← mul_inv, hskew, inv_one]
  have hline (x y : Fˣ) : σ₂ (firstTorusLine m x, firstTorusLine m y) = H x y ^ c := by
    show steinbergKPCocycle (r := m + 1) hc ρ n hn hA H c
      (firstTorusLine m x, firstTorusLine m y) = H x y ^ c
    rw [firstTorusLine_apply, firstTorusLine_apply,
      steinbergKPCocycle_diagonal hc ρ n hn hA H c hs hskew', torusPairing_apply,
      Fintype.prod_pi_mulSingle', Fintype.prod_pi_mulSingle', Finset.prod_eq_one, one_mul]
    intro ij hij
    have hlt := (Finset.mem_filter.mp hij).2
    have h2 : ij.2 ≠ 0 := by
      intro h
      rw [h] at hlt
      exact Fin.not_lt_zero _ hlt
    rw [Pi.mulSingle_eq_of_ne h2, map_one]
  -- The torus line of the ratio.
  let τ : Fˣ →* R.Extension := MonoidHom.mk'
    (fun x => CentralTwoCocycle.comparisonRatioPoint σ₁ σ₂ (Φ₁ (τ₁ x))
      (sectionMap σ₂ (firstTorusLine m x))) (fun x y => by
        rw [CentralTwoCocycle.comparisonRatioPoint_mul σ₁ σ₂ (hτ₁ x) (hτ₁ y), ← map_mul Φ₁,
          hτ₁mul, sectionMap_mul, hline, map_mul Φ₁, hΦ₁ι, ← map_mul (firstTorusLine m),
          CentralTwoCocycle.comparisonRatioPoint_inl_mul])
  have hτ : ∀ x, (τ x).right = firstTorusLine m x := hτ₁
  -- The splitting of the ratio over `SL_{m+1}`.
  have hσS : ∃ σS : SpecialLinearGroup (Fin (m + 1)) F →* R.Extension,
      ∀ g, (σS g).right = toGL g := by
    rcases Nat.eq_zero_or_pos m with hm | hm
    · refine ⟨1, fun g => ?_⟩
      rw [specialLinear_eq_one_of_eq_zero hm g, map_one, map_one]
      rfl
    · obtain ⟨b, h0b, ℓ, hℓ, hcomm⟩ := hcoroot hm
      let σ₁' := σ₁.pullback toGL
      let σ₂' := σ₂.pullback toGL
      have hcomm' (v x : Fˣ) : Φ₁ (τ₁ v) * Φ₁ (ℓ x) * (Φ₁ (τ₁ v))⁻¹ * (Φ₁ (ℓ x))⁻¹ =
          inl σ₁ (H⁻¹ x v)⁻¹ := by
        rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul, hcomm, hΦ₁ι]
        change inl σ₁ (H x v) = inl σ₁ ((H x v)⁻¹)⁻¹
        rw [inv_inv]
      obtain ⟨s, hs'⟩ := exists_splitSLOfTrivialDefects
        (CentralTwoCocycle.comparisonRatio σ₁' σ₂') hn hA
        (fun hij x y => comparisonRatio_rootCorootPowerDefect_of_eq hn hA σ₁' σ₂' H⁻¹
          (fun hij x y => pullback_rootCorootPowerDefect_of_commutator hn hA σ₁ H⁻¹ h0b
            (fun v => Φ₁ (τ₁ v)) (fun x => Φ₁ (ℓ x)) hτ₁ hℓ hcomm' hij x y)
          (fun hij x y => steinbergKPCocycle_pullback_rootCorootPowerDefect hc ρ n hn hA H H⁻¹ c
            (hs 0) hij x y) hij x y) hm
      refine ⟨(CentralTwoCocycle.mapDataOfEq (σ := CentralTwoCocycle.comparisonRatio σ₁' σ₂')
        (τ := R) toGL (fun _ _ => rfl)).toMonoidHom.comp s, fun g => ?_⟩
      exact congrArg toGL (hs' g)
  obtain ⟨σS, hσS⟩ := hσS
  -- The assembled section and the resulting comparison.
  let md := CentralTwoCocycle.comparisonMapDataOfRatioSection σ₁ σ₂
    (assembledSection hn hA R σS hσS τ hτ) (projection_assembledSection hn hA R σS hσS τ hτ)
  refine ⟨(MulEquiv.ofBijective Φ₁ hΦ₁bij).trans
    (md.toMulEquiv Function.bijective_id Function.bijective_id), fun a => ?_, fun w => rfl⟩
  change md.toMonoidHom (Φ₁ (ι a)) = _
  rw [hΦ₁ι, NormalizedTwoCocycle.MapData.toMonoidHom_inl]
  rfl

end Recognition

end Langlands.KazhdanPatterson
