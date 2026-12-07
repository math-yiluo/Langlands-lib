import Langlands.Representation.NormalizedIntertwining.Archimedean.Basic
import Langlands.Group.GL.UpperUnipotentUnitPowers

/-!
# Derivatives of principal-series functions on the maximal compact subgroup

For `F` with `RCLike F` and a function `h` of the smooth principal series
`principalSeries F N χ`, every iterated right derivative `R(X_1) ⋯ R(X_l) h` along real matrix
directions is bounded on `K = unitaryCompact F N` by a constant times the supremum on `K` of
finitely many iterated right derivatives along skew-Hermitian directions, with constant and
words independent of `h`. See the paired Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean.CompactWords

open Langlands.Archimedean Langlands.GeneralLinear Matrix
open Langlands.Group.MatrixPolarCompact

variable {F : Type} [RCLike F] {N : ℕ}

local notation "M" => Matrix (Fin N) (Fin N) F
local notation "G" => Langlands.GeneralLinear N F

/-! ### Splitting a matrix into upper triangular and skew-Hermitian parts -/

/-- The strictly lower triangular part of a matrix. -/
def lowerPart : M →ₗ[ℝ] M where
  toFun Z := Matrix.of fun i j => if j < i then Z i j else 0
  map_add' Z W := by
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply]
    split_ifs <;> simp
  map_smul' c Z := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

theorem lowerPart_apply (Z : M) (i j : Fin N) :
    lowerPart Z i j = if j < i then Z i j else 0 := rfl

/-- The skew-Hermitian part `L - Lᴴ` of `Z`, for `L` the strictly lower triangular part. -/
def skewPart (Z : M) : M := lowerPart Z - (lowerPart Z)ᴴ

/-- The upper triangular part `Z - skewPart Z`. -/
def upperPart (Z : M) : M := Z - skewPart Z

theorem upperPart_add_skewPart (Z : M) : upperPart Z + skewPart Z = Z := sub_add_cancel Z _

theorem skewPart_conjTranspose (Z : M) : (skewPart Z)ᴴ = -skewPart Z := by
  simp only [skewPart, conjTranspose_sub, conjTranspose_conjTranspose, neg_sub]

theorem upperPart_apply_of_lt (Z : M) {i j : Fin N} (h : j < i) : upperPart Z i j = 0 := by
  simp only [upperPart, skewPart, Matrix.sub_apply, conjTranspose_apply, lowerPart_apply]
  simp [h, not_lt_of_gt h]

theorem continuous_skewPart : Continuous (skewPart (F := F) (N := N)) := by
  have hL : Continuous (lowerPart (F := F) (N := N)) :=
    LinearMap.continuous_of_finiteDimensional _
  exact hL.sub hL.matrix_conjTranspose

theorem continuous_upperPart : Continuous (upperPart (F := F) (N := N)) :=
  continuous_id.sub continuous_skewPart

/-! ### The compact directions -/

variable (F N) in
/-- The real subspace of skew-Hermitian matrices, the Lie algebra of `K`. -/
def compactSubmodule : Submodule ℝ M where
  carrier := {S | Sᴴ = -S}
  add_mem' {S T} hS hT := by
    change (S + T)ᴴ = -(S + T)
    rw [conjTranspose_add, hS, hT, neg_add]
  zero_mem' := by
    change (0 : M)ᴴ = -0
    simp
  smul_mem' c S hS := by
    change (c • S)ᴴ = -(c • S)
    rw [conjTranspose_smul, hS, star_trivial, smul_neg]

variable (F N) in
/-- A basis of the skew-Hermitian matrices over `ℝ`. -/
def compactBasis : Module.Basis (Fin (Module.finrank ℝ (compactSubmodule F N))) ℝ
    (compactSubmodule F N) :=
  Module.finBasis ℝ _

variable (F N) in
/-- The basis directions of the skew-Hermitian matrices. -/
def compactDirection (a : Fin (Module.finrank ℝ (compactSubmodule F N))) : M :=
  (compactBasis F N a : M)

theorem compactDirection_conjTranspose (a : Fin (Module.finrank ℝ (compactSubmodule F N))) :
    (compactDirection F N a)ᴴ = -compactDirection F N a :=
  (compactBasis F N a).2

theorem isCompact_unitaryCompact : IsCompact (unitaryCompact F N : Set G) := by
  have h := isCompact_unitarySubgroup (MonoidHom.id G) Topology.IsClosedEmbedding.id
  convert h using 1
  ext g
  exact (mem_unitarySubgroup (MonoidHom.id G) g).symm

/-! ### Left equivariance under upper triangular directions -/

/-- Near `t = 0`, left multiplication by `1 + t U` for an upper triangular `U` multiplies every
principal-series function by the same scalar. -/
theorem exists_left_upper (χ : ℕ → Fˣ → ℂ) (U : M) (hU : ∀ i j : Fin N, j < i → U i j = 0) :
    ∃ c : ℝ → ℂ, ∀ᶠ t in nhds (0 : ℝ), ∀ h ∈ principalSeries F N χ, ∀ g : G,
      unitsExtension h ((1 + t • U) * (g : M)) = c t * h g := by
  classical
  have hev : ∀ᶠ t : ℝ in nhds (0 : ℝ), ∀ i, (1 : F) + ((t : ℝ) : F) * U i i ≠ 0 := by
    rw [Filter.eventually_all]
    intro i
    have hc : Continuous fun t : ℝ => (1 : F) + (t : F) * U i i :=
      continuous_const.add (RCLike.continuous_ofReal.mul continuous_const)
    have h0 : (1 : F) + ((0 : ℝ) : F) * U i i = 1 := by simp
    have := hc.tendsto 0
    rw [h0] at this
    exact this.eventually_ne one_ne_zero
  refine ⟨fun t => principalSeriesCharacter F N χ fun i =>
    if hi : (1 : F) + (t : F) * U i i ≠ 0 then Units.mk0 _ hi else 1, ?_⟩
  filter_upwards [hev] with t ht h hh g
  let a : Fin N → Fˣ := fun i => Units.mk0 _ (ht i)
  let d : Fin N → F := fun i => ((1 : F) + (t : F) * U i i)⁻¹
  let X : M := diagonal d * (1 + t • U) - 1
  have hX : UpperUnipotentFactorization.StrictUpper X := by
    intro i j hij
    rcases eq_or_lt_of_le (not_lt.mp hij) with rfl | hji
    · simp only [X, d, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.add_apply,
        Matrix.one_apply_eq, Matrix.smul_apply, RCLike.real_smul_eq_coe_mul]
      rw [inv_mul_cancel₀ (ht j), sub_self]
    · simp only [X, d, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.add_apply,
        Matrix.one_apply_ne (ne_of_gt hji), Matrix.smul_apply, hU i j hji, smul_zero, add_zero,
        mul_zero, sub_zero]
  have had : diagonal (fun i => ((a i : Fˣ) : F)) * diagonal d = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (ht i)
  have hmat : (1 + t • U) * (g : M) =
      ((Iwasawa.diagonalUnits a * (upperUnipotentOfStrict X hX : G) * g : G) : M) := by
    rw [Units.val_mul, Units.val_mul, Iwasawa.diagonalUnits_val]
    change (1 + t • U) * (g : M) =
      diagonal (fun i => ((a i : Fˣ) : F)) * (upperUnipotentOfStrict X hX).val.val * (g : M)
    rw [upperUnipotentOfStrict_val]
    have h1 : (1 : M) + X = diagonal d * (1 + t • U) := by
      simp only [X, add_sub_cancel]
    rw [h1, ← mul_assoc, had, one_mul]
  rw [hmat, unitsExtension_val, hh.2 a _ g]
  congr 2
  funext i
  simp [a, ht i]

/-- Left derivatives along upper triangular directions: for principal-series functions `h` and
`h₀`, `Dh̃(g)[U g] · h₀(g₀) = h(g) · Dh̃₀(g₀)[U g₀]`. -/
theorem fderiv_upper_mul (χ : ℕ → Fˣ → ℂ) (U : M) (hU : ∀ i j : Fin N, j < i → U i j = 0)
    {h h₀ : G → ℂ} (hh : h ∈ principalSeries F N χ) (hh₀ : h₀ ∈ principalSeries F N χ)
    (g g₀ : G) :
    fderiv ℝ (unitsExtension h) (g : M) (U * g) * h₀ g₀ =
      h g * fderiv ℝ (unitsExtension h₀) (g₀ : M) (U * g₀) := by
  obtain ⟨c, hc⟩ := exists_left_upper χ U hU
  have hcomp : ∀ {f : G → ℂ}, f ∈ principalSeries F N χ → ∀ p : G,
      HasDerivAt (fun t : ℝ => unitsExtension f ((1 + t • U) * (p : M)))
        (fderiv ℝ (unitsExtension f) (p : M) (U * p)) 0 := by
    intro f hf p
    have hd := (differentiableAt_unitsExtension hf.1 (Units.isUnit p)).hasFDerivAt
    have hcurve : HasDerivAt (fun t : ℝ => (1 + t • U) * (p : M)) (U * p) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => (1 : M) + t • U) U 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const U).const_add (1 : M)
      simpa using h1.mul_const (p : M)
    exact hd.comp_hasDerivAt_of_eq (0 : ℝ) hcurve (by simp)
  have H1 := ((hcomp hh g).mul_const (h₀ g₀)).sub ((hcomp hh₀ g₀).const_mul (h g))
  have H2 : HasDerivAt (fun t : ℝ => unitsExtension h ((1 + t • U) * (g : M)) * h₀ g₀ -
      h g * unitsExtension h₀ ((1 + t • U) * (g₀ : M))) 0 0 := by
    apply (hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq
    filter_upwards [hc] with t ht
    rw [ht h hh g, ht h₀ hh₀ g₀]
    ring
  exact sub_eq_zero.mp (H1.unique H2)

/-! ### First derivatives on `K` -/

/-- A right derivative of a principal-series function at a point of `K` is bounded by the value
and the right derivatives along the compact basis directions. -/
theorem exists_first_order_bound (χ : ℕ → Fˣ → ℂ) (X : M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ principalSeries F N χ, ∀ k ∈ unitaryCompact F N,
      ‖rightDerivative (matrixModel F N) X h k‖ ≤
        C * (‖h k‖ + ∑ a, ‖rightDerivative (matrixModel F N) (compactDirection F N a) h k‖) := by
  classical
  by_cases hex : ∃ h₀ ∈ principalSeries F N χ, ∃ g₀ : G, h₀ g₀ ≠ 0
  · obtain ⟨h₀, hh₀, g₀, hg₀⟩ := hex
    let cU : M → ℂ := fun U => fderiv ℝ (unitsExtension h₀) (g₀ : M) (U * g₀) / h₀ g₀
    let Zf : G → M := fun g => (g : M) * X * (g : M)ᴴ
    let Wf : G → M := fun g => (g : M)ᴴ * skewPart (Zf g) * (g : M)
    have hW : ∀ g, Wf g ∈ compactSubmodule F N := by
      intro g
      change (Wf g)ᴴ = -Wf g
      simp only [Wf, conjTranspose_mul, conjTranspose_conjTranspose, skewPart_conjTranspose,
        Matrix.mul_neg, Matrix.neg_mul, mul_assoc]
    let coord : Fin (Module.finrank ℝ (compactSubmodule F N)) → G → ℝ :=
      fun a g => (compactBasis F N).coord a ⟨Wf g, hW g⟩
    have hval : Continuous fun g : G => (g : M) := Units.continuous_val
    have hZ : Continuous Zf := (hval.mul continuous_const).mul hval.matrix_conjTranspose
    have hWc : Continuous Wf :=
      (hval.matrix_conjTranspose.mul (continuous_skewPart.comp hZ)).mul hval
    have hcoord : ∀ a, Continuous (coord a) := fun a =>
      (LinearMap.continuous_of_finiteDimensional ((compactBasis F N).coord a)).comp
        (hWc.subtype_mk hW)
    have hcU : Continuous cU :=
      ((fderiv ℝ (unitsExtension h₀) (g₀ : M)).continuous.comp
        (continuous_id.mul continuous_const)).div_const _
    let q : G → ℝ := fun g => ‖cU (upperPart (Zf g))‖ + ∑ a, |coord a g|
    have hq : Continuous q :=
      (hcU.comp (continuous_upperPart.comp hZ)).norm.add
        (continuous_finsetSum _ fun a _ => (hcoord a).abs)
    obtain ⟨C₀, hC₀⟩ := isCompact_unitaryCompact.exists_bound_of_continuousOn hq.continuousOn
    refine ⟨max C₀ 0, le_max_right _ _, fun h hh k hk => ?_⟩
    have hqk : q k ≤ max C₀ 0 := (le_abs_self _).trans ((hC₀ k hk).trans (le_max_left _ _))
    have hku : (k : M) * (k : M)ᴴ = 1 := by
      rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff.mp hk
    have hku' : (k : M)ᴴ * (k : M) = 1 := by
      rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff'.mp hk
    have hsplit : (k : M) * X = upperPart (Zf k) * k + k * Wf k := by
      have h1 : (k : M) * Wf k = skewPart (Zf k) * k := by
        simp only [Wf, ← mul_assoc, hku, one_mul]
      rw [h1, ← add_mul, upperPart_add_skewPart]
      simp only [Zf, mul_assoc, hku', mul_one]
    have hup : fderiv ℝ (unitsExtension h) (k : M) (upperPart (Zf k) * k) =
        h k * cU (upperPart (Zf k)) := by
      have := fderiv_upper_mul χ (upperPart (Zf k)) (fun i j hij => upperPart_apply_of_lt (Zf k) hij)
        hh hh₀ k g₀
      simp only [cU, mul_div_assoc']
      rw [eq_div_iff hg₀, this]
    have hskew : fderiv ℝ (unitsExtension h) (k : M) (k * Wf k) =
        ∑ a, (coord a k : ℂ) * rightDerivative (matrixModel F N) (compactDirection F N a) h k := by
      rw [← rightDerivative_eq_fderiv hh.1 (Wf k) k]
      have hsum : Wf k = ∑ a, coord a k • compactDirection F N a := by
        have := congrArg Subtype.val ((compactBasis F N).sum_repr ⟨Wf k, hW k⟩)
        rw [Submodule.coe_sum] at this
        calc Wf k = ((⟨Wf k, hW k⟩ : compactSubmodule F N) : M) := rfl
          _ = _ := this.symm
          _ = _ := by
            simp only [Submodule.coe_smul, coord, compactDirection, Module.Basis.coord_apply]
      rw [hsum, rightDerivative_sum_smul]
      simp only [Finset.sum_apply, Pi.smul_apply, Complex.real_smul]
    rw [rightDerivative_eq_fderiv hh.1, hsplit, map_add, hup, hskew]
    have hc1 : ‖cU (upperPart (Zf k))‖ ≤ max C₀ 0 :=
      (le_add_of_nonneg_right (Finset.sum_nonneg fun a _ => abs_nonneg _)).trans hqk
    have hc2 : ∀ a, |coord a k| ≤ max C₀ 0 := fun a =>
      ((Finset.single_le_sum (fun b _ => abs_nonneg (coord b k)) (Finset.mem_univ a)).trans
        (le_add_of_nonneg_left (norm_nonneg _))).trans hqk
    calc ‖h k * cU (upperPart (Zf k)) + ∑ a, (coord a k : ℂ) *
          rightDerivative (matrixModel F N) (compactDirection F N a) h k‖
        ≤ ‖h k‖ * ‖cU (upperPart (Zf k))‖ + ∑ a, |coord a k| *
          ‖rightDerivative (matrixModel F N) (compactDirection F N a) h k‖ := by
          refine (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ‖h k‖ * max C₀ 0 + ∑ a, max C₀ 0 *
          ‖rightDerivative (matrixModel F N) (compactDirection F N a) h k‖ := by
          refine add_le_add (mul_le_mul_of_nonneg_left hc1 (norm_nonneg _))
            (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hc2 a) (norm_nonneg _))
      _ = max C₀ 0 * (‖h k‖ + ∑ a,
          ‖rightDerivative (matrixModel F N) (compactDirection F N a) h k‖) := by
          rw [mul_add, Finset.mul_sum, mul_comm]
  · push Not at hex
    refine ⟨0, le_rfl, fun h hh k _ => ?_⟩
    rw [hex _ (rightDerivative_mem_principalSeries χ hh X) k, norm_zero, zero_mul]

/-! ### Commuting a direction past a word -/

theorem iteratedRightDerivative_cons (X : M) (Xs : List M) (f : G → ℂ) :
    iteratedRightDerivative F (X :: Xs) f =
      rightDerivative (matrixModel F N) X (iteratedRightDerivative F Xs f) := rfl

theorem iteratedRightDerivative_append_singleton (Xs : List M) (Y : M) (f : G → ℂ) :
    iteratedRightDerivative F (Xs ++ [Y]) f =
      iteratedRightDerivative F Xs (rightDerivative (matrixModel F N) Y f) := by
  simp only [iteratedRightDerivative, List.foldr_append, List.foldr_cons, List.foldr_nil]

theorem rightDerivative_zero_fun (X : M) :
    rightDerivative (matrixModel F N) X (0 : G → ℂ) = 0 := by
  have h := rightDerivative_smul (contMDiff_const (c := (0 : ℂ))) (0 : ℂ) X
  simpa using h

theorem contMDiff_finsetSum_fun {ι : Type*} (s : Finset ι) (f : ι → G → ℂ)
    (hf : ∀ i, ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ (f i)) :
    ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ (∑ i ∈ s, f i) := by
  have := _root_.contMDiff_finsetSum (fun i (_ : i ∈ s) => hf i)
  convert this using 1
  funext g
  simp [Finset.sum_apply]

theorem rightDerivative_finsetSum {ι : Type*} (s : Finset ι) (f : ι → G → ℂ)
    (hf : ∀ i, ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ (f i)) (X : M) :
    rightDerivative (matrixModel F N) X (∑ i ∈ s, f i) =
      ∑ i ∈ s, rightDerivative (matrixModel F N) X (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using rightDerivative_zero_fun X
  | insert a s ha ih =>
    have hs : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ (∑ i ∈ s, f i) := contMDiff_finsetSum_fun s f hf
    rw [Finset.sum_insert ha, Finset.sum_insert ha, rightDerivative_add (hf a) hs X, ih]

/-- `R(Y) R(X_1) ⋯ R(X_m) f = R(X_1) ⋯ R(X_m) R(Y) f + ∑_i R(X_1) ⋯ R([Y, X_i]) ⋯ R(X_m) f`. -/
theorem iteratedRightDerivative_cons_eq {f : G → ℂ}
    (hf : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f) (Y : M) :
    ∀ Xs : List M, iteratedRightDerivative F (Y :: Xs) f =
      iteratedRightDerivative F Xs (rightDerivative (matrixModel F N) Y f) +
        ∑ i : Fin Xs.length,
          iteratedRightDerivative F (Xs.set i (Y * Xs.get i - Xs.get i * Y)) f
  | [] => by simp [iteratedRightDerivative]
  | X :: Xs => by
    have hg := contMDiff_iteratedRightDerivative hf Xs
    have ih := iteratedRightDerivative_cons_eq hf Y Xs
    have hcomm := rightDerivative_commutator hg Y X
    rw [sub_eq_iff_eq_add] at hcomm
    show rightDerivative (matrixModel F N) Y
        (rightDerivative (matrixModel F N) X (iteratedRightDerivative F Xs f)) = _
    rw [hcomm, show rightDerivative (matrixModel F N) Y (iteratedRightDerivative F Xs f) =
      iteratedRightDerivative F (Y :: Xs) f from rfl, ih, rightDerivative_add
        (contMDiff_iteratedRightDerivative (contMDiff_rightDerivative hf Y) Xs)
        (contMDiff_finsetSum_fun _ _ fun i => contMDiff_iteratedRightDerivative hf _) X,
      rightDerivative_finsetSum _ _ (fun i => contMDiff_iteratedRightDerivative hf _) X]
    change _ = _ + ∑ i : Fin (Xs.length + 1), _
    rw [Fin.sum_univ_succ]
    simp only [List.length_cons, Fin.val_zero, List.set_cons_zero, List.get_eq_getElem,
      Fin.val_succ, List.set_cons_succ, List.getElem_cons_zero, List.getElem_cons_succ,
      iteratedRightDerivative_cons]
    abel

/-! ### Words -/

theorem iteratedRightDerivative_mem_principalSeries {χ : ℕ → Fˣ → ℂ} {h : G → ℂ}
    (hh : h ∈ principalSeries F N χ) :
    ∀ Xs : List M, iteratedRightDerivative F Xs h ∈ principalSeries F N χ
  | [] => hh
  | X :: Xs => rightDerivative_mem_principalSeries χ
      (iteratedRightDerivative_mem_principalSeries hh Xs) X

/-- For every word of real matrix directions there are finitely many words of skew-Hermitian
directions, including the empty word, and a constant bounding the word derivative of every
principal-series function on `K` by the supremum on `K` of those compact word derivatives. -/
theorem exists_compactWordBound (χ : ℕ → Fˣ → ℂ) (Xs : List M) :
    ∃ (S : Finset (List M)) (C : ℝ), [] ∈ S ∧ 0 ≤ C ∧ (∀ D ∈ S, ∀ X ∈ D, Xᴴ = -X) ∧
      ∀ h ∈ principalSeries F N χ, ∀ B : ℝ,
        (∀ D ∈ S, ∀ k ∈ unitaryCompact F N, ‖iteratedRightDerivative F D h k‖ ≤ B) →
          ∀ k ∈ unitaryCompact F N, ‖iteratedRightDerivative F Xs h k‖ ≤ C * B := by
  classical
  suffices H : ∀ n : ℕ, ∀ Xs : List M, Xs.length ≤ n →
      ∃ (S : Finset (List M)) (C : ℝ), [] ∈ S ∧ 0 ≤ C ∧ (∀ D ∈ S, ∀ X ∈ D, Xᴴ = -X) ∧
        ∀ h ∈ principalSeries F N χ, ∀ B : ℝ,
          (∀ D ∈ S, ∀ k ∈ unitaryCompact F N, ‖iteratedRightDerivative F D h k‖ ≤ B) →
            ∀ k ∈ unitaryCompact F N, ‖iteratedRightDerivative F Xs h k‖ ≤ C * B from
    H _ Xs le_rfl
  have hnil : ∃ (S : Finset (List M)) (C : ℝ), [] ∈ S ∧ 0 ≤ C ∧
      (∀ D ∈ S, ∀ X ∈ D, Xᴴ = -X) ∧
      ∀ h ∈ principalSeries F N χ, ∀ B : ℝ,
        (∀ D ∈ S, ∀ k ∈ unitaryCompact F N, ‖iteratedRightDerivative F D h k‖ ≤ B) →
          ∀ k ∈ unitaryCompact F N, ‖iteratedRightDerivative F [] h k‖ ≤ C * B := by
    refine ⟨{[]}, 1, Finset.mem_singleton_self _, zero_le_one, ?_, ?_⟩
    · intro D hD X hX
      rw [Finset.mem_singleton] at hD
      subst hD
      simp at hX
    · intro h _ B hB k hk
      rw [one_mul]
      exact hB [] (Finset.mem_singleton_self _) k hk
  intro n
  induction n with
  | zero =>
    intro Xs hXs
    rw [Nat.le_zero, List.length_eq_zero_iff] at hXs
    subst hXs
    exact hnil
  | succ n ih =>
    intro Xs hXs
    rcases Xs with _ | ⟨X, Xs⟩
    · exact hnil
    · have hlen : Xs.length ≤ n := Nat.le_of_succ_le_succ hXs
      obtain ⟨S₀, C₀, hS₀nil, hC₀, hS₀, hb₀⟩ := ih Xs hlen
      have hset : ∀ (a : Fin (Module.finrank ℝ (compactSubmodule F N))) (i : Fin Xs.length),
          (Xs.set i (compactDirection F N a * Xs.get i - Xs.get i * compactDirection F N a)).length
            ≤ n := fun a i => by rw [List.length_set]; exact hlen
      choose S₁ C₁ hS₁nil hC₁ hS₁ hb₁ using fun a i => ih _ (hset a i)
      obtain ⟨C₂, hC₂, hfirst⟩ := exists_first_order_bound χ X
      let S : Finset (List M) := S₀ ∪ Finset.univ.biUnion (fun a =>
        S₀.image (fun D => D ++ [compactDirection F N a])) ∪
          Finset.univ.biUnion (fun a => Finset.univ.biUnion (fun i => S₁ a i))
      refine ⟨S, C₂ * (C₀ + ∑ a, (C₀ + ∑ i, C₁ a i)),
        Finset.mem_union_left _ (Finset.mem_union_left _ hS₀nil), ?_, ?_, ?_⟩
      · exact mul_nonneg hC₂ (add_nonneg hC₀ (Finset.sum_nonneg fun a _ =>
          add_nonneg hC₀ (Finset.sum_nonneg fun i _ => hC₁ a i)))
      · intro D hD Y hY
        simp only [S, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_image] at hD
        rcases hD with (hD | ⟨a, D', hD', rfl⟩) | ⟨a, i, hD⟩
        · exact hS₀ D hD Y hY
        · rw [List.mem_append, List.mem_singleton] at hY
          rcases hY with hY | rfl
          · exact hS₀ D' hD' Y hY
          · exact compactDirection_conjTranspose a
        · exact hS₁ a i D hD Y hY
      · intro h hh B hB k hk
        have hB₀ : ∀ D ∈ S₀, ∀ k ∈ unitaryCompact F N,
            ‖iteratedRightDerivative F D h k‖ ≤ B := fun D hD =>
          hB D (Finset.mem_union_left _ (Finset.mem_union_left _ hD))
        have hBa : ∀ a, ∀ D ∈ S₀, ∀ k ∈ unitaryCompact F N,
            ‖iteratedRightDerivative F D
              (rightDerivative (matrixModel F N) (compactDirection F N a) h) k‖ ≤ B := by
          intro a D hD k hk
          rw [← iteratedRightDerivative_append_singleton]
          refine hB _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_)) k hk
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨a, D, hD, rfl⟩
        have hBi : ∀ a i, ∀ D ∈ S₁ a i, ∀ k ∈ unitaryCompact F N,
            ‖iteratedRightDerivative F D h k‖ ≤ B := by
          intro a i D hD k hk
          refine hB _ (Finset.mem_union_right _ ?_) k hk
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
          exact ⟨a, i, hD⟩
        have hmem := iteratedRightDerivative_mem_principalSeries hh Xs
        have hterm : ∀ a, ‖rightDerivative (matrixModel F N) (compactDirection F N a)
            (iteratedRightDerivative F Xs h) k‖ ≤ (C₀ + ∑ i, C₁ a i) * B := by
          intro a
          rw [← iteratedRightDerivative_cons, iteratedRightDerivative_cons_eq hh.1, Pi.add_apply,
            Finset.sum_apply, add_mul, Finset.sum_mul]
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · exact hb₀ _ (rightDerivative_mem_principalSeries χ hh _) B (hBa a) k hk
          · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            exact hb₁ a i h hh B (hBi a i) k hk
        rw [iteratedRightDerivative_cons]
        refine (hfirst _ hmem k hk).trans ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hC₂
        rw [add_mul, Finset.sum_mul]
        exact add_le_add (hb₀ h hh B hB₀ k hk) (Finset.sum_le_sum fun a _ => hterm a)

/-- A finite set of words admits a common finite set of compact words, containing the empty
word, and a common constant. -/
theorem exists_compactWordBound_finset (χ : ℕ → Fˣ → ℂ) (W : Finset (List M)) :
    ∃ (S : Finset (List M)) (C : ℝ), [] ∈ S ∧ 0 ≤ C ∧ (∀ D ∈ S, ∀ X ∈ D, Xᴴ = -X) ∧
      ∀ h ∈ principalSeries F N χ, ∀ B : ℝ,
        (∀ D ∈ S, ∀ k ∈ unitaryCompact F N, ‖iteratedRightDerivative F D h k‖ ≤ B) →
          ∀ Xs ∈ W, ∀ k ∈ unitaryCompact F N, ‖iteratedRightDerivative F Xs h k‖ ≤ C * B := by
  classical
  choose S C hnil hC hS hb using fun Xs : List M => exists_compactWordBound (F := F) (N := N) χ Xs
  refine ⟨insert [] (W.biUnion S), ∑ Xs ∈ W, C Xs, Finset.mem_insert_self _ _,
    Finset.sum_nonneg fun Xs _ => hC Xs, ?_, ?_⟩
  · intro D hD X hX
    rcases Finset.mem_insert.mp hD with rfl | hD
    · simp at hX
    · obtain ⟨Xs, -, hD⟩ := Finset.mem_biUnion.mp hD
      exact hS Xs D hD X hX
  · intro h hh B hB Xs hXs k hk
    have hB0 : 0 ≤ B :=
      (norm_nonneg _).trans (hB [] (Finset.mem_insert_self _ _) 1 (one_mem _))
    refine (hb Xs h hh B (fun D hD => hB D (Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨Xs, hXs, hD⟩))) k hk).trans ?_
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := C) (fun Xs _ => hC Xs) hXs) hB0

end Langlands.NormalizedIntertwining.Archimedean.CompactWords
