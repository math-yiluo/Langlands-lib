import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviCurve
import Langlands.Representation.NormalizedIntertwining.Archimedean.TransferCombinatorics
import Langlands.Representation.NormalizedIntertwining.WeylRepresentativeGeometry
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Conjugating the coordinates of `N_σ` by the compact block Levi

For `F = ℝ` or `ℂ` and a permutation `τ` of the coordinates, conjugation by a unitary matrix that
keeps the matrices supported on the inversion roots of `τ` acts on the coordinates of
`U ∩ τ U⁻ τ⁻¹` by a linear map preserving the sum of the squared absolute values of the
coordinates; hence it preserves every additive Haar measure. For a block shape `B` and a
permutation `σ` of its blocks this applies to the compact block Levi of `σB`, and the Weyl
representative `w_σ` conjugates the compact block Levi of `B` onto it. The outcome is the change
of variables `∫ φ(y w⁻¹ n(x) h) dx = ∫ φ(w⁻¹ n(x) (w y w⁻¹) h) dx` for `y ∈ K_M`. See the paired
Markdown.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.GeneralLinear.BlockShape Langlands.Geometric Langlands.Archimedean
  MeasureTheory

variable {F : Type} [RCLike F] {r : ℕ}

/-! ### Unitary invariance of the sum of squared entries -/

/-- The sum `∑_{p,q} ‖X_{pq}‖²` of the squared absolute values of the entries of `X`. -/
def entrySqSum (X : Matrix (Fin r) (Fin r) F) : ℝ :=
  ∑ p, ∑ q, ‖X p q‖ ^ 2

theorem entrySqSum_eq_re_trace (X : Matrix (Fin r) (Fin r) F) :
    entrySqSum X = RCLike.re (Matrix.trace (star X * X)) := by
  simp only [entrySqSum, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.star_apply, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
  rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- Conjugation by a unitary matrix preserves the sum of the squared entries. -/
theorem entrySqSum_unitary_conj {U : Matrix (Fin r) (Fin r) F}
    (hU : U ∈ Matrix.unitaryGroup (Fin r) F) (X : Matrix (Fin r) (Fin r) F) :
    entrySqSum (U * X * star U) = entrySqSum X := by
  have h1 : star U * U = 1 := Unitary.star_mul_self_of_mem hU
  rw [entrySqSum_eq_re_trace, entrySqSum_eq_re_trace]
  congr 1
  have h2 : star (U * X * star U) * (U * X * star U) = U * (star X * X) * star U := by
    simp only [star_mul, star_star, mul_assoc]
    rw [← mul_assoc (star U) U (X * star U), h1, one_mul]
  rw [h2, Matrix.trace_mul_comm, ← mul_assoc, h1, one_mul]

/-! ### Matrices supported on the inversion roots -/

variable (τ : Equiv.Perm (Fin r))

/-- The matrix with the entries `x` at the inversion roots of `τ` and `0` elsewhere. -/
def rootMatrix (x : InversionRoot τ → F) : Matrix (Fin r) (Fin r) F :=
  Matrix.of fun p q => if h : IsInversionRoot τ (p, q) then x ⟨(p, q), h⟩ else 0

theorem rootMatrix_apply_root (x : InversionRoot τ → F) (c : InversionRoot τ) :
    rootMatrix τ x c.1.1 c.1.2 = x c := by
  show (if h : IsInversionRoot τ (c.1.1, c.1.2) then x ⟨(c.1.1, c.1.2), h⟩ else 0) = x c
  rw [dite_eq_left c.2]

theorem rootMatrix_add (x y : InversionRoot τ → F) :
    rootMatrix τ (x + y) = rootMatrix τ x + rootMatrix τ y := by
  ext p q
  simp only [rootMatrix, Matrix.of_apply, Matrix.add_apply, Pi.add_apply]
  split_ifs <;> simp

theorem rootMatrix_smul (a : F) (x : InversionRoot τ → F) :
    rootMatrix τ (a • x) = a • rootMatrix τ x := by
  ext p q
  simp only [rootMatrix, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply]
  split_ifs <;> simp

/-- The element of `U ∩ τ U⁻ τ⁻¹` with coordinates `x` is `1 + X(x)`. -/
theorem inversionCoordinates_symm_val (x : InversionRoot τ → F) :
    (((inversionCoordinates τ).symm x : Langlands.GeneralLinear r F) :
        Matrix (Fin r) (Fin r) F) = 1 + rootMatrix τ x := by
  ext p q
  rw [Matrix.add_apply, Matrix.one_apply, inversionCoordinates_symm_entry]
  simp only [rootMatrix, Matrix.of_apply]
  by_cases h : IsInversionRoot τ (p, q)
  · rw [dite_eq_left h, dite_eq_left h, ite_eq_right h.1.ne, zero_add]
  · rw [dite_eq_right h, dite_eq_right h, add_zero]

/-- The sum of the squared entries of `X(x)` is the sum of the squared coordinates. -/
theorem entrySqSum_rootMatrix (x : InversionRoot τ → F) :
    entrySqSum (rootMatrix τ x) = ∑ c, ‖x c‖ ^ 2 := by
  set g : Fin r × Fin r → ℝ := fun pq => ‖rootMatrix τ x pq.1 pq.2‖ ^ 2 with hg
  have h1 : entrySqSum (rootMatrix τ x) = ∑ pq, g pq := by
    rw [entrySqSum, ← Fintype.sum_prod_type']
  have h2 : ∑ pq, g pq = ∑ pq ∈ Finset.univ.filter (IsInversionRoot τ), g pq := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun pq _ => ?_
    split_ifs with h
    · rfl
    · simp [hg, rootMatrix, h]
  have h3 : ∑ pq ∈ Finset.univ.filter (IsInversionRoot τ), g pq =
      ∑ c : InversionRoot τ, g c.1 :=
    Finset.sum_subtype _ (fun pq => by simp) g
  rw [h1, h2, h3]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [hg, rootMatrix_apply_root]

variable (g : Langlands.GeneralLinear r F)

/-- Conjugation by `g` read on the coordinates of `U ∩ τ U⁻ τ⁻¹`: the entries of
`g X(x) g⁻¹` at the inversion roots. -/
def inversionConj : (InversionRoot τ → F) →ₗ[F] (InversionRoot τ → F) where
  toFun x c := ((g : Matrix (Fin r) (Fin r) F) * rootMatrix τ x *
    ((g⁻¹ : Langlands.GeneralLinear r F) : Matrix (Fin r) (Fin r) F)) c.1.1 c.1.2
  map_add' x y := by
    funext c
    simp only [rootMatrix_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, Pi.add_apply]
  map_smul' a x := by
    funext c
    simp only [rootMatrix_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
      Pi.smul_apply, RingHom.id_apply]

/-- Conjugation by `g` keeps the matrices supported on the inversion roots of `τ`. -/
def NormalizesRoots : Prop :=
  ∀ (x : InversionRoot τ → F) (p q : Fin r), ¬IsInversionRoot τ (p, q) →
    ((g : Matrix (Fin r) (Fin r) F) * rootMatrix τ x *
      ((g⁻¹ : Langlands.GeneralLinear r F) : Matrix (Fin r) (Fin r) F)) p q = 0

variable {τ g}

theorem rootMatrix_inversionConj (hg : NormalizesRoots τ g) (x : InversionRoot τ → F) :
    rootMatrix τ (inversionConj τ g x) = (g : Matrix (Fin r) (Fin r) F) * rootMatrix τ x *
      ((g⁻¹ : Langlands.GeneralLinear r F) : Matrix (Fin r) (Fin r) F) := by
  ext p q
  show (if h : IsInversionRoot τ (p, q) then inversionConj τ g x ⟨(p, q), h⟩ else 0) = _
  by_cases h : IsInversionRoot τ (p, q)
  · rw [dite_eq_left h]
    rfl
  · rw [dite_eq_right h]
    exact (hg x p q h).symm

/-- On `U ∩ τ U⁻ τ⁻¹`, conjugation by `g` is `inversionConj τ g` in coordinates. -/
theorem inversionCoordinates_symm_inversionConj (hg : NormalizesRoots τ g)
    (x : InversionRoot τ → F) :
    ((inversionCoordinates τ).symm (inversionConj τ g x) : Langlands.GeneralLinear r F) =
      g * ((inversionCoordinates τ).symm x : Langlands.GeneralLinear r F) * g⁻¹ := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, inversionCoordinates_symm_val, inversionCoordinates_symm_val,
    rootMatrix_inversionConj hg, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Units.mul_inv]

/-- For unitary `g`, `inversionConj τ g` preserves the sum of the squared coordinates. -/
theorem sum_sq_inversionConj (hg : NormalizesRoots τ g)
    (hu : (g : Matrix (Fin r) (Fin r) F) ∈ Matrix.unitaryGroup (Fin r) F)
    (x : InversionRoot τ → F) :
    ∑ c, ‖inversionConj τ g x c‖ ^ 2 = ∑ c, ‖x c‖ ^ 2 := by
  have hinv : ((g⁻¹ : Langlands.GeneralLinear r F) : Matrix (Fin r) (Fin r) F) =
      star (g : Matrix (Fin r) (Fin r) F) :=
    Units.inv_eq_of_mul_eq_one_right (Unitary.mul_star_self_of_mem hu)
  rw [← entrySqSum_rootMatrix, ← entrySqSum_rootMatrix, rootMatrix_inversionConj hg, hinv,
    entrySqSum_unitary_conj hu]

theorem injective_inversionConj (hg : NormalizesRoots τ g)
    (hu : (g : Matrix (Fin r) (Fin r) F) ∈ Matrix.unitaryGroup (Fin r) F) :
    Function.Injective (inversionConj τ g) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have h := sum_sq_inversionConj hg hu x
  rw [hx] at h
  simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero] at h
  have h' := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => sq_nonneg ‖x c‖)).mp h.symm
  funext c
  simpa using h' c (Finset.mem_univ c)

theorem measurableEmbedding_inversionConj [MeasurableSpace F] [BorelSpace F]
    (hg : NormalizesRoots τ g)
    (hu : (g : Matrix (Fin r) (Fin r) F) ∈ Matrix.unitaryGroup (Fin r) F) :
    MeasurableEmbedding (inversionConj τ g) :=
  (LinearMap.isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot.mpr (injective_inversionConj hg hu))).measurableEmbedding

/-- For unitary `g` normalizing the matrices supported on the inversion roots, conjugation by `g`
preserves the product of additive Haar measures on the coordinates of `U ∩ τ U⁻ τ⁻¹`. -/
theorem measurePreserving_inversionConj [MeasurableSpace F] [BorelSpace F]
    (hg : NormalizesRoots τ g)
    (hu : (g : Matrix (Fin r) (Fin r) F) ∈ Matrix.unitaryGroup (Fin r) F)
    (μ : Measure F) [μ.IsAddHaarMeasure] :
    MeasurePreserving (inversionConj τ g) (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) := by
  set ν : Measure (InversionRoot τ → F) := Measure.pi fun _ => μ with hν
  set L : (InversionRoot τ → F) →ₗ[ℝ] (InversionRoot τ → F) :=
    (inversionConj τ g).restrictScalars ℝ with hLdef
  have hL : ⇑L = inversionConj τ g := rfl
  set s : Set (InversionRoot τ → F) := {x | ∑ c, ‖x c‖ ^ 2 ≤ 1} with hs
  have himage : L '' s = s := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      show ∑ c, ‖inversionConj τ g x c‖ ^ 2 ≤ 1
      rw [sum_sq_inversionConj hg hu]
      exact hx
    · intro hy
      obtain ⟨x, rfl⟩ :=
        (LinearMap.injective_iff_surjective.mp (injective_inversionConj hg hu)) y
      refine ⟨x, ?_, rfl⟩
      show ∑ c, ‖x c‖ ^ 2 ≤ 1
      rw [← sum_sq_inversionConj hg hu]
      exact hy
  have hfin : ν s ≠ ⊤ := by
    refine ne_top_of_le_ne_top (measure_closedBall_lt_top (x := 0) (r := 1)).ne
      (measure_mono ?_)
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun c => ?_
    have h1 : ‖x c‖ ^ 2 ≤ 1 :=
      le_trans (Finset.single_le_sum (fun c _ => sq_nonneg ‖x c‖) (Finset.mem_univ c)) hx
    exact (sq_le_one_iff₀ (norm_nonneg _)).mp h1
  have hpos : ν s ≠ 0 := by
    set n : ℕ := Fintype.card (InversionRoot τ)
    have hδ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    refine ne_of_gt (lt_of_lt_of_le (Metric.measure_ball_pos ν 0 hδ) (measure_mono ?_))
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    show ∑ c, ‖x c‖ ^ 2 ≤ 1
    have hc : ∀ c, ‖x c‖ ≤ 1 / ((n : ℝ) + 1) := fun c => (norm_le_pi_norm x c).trans hx.le
    calc ∑ c, ‖x c‖ ^ 2 ≤ ∑ _c : InversionRoot τ, (1 / ((n : ℝ) + 1)) ^ 2 :=
          Finset.sum_le_sum fun c _ => pow_le_pow_left₀ (norm_nonneg _) (hc c) 2
      _ = n * (1 / ((n : ℝ) + 1)) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ 1 := by
          rw [div_pow, one_pow, mul_one_div, div_le_one (by positivity)]
          nlinarith
  have hdet : |LinearMap.det L| = 1 := by
    have h := Measure.addHaar_image_linearMap ν L s
    rw [himage] at h
    have h' : ENNReal.ofReal |LinearMap.det L| = 1 := by
      have this : ν s / ν s = ENNReal.ofReal |LinearMap.det L| * ν s / ν s :=
        congrArg (fun z => z / ν s) h
      rwa [ENNReal.div_self hpos hfin, ENNReal.mul_div_cancel_right hpos hfin, eq_comm] at this
    exact ENNReal.ofReal_eq_one.mp h'
  have hdet0 : LinearMap.det L ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hdet
    exact zero_ne_one hdet
  refine ⟨L.continuous_of_finiteDimensional.measurable, ?_⟩
  rw [← hL, Measure.map_linearMap_addHaar_eq_smul_addHaar ν hdet0, abs_inv, hdet, inv_one,
    ENNReal.ofReal_one, one_smul]

/-- The change of variables `n ↦ g n g⁻¹` on `U ∩ τ U⁻ τ⁻¹`. -/
theorem integral_inversionConj [MeasurableSpace F] [BorelSpace F] (hg : NormalizesRoots τ g)
    (hu : (g : Matrix (Fin r) (Fin r) F) ∈ Matrix.unitaryGroup (Fin r) F)
    (μ : Measure F) [μ.IsAddHaarMeasure] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : Langlands.GeneralLinear r F → E) :
    ∫ x, φ (g * ((inversionCoordinates τ).symm x : Langlands.GeneralLinear r F) * g⁻¹)
        ∂(Measure.pi fun _ => μ) =
      ∫ x, φ ((inversionCoordinates τ).symm x : Langlands.GeneralLinear r F)
        ∂(Measure.pi fun _ => μ) := by
  rw [← (measurePreserving_inversionConj hg hu μ).integral_comp
    (measurableEmbedding_inversionConj hg hu)
    (fun x => φ ((inversionCoordinates τ).symm x : Langlands.GeneralLinear r F))]
  simp only [inversionCoordinates_symm_inversionConj hg]

theorem integrable_inversionConj_iff [MeasurableSpace F] [BorelSpace F]
    (hg : NormalizesRoots τ g)
    (hu : (g : Matrix (Fin r) (Fin r) F) ∈ Matrix.unitaryGroup (Fin r) F)
    (μ : Measure F) [μ.IsAddHaarMeasure] {E : Type*} [NormedAddCommGroup E]
    (φ : Langlands.GeneralLinear r F → E) :
    Integrable (fun x => φ (g * ((inversionCoordinates τ).symm x : Langlands.GeneralLinear r F) *
        g⁻¹)) (Measure.pi fun _ => μ) ↔
      Integrable (fun x => φ ((inversionCoordinates τ).symm x : Langlands.GeneralLinear r F))
        (Measure.pi fun _ => μ) := by
  rw [← (measurePreserving_inversionConj hg hu μ).integrable_comp_emb
    (measurableEmbedding_inversionConj hg hu)
    (g := fun x => φ ((inversionCoordinates τ).symm x : Langlands.GeneralLinear r F))]
  refine integrable_congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Function.comp_apply, inversionCoordinates_symm_inversionConj hg]

/-! ### Block diagonal conjugations -/

section Blocks

variable {N : ℕ}

/-- The matrices without entries across distinct blocks of the shape `C`. -/
def IsBlockDiagonal (C : BlockShape N) (m : Matrix (Fin N) (Fin N) F) : Prop :=
  ∀ p q, blockIndex C p ≠ blockIndex C q → m p q = 0

theorem isBlockDiagonal_leviEmbedding (C : BlockShape N) (m : C.Levi F) :
    IsBlockDiagonal C ((C.leviEmbedding F m : Langlands.GeneralLinear N F) :
      Matrix (Fin N) (Fin N) F) := by
  intro p q h
  obtain ⟨⟨i, a⟩, rfl⟩ := C.indexEquiv.surjective p
  obtain ⟨⟨j, b⟩, rfl⟩ := C.indexEquiv.surjective q
  change blockIndex C (C.index i a) ≠ blockIndex C (C.index j b) at h
  rw [blockIndex_index, blockIndex_index] at h
  exact C.leviEmbedding_apply_ne F m a b h

/-- The block Levi embedding of unitary blocks is unitary. -/
theorem leviEmbedding_mem_unitaryGroup (C : BlockShape N)
    (k : ∀ i, unitaryCompact F (C.size i)) :
    ((C.leviEmbedding F fun i => (k i : Langlands.GeneralLinear (C.size i) F) :
        Langlands.GeneralLinear N F) : Matrix (Fin N) (Fin N) F) ∈
      Matrix.unitaryGroup (Fin N) F := by
  rw [Matrix.mem_unitaryGroup_iff]
  set m : C.Levi F := fun i => (k i : Langlands.GeneralLinear (C.size i) F) with hm
  have h : star ((C.leviEmbedding F m : Langlands.GeneralLinear N F) : Matrix (Fin N) (Fin N) F) =
      (((C.leviEmbedding F m)⁻¹ : Langlands.GeneralLinear N F) : Matrix (Fin N) (Fin N) F) := by
    rw [← map_inv]
    ext p q
    obtain ⟨⟨i, a⟩, rfl⟩ := C.indexEquiv.surjective p
    obtain ⟨⟨j, b⟩, rfl⟩ := C.indexEquiv.surjective q
    rw [Matrix.star_apply]
    by_cases hij : i = j
    · subst hij
      change star (C.leviEmbedding F m (C.index i b) (C.index i a)) =
        C.leviEmbedding F m⁻¹ (C.index i a) (C.index i b)
      rw [C.leviEmbedding_apply_same F m i b a, C.leviEmbedding_apply_same F m⁻¹ i a b]
      have hinv : ((m⁻¹ i : Langlands.GeneralLinear (C.size i) F) :
          Matrix (Fin (C.size i)) (Fin (C.size i)) F) =
          star ((m i : Langlands.GeneralLinear (C.size i) F) :
            Matrix (Fin (C.size i)) (Fin (C.size i)) F) :=
        Units.inv_eq_of_mul_eq_one_right (Unitary.mul_star_self_of_mem
          (show ((k i : Langlands.GeneralLinear (C.size i) F) :
            Matrix (Fin (C.size i)) (Fin (C.size i)) F) ∈ Matrix.unitaryGroup _ F from (k i).2))
      rw [hinv, Matrix.star_apply]
    · change star (C.leviEmbedding F m (C.index j b) (C.index i a)) =
        C.leviEmbedding F m⁻¹ (C.index i a) (C.index j b)
      rw [C.leviEmbedding_apply_ne F m b a (Ne.symm hij), C.leviEmbedding_apply_ne F m⁻¹ a b hij,
        star_zero]
  rw [h, Units.mul_inv]

theorem mem_unitaryGroup_of_mem_compactLevi {C : BlockShape N} {m : Langlands.GeneralLinear N F}
    (hm : m ∈ compactLevi F C) :
    (m : Matrix (Fin N) (Fin N) F) ∈ Matrix.unitaryGroup (Fin N) F := by
  obtain ⟨k, rfl⟩ := hm
  exact leviEmbedding_mem_unitaryGroup C k

theorem isBlockDiagonal_of_mem_compactLevi {C : BlockShape N} {m : Langlands.GeneralLinear N F}
    (hm : m ∈ compactLevi F C) :
    IsBlockDiagonal C (m : Matrix (Fin N) (Fin N) F) ∧
      IsBlockDiagonal C ((m⁻¹ : Langlands.GeneralLinear N F) : Matrix (Fin N) (Fin N) F) := by
  obtain ⟨k, rfl⟩ := hm
  refine ⟨isBlockDiagonal_leviEmbedding C _, ?_⟩
  rw [← map_inv]
  exact isBlockDiagonal_leviEmbedding C _

variable (B : BlockShape N) (σ : Equiv.Perm (Fin B.length))

/-- Whether a pair of coordinates is an inversion root of `τ = B.blockPermutation σ⁻¹` only
depends on the blocks of `σB` containing them. -/
theorem isInversionRoot_iff_of_blockIndex_eq {p q p' q' : Fin N}
    (hp : blockIndex (permutedShape B σ) p = blockIndex (permutedShape B σ) p')
    (hq : blockIndex (permutedShape B σ) q = blockIndex (permutedShape B σ) q') :
    IsInversionRoot (B.blockPermutation σ⁻¹) (p, q) ↔
      IsInversionRoot (B.blockPermutation σ⁻¹) (p', q') := by
  obtain ⟨⟨i, a⟩, rfl⟩ := (permutedShape B σ).indexEquiv.surjective p
  obtain ⟨⟨j, b⟩, rfl⟩ := (permutedShape B σ).indexEquiv.surjective q
  obtain ⟨⟨i', a'⟩, rfl⟩ := (permutedShape B σ).indexEquiv.surjective p'
  obtain ⟨⟨j', b'⟩, rfl⟩ := (permutedShape B σ).indexEquiv.surjective q'
  change blockIndex _ ((permutedShape B σ).index i a) =
    blockIndex _ ((permutedShape B σ).index i' a') at hp
  change blockIndex _ ((permutedShape B σ).index j b) =
    blockIndex _ ((permutedShape B σ).index j' b') at hq
  rw [blockIndex_index, blockIndex_index] at hp hq
  subst hp hq
  change IsInversionRoot _ ((permutedShape B σ).index i a, (permutedShape B σ).index j b) ↔
    IsInversionRoot _ ((permutedShape B σ).index i a', (permutedShape B σ).index j b')
  rw [Unnormalized.isInversionRoot_index_iff, Unnormalized.isInversionRoot_index_iff]

/-- A conjugation that is block diagonal for `σB`, with block diagonal inverse, keeps the
matrices supported on the inversion roots of `τ = B.blockPermutation σ⁻¹`. -/
theorem normalizesRoots_of_isBlockDiagonal {g : Langlands.GeneralLinear N F}
    (hg : IsBlockDiagonal (permutedShape B σ) (g : Matrix (Fin N) (Fin N) F))
    (hg' : IsBlockDiagonal (permutedShape B σ)
      ((g⁻¹ : Langlands.GeneralLinear N F) : Matrix (Fin N) (Fin N) F)) :
    NormalizesRoots (B.blockPermutation σ⁻¹) g := by
  intro x p q h
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun q' _ => ?_
  by_cases hq : blockIndex (permutedShape B σ) q' = blockIndex (permutedShape B σ) q
  · rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_eq_zero fun p' _ => ?_
    by_cases hp : blockIndex (permutedShape B σ) p = blockIndex (permutedShape B σ) p'
    · have h' : ¬IsInversionRoot (B.blockPermutation σ⁻¹) (p', q') :=
        fun h'' => h ((isInversionRoot_iff_of_blockIndex_eq B σ hp hq.symm).mpr h'')
      simp only [rootMatrix, Matrix.of_apply, dite_eq_right h', mul_zero, zero_mul]
    · rw [hg p p' hp, zero_mul, zero_mul]
  · rw [hg' q' q hq, mul_zero]

theorem normalizesRoots_of_mem_compactLevi {g : Langlands.GeneralLinear N F}
    (hg : g ∈ compactLevi F (permutedShape B σ)) :
    NormalizesRoots (B.blockPermutation σ⁻¹) g :=
  normalizesRoots_of_isBlockDiagonal B σ (isBlockDiagonal_of_mem_compactLevi hg).1
    (isBlockDiagonal_of_mem_compactLevi hg).2

/-! ### Weyl conjugation of the block Levi -/

/-- Conjugation by the Tits lift `t(τ)` moves the entry `(i, j)` to `(τ i, τ j)` and multiplies
it by the signs at `i` and `j`. -/
theorem titsLift_conj_apply {n : ℕ} (τ : Equiv.Perm (Fin n)) (g : Langlands.GeneralLinear n F)
    (i j : Fin n) :
    (titsLift F τ * g * (titsLift F τ)⁻¹ : Langlands.GeneralLinear n F) (τ i) (τ j) =
      (-1 : F) ^ titsExponent τ i * g i j * (-1 : F) ^ titsExponent τ j := by
  have h : titsLift F τ * g * (titsLift F τ)⁻¹ =
      permutation n F τ * (titsSign F τ * g * (titsSign F τ)⁻¹) * (permutation n F τ)⁻¹ := by
    unfold titsLift
    group
  rw [h, permutation_conjugate_entry]
  change (titsSign F τ * g * (titsSign F τ)⁻¹ : Langlands.GeneralLinear n F)
    (τ.symm (τ i)) (τ.symm (τ j)) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  change ((Matrix.diagonal (fun k => (-1 : F) ^ titsExponent τ k) * g.val) *
    Matrix.diagonal (fun k => (-1 : F) ^ titsExponent τ k)) i j = _
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- The Weyl representative `w_σ` conjugates the block Levi of `B` onto that of `σB`, moving the
block `σ⁻¹ i` of `B` to the block `i` of `σB`; the signs of the Tits lift cancel in every
block. -/
theorem weylRepresentative_conj_leviEmbedding (m : B.Levi F) :
    weylRepresentative F B σ * B.leviEmbedding F m * (weylRepresentative F B σ)⁻¹ =
      (permutedShape B σ).leviEmbedding F (fun i => m (σ⁻¹ i)) := by
  let e := σ⁻¹
  apply Units.ext
  ext x y
  obtain ⟨⟨i, a⟩, rfl⟩ := (B.permute e).indexEquiv.surjective x
  obtain ⟨⟨j, b⟩, rfl⟩ := (B.permute e).indexEquiv.surjective y
  change (weylRepresentative F B σ * B.leviEmbedding F m *
      (weylRepresentative F B σ)⁻¹ : Langlands.GeneralLinear N F)
      ((B.permute e).index i a) ((B.permute e).index j b) =
    (B.permute e).leviEmbedding F (fun i => m (e i))
      ((B.permute e).index i a) ((B.permute e).index j b)
  refine (congrArg₂
    (fun r s => (weylRepresentative F B σ * B.leviEmbedding F m *
      (weylRepresentative F B σ)⁻¹ : Langlands.GeneralLinear N F) r s)
    (B.blockPermutation_index e i a).symm (B.blockPermutation_index e j b).symm).trans ?_
  refine (titsLift_conj_apply (B.blockPermutation e) (B.leviEmbedding F m)
    (B.index (e i) a) (B.index (e j) b)).trans ?_
  by_cases hij : i = j
  · subst j
    let s := (-1 : F) ^ titsExponent (B.blockPermutation e) (B.index (e i) a)
    let s' := (-1 : F) ^ titsExponent (B.blockPermutation e) (B.index (e i) b)
    have hs : s' = s :=
      congrArg (fun k : ℕ => (-1 : F) ^ k)
        (titsExponent_blockPermutation_index_eq B e i b a)
    have hsq : s * s = 1 := by simp [s, ← mul_pow]
    calc
      _ = s * m (e i) a b * s' :=
        congrArg (fun z => s * z * s') (B.leviEmbedding_apply_same F m (e i) a b)
      _ = m (e i) a b := by rw [hs, mul_right_comm, hsq, one_mul]
      _ = _ := ((B.permute e).leviEmbedding_apply_same F (fun k => m (e k)) i a b).symm
  · let s := (-1 : F) ^ titsExponent (B.blockPermutation e) (B.index (e i) a)
    let s' := (-1 : F) ^ titsExponent (B.blockPermutation e) (B.index (e j) b)
    calc
      _ = s * 0 * s' := congrArg (fun z => s * z * s')
        (B.leviEmbedding_apply_ne F m a b (e.injective.ne hij))
      _ = 0 := by rw [mul_zero, zero_mul]
      _ = _ := ((B.permute e).leviEmbedding_apply_ne F (fun k => m (e k)) a b hij).symm

/-- `w_σ K_M w_σ⁻¹` lies in the compact block Levi of `σB`. -/
theorem weylRepresentative_conj_mem_compactLevi {y : Langlands.GeneralLinear N F}
    (hy : y ∈ compactLevi F B) :
    weylRepresentative F B σ * y * (weylRepresentative F B σ)⁻¹ ∈
      compactLevi F (permutedShape B σ) := by
  obtain ⟨k, rfl⟩ := hy
  rw [weylRepresentative_conj_leviEmbedding]
  exact ⟨fun i => k (σ⁻¹ i), rfl⟩

/-! ### The change of variables in the intertwining integral -/

variable [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure]
  {E : Type*} [NormedAddCommGroup E]

/-- For `y ∈ K_M`, the integrands `x ↦ φ(y w⁻¹ n(x) h)` and `x ↦ φ(w⁻¹ n(x) (w y w⁻¹) h)` over
the coordinates of `N_σ` are integrable together. -/
theorem integrable_compactLevi_mul_iff {y : Langlands.GeneralLinear N F}
    (hy : y ∈ compactLevi F B) (φ : Langlands.GeneralLinear N F → E)
    (h : Langlands.GeneralLinear N F) :
    Integrable (fun x => φ (y * (weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * h))
        (Measure.pi fun _ => μ) ↔
      Integrable (fun x => φ ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x *
        (weylRepresentative F B σ * y * (weylRepresentative F B σ)⁻¹) * h))
        (Measure.pi fun _ => μ) := by
  set w := weylRepresentative F B σ
  set m' := w * y * w⁻¹ with hm'
  have hm : m' ∈ compactLevi F (permutedShape B σ) :=
    weylRepresentative_conj_mem_compactLevi B σ hy
  set ψ : Langlands.GeneralLinear N F → E := fun z => φ (w⁻¹ * z * (m' * h)) with hψ
  have hL : (fun x => φ (y * w⁻¹ * inversionRadical F B σ x * h)) =
      fun x => ψ (m' * inversionRadical F B σ x * m'⁻¹) := by
    funext x
    simp only [hψ, hm']
    congr 1
    group
  have hR : (fun x => φ (w⁻¹ * inversionRadical F B σ x * m' * h)) =
      fun x => ψ (inversionRadical F B σ x) := by
    funext x
    simp only [hψ]
    congr 1
    group
  rw [hL, hR, integrable_inversionRadical_iff B σ F μ (fun z => ψ (m' * z * m'⁻¹)),
    integrable_inversionRadical_iff B σ F μ ψ]
  exact integrable_inversionConj_iff (normalizesRoots_of_mem_compactLevi B σ hm)
    (mem_unitaryGroup_of_mem_compactLevi hm) μ ψ

/-- For `y ∈ K_M`: `∫ φ(y w⁻¹ n(x) h) dx = ∫ φ(w⁻¹ n(x) (w y w⁻¹) h) dx` over the coordinates
of `N_σ`. -/
theorem integral_compactLevi_mul [NormedSpace ℝ E] {y : Langlands.GeneralLinear N F}
    (hy : y ∈ compactLevi F B) (φ : Langlands.GeneralLinear N F → E)
    (h : Langlands.GeneralLinear N F) :
    ∫ x, φ (y * (weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * h)
        ∂(Measure.pi fun _ => μ) =
      ∫ x, φ ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x *
        (weylRepresentative F B σ * y * (weylRepresentative F B σ)⁻¹) * h)
        ∂(Measure.pi fun _ => μ) := by
  set w := weylRepresentative F B σ
  set m' := w * y * w⁻¹ with hm'
  have hm : m' ∈ compactLevi F (permutedShape B σ) :=
    weylRepresentative_conj_mem_compactLevi B σ hy
  set ψ : Langlands.GeneralLinear N F → E := fun z => φ (w⁻¹ * z * (m' * h)) with hψ
  have hL : (fun x => φ (y * w⁻¹ * inversionRadical F B σ x * h)) =
      fun x => ψ (m' * inversionRadical F B σ x * m'⁻¹) := by
    funext x
    simp only [hψ, hm']
    congr 1
    group
  have hR : (fun x => φ (w⁻¹ * inversionRadical F B σ x * m' * h)) =
      fun x => ψ (inversionRadical F B σ x) := by
    funext x
    simp only [hψ]
    congr 1
    group
  change ∫ x, (fun x => φ (y * w⁻¹ * inversionRadical F B σ x * h)) x ∂(Measure.pi fun _ => μ) =
    ∫ x, (fun x => φ (w⁻¹ * inversionRadical F B σ x * m' * h)) x ∂(Measure.pi fun _ => μ)
  rw [hL, hR, integral_inversionRadical B σ F μ (fun z => ψ (m' * z * m'⁻¹)),
    integral_inversionRadical B σ F μ ψ]
  exact integral_inversionConj (normalizesRoots_of_mem_compactLevi B σ hm)
    (mem_unitaryGroup_of_mem_compactLevi hm) μ ψ

end Blocks

end Langlands.NormalizedIntertwining.Archimedean
