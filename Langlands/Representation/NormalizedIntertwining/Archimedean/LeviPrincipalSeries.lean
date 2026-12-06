import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviTransfer
import Langlands.Representation.Archimedean.BlockPrincipalSeriesNormalization
import Langlands.Representation.Archimedean.PrincipalSeriesStability
import Langlands.Representation.Jacquet.CoprimeBlockConjugation

/-!
# Principal series along the block Levi

Let `F = ℝ` or `ℂ`, `B` a block shape of `N`, `χ` characters at the positions of `GL_N(F)` and
`χb i` characters at the positions of the block `i`, related by
`χ_{(i, a)} = χb_{i, a} · |·|_F^{s_i}`. This file shows that a function of the principal series
of `χ` has slices transforming under the upper triangular Borel subgroup of the Levi by the
product of the block principal-series characters, and conversely (for smooth functions left
invariant under `U_P`). It also provides the transfer data `inducedTransferData` whose source
is `I(δ, s)_K`, the `K`-finite vectors of the induced representation. See the paired Markdown.
-/

noncomputable section

open Matrix
open scoped Manifold ContDiff NNReal Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

set_option backward.isDefEq.respectTransparency false

namespace LeviTensor

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

/-! ### Block coordinates and the Borel subgroup of the Levi -/

theorem val_indexEquiv (i : Fin B.length) (a : Fin (B.size i)) :
    (B.indexEquiv ⟨i, a⟩ : ℕ) = RealLeviChart.start B.size i + a :=
  RealLeviChart.val_pos B.size i a

theorem indexEquiv_lt_iff (i : Fin B.length) (a b : Fin (B.size i)) :
    B.indexEquiv ⟨i, a⟩ < B.indexEquiv ⟨i, b⟩ ↔ a < b := by
  rw [Fin.lt_def, val_indexEquiv, val_indexEquiv, Fin.lt_def]
  omega

/-- Blockwise upper unipotent elements embed as upper unipotent elements. -/
theorem leviEmbedding_mem_upperUnipotent {u : B.Levi F}
    (hu : ∀ i, u i ∈ upperUnipotent (B.size i) F) :
    B.leviEmbedding F u ∈ upperUnipotent N F := by
  refine ⟨fun x z hzx => ?_, fun x => ?_⟩
  · obtain ⟨⟨i, a⟩, rfl⟩ := B.indexEquiv.surjective x
    obtain ⟨⟨j, c⟩, rfl⟩ := B.indexEquiv.surjective z
    change B.leviEmbedding F u (B.index i a) (B.index j c) = 0
    by_cases hij : i = j
    · subst hij
      rw [B.leviEmbedding_apply_same]
      exact (hu i).1 ((indexEquiv_lt_iff i c a).mp hzx)
    · exact B.leviEmbedding_apply_ne F u a c hij
  · obtain ⟨⟨i, a⟩, rfl⟩ := B.indexEquiv.surjective x
    change B.leviEmbedding F u (B.index i a) (B.index i a) = 1
    rw [B.leviEmbedding_apply_same]
    exact (hu i).2 a

/-- The global diagonal of blockwise diagonal entries. -/
def globalDiagonal (e : ∀ j : Fin B.length, Fin (B.size j) → Fˣ) : Fin N → Fˣ :=
  fun x => e (B.indexEquiv.symm x).1 (B.indexEquiv.symm x).2

theorem leviEmbedding_borel (e : ∀ j : Fin B.length, Fin (B.size j) → Fˣ) (u : B.Levi F) :
    B.leviEmbedding F (fun j => Iwasawa.diagonalUnits (e j) * u j) =
      Iwasawa.diagonalUnits (globalDiagonal e) * B.leviEmbedding F u := by
  change _ = Iwasawa.diagonalUnits (fun x => e (B.indexEquiv.symm x).1 (B.indexEquiv.symm x).2) *
    B.leviEmbedding F u
  rw [← Langlands.Jacquet.leviEmbedding_diagonalUnits, ← map_mul]
  rfl

theorem globalDiagonal_indexEquiv (e : ∀ j : Fin B.length, Fin (B.size j) → Fˣ) (x : B.Index) :
    globalDiagonal e (B.indexEquiv x) = e x.1 x.2 := by
  change e (B.indexEquiv.symm (B.indexEquiv x)).1 (B.indexEquiv.symm (B.indexEquiv x)).2 = _
  rw [Equiv.symm_apply_apply]

theorem leviEmbedding_mem_unitaryCompact_of_mem {q : B.Levi F} (hq : q ∈ leviCompact F B) :
    B.leviEmbedding F q ∈ unitaryCompact F N := by
  have h := (Langlands.Global.ArchimedeanCompactBlocks.compactLeviEmbedding F B
    (fun i => ⟨q i, mem_unitaryCompact_of_mem_leviCompact hq i⟩)).2
  rwa [Langlands.Global.ArchimedeanCompactBlocks.compactLeviEmbedding_val] at h

/-! ### Determinant characters of diagonal and unipotent elements -/

theorem ofReal_prod_cpow {ι : Type*} (t : Finset ι) (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (z : ℂ) :
    ((∏ i ∈ t, x i : ℝ) : ℂ) ^ z = ∏ i ∈ t, ((x i : ℝ) : ℂ) ^ z := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (hx j) (Finset.prod_nonneg fun i _ => hx i), ih]

theorem detCharacter_diagonalUnits (n : ℕ) (z : ℂ) (e : Fin n → Fˣ) :
    detCharacter F n z (Iwasawa.diagonalUnits e) =
      ∏ a, ((‖(e a : F)‖ ^ Module.finrank ℝ F : ℝ) : ℂ) ^ z := by
  simp only [detCharacter, normalizedDeterminantAbs_apply, Iwasawa.diagonalUnits_val,
    Matrix.det_diagonal, norm_prod]
  rw [← Finset.prod_pow]
  exact ofReal_prod_cpow _ _ (fun a => pow_nonneg (norm_nonneg _) _) z

theorem det_eq_one_of_mem_upperUnipotent {n : ℕ} {u : Langlands.GeneralLinear n F}
    (hu : u ∈ upperUnipotent n F) : (u : Matrix (Fin n) (Fin n) F).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular hu.1]
  exact Finset.prod_eq_one fun i _ => hu.2 i

theorem detCharacter_eq_one_of_det {n : ℕ} (z : ℂ) {g : Langlands.GeneralLinear n F}
    (hg : (g : Matrix (Fin n) (Fin n) F).det = 1) : detCharacter F n z g = 1 := by
  simp only [detCharacter, normalizedDeterminantAbs_apply, hg, norm_one, one_pow,
    Complex.ofReal_one, Complex.one_cpow]

theorem inducingCharacter_eq_one_of_upperUnipotent (s : Fin B.length → ℂ) {u : B.Levi F}
    (hu : ∀ i, u i ∈ upperUnipotent (B.size i) F) : inducingCharacter B s u = 1 := by
  rw [inducingCharacter_eq_prodFun]
  exact Finset.prod_eq_one fun i _ =>
    detCharacter_eq_one_of_det _ (det_eq_one_of_mem_upperUnipotent (hu i))

/-! ### Normalization in stages -/

variable {χ : ℕ → Fˣ → ℂ} {χb : ∀ _ : Fin B.length, ℕ → Fˣ → ℂ} {s : Fin B.length → ℂ}

/-- **Normalization in stages.** The principal-series character of the global diagonal is the
inducing character of the blockwise diagonal times the block principal-series characters. -/
theorem principalSeriesCharacter_globalDiagonal
    (hχ : ∀ (i : Fin B.length) (a : Fin (B.size i)) (x : Fˣ),
      χ (B.indexEquiv ⟨i, a⟩) x = χb i a x * ((‖(x : F)‖ ^ Module.finrank ℝ F : ℝ) : ℂ) ^ s i)
    (e : ∀ j : Fin B.length, Fin (B.size j) → Fˣ) :
    principalSeriesCharacter F N χ (globalDiagonal e) =
      inducingCharacter B s (fun j => Iwasawa.diagonalUnits (e j)) *
        ∏ j, principalSeriesCharacter F (B.size j) (χb j) (e j) := by
  rw [principalSeriesCharacter, ← Equiv.prod_comp B.indexEquiv, Fintype.prod_sigma,
    inducingCharacter_eq_prodFun]
  simp only [globalDiagonal_indexEquiv, prodFun, detCharacter_diagonalUnits,
    principalSeriesCharacter]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [hχ]
  have hne : ((‖(e i a : F)‖ ^ Module.finrank ℝ F : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr (e i a).ne_zero))
  rw [mul_assoc, ← Complex.cpow_add _ _ hne, mul_left_comm, ← Complex.cpow_add _ _ hne]
  congr 2
  rw [blockHalfExponent_eq_rank, val_indexEquiv, B.sum_eq]
  push_cast
  ring

/-- Left translation by the Borel subgroup of the Levi on a principal-series function. -/
theorem apply_leviBorel_mul {f : Langlands.GeneralLinear N F → ℂ}
    (hf : f ∈ principalSeries F N χ) (e : ∀ j : Fin B.length, Fin (B.size j) → Fˣ)
    {u : B.Levi F} (hu : ∀ i, u i ∈ upperUnipotent (B.size i) F)
    (g : Langlands.GeneralLinear N F) :
    f (B.leviEmbedding F (fun j => Iwasawa.diagonalUnits (e j) * u j) * g) =
      principalSeriesCharacter F N χ (globalDiagonal e) * f g := by
  rw [leviEmbedding_borel e u]
  exact hf.2 _ ⟨_, leviEmbedding_mem_upperUnipotent hu⟩ g

/-- **Slices of principal-series functions.** The slices of `f ∈ PS(χ)` transform under the
Borel subgroup of the Levi by the product of the block principal-series characters. -/
theorem slice_leviBorel
    (hχ : ∀ (i : Fin B.length) (a : Fin (B.size i)) (x : Fˣ),
      χ (B.indexEquiv ⟨i, a⟩) x = χb i a x * ((‖(x : F)‖ ^ Module.finrank ℝ F : ℝ) : ℂ) ^ s i)
    {f : Langlands.GeneralLinear N F → ℂ} (hf : f ∈ principalSeries F N χ)
    (g : Langlands.GeneralLinear N F) (e : ∀ j : Fin B.length, Fin (B.size j) → Fˣ)
    {u : B.Levi F} (hu : ∀ i, u i ∈ upperUnipotent (B.size i) F) (x : B.Levi F) :
    slice B s f g ((fun j => Iwasawa.diagonalUnits (e j) * u j) * x) =
      (∏ j, principalSeriesCharacter F (B.size j) (χb j) (e j)) * slice B s f g x := by
  have h1 := inducingCharacter_ne_zero s (fun j => Iwasawa.diagonalUnits (e j))
  have h2 := inducingCharacter_ne_zero s x
  have hdu : (fun j => Iwasawa.diagonalUnits (e j) * u j) =
      (fun j => (Iwasawa.diagonalUnits (e j) : Langlands.GeneralLinear (B.size j) F)) * u := rfl
  simp only [slice]
  rw [map_mul, mul_assoc, apply_leviBorel_mul hf e hu, principalSeriesCharacter_globalDiagonal hχ e,
    inducingCharacter_mul, hdu, inducingCharacter_mul,
    inducingCharacter_eq_one_of_upperUnipotent s hu]
  field_simp

/-- **Converse.** A smooth left `U_P`-invariant function whose slices transform under the Borel
subgroup of the Levi by the block principal-series characters lies in `PS(χ)`. -/
theorem mem_principalSeries_of_slice
    (hχ : ∀ (i : Fin B.length) (a : Fin (B.size i)) (x : Fˣ),
      χ (B.indexEquiv ⟨i, a⟩) x = χb i a x * ((‖(x : F)‖ ^ Module.finrank ℝ F : ℝ) : ℂ) ^ s i)
    {f : Langlands.GeneralLinear N F → ℂ} (hsm : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f)
    (hinv : ∀ u ∈ B.unipotentSubgroup F, ∀ g, f (u * g) = f g)
    (hslice : ∀ (g : Langlands.GeneralLinear N F) (e : ∀ j : Fin B.length, Fin (B.size j) → Fˣ)
      (u : B.Levi F), (∀ i, u i ∈ upperUnipotent (B.size i) F) →
        slice B s f g (fun j => Iwasawa.diagonalUnits (e j) * u j) =
          (∏ j, principalSeriesCharacter F (B.size j) (χb j) (e j)) * slice B s f g 1) :
    f ∈ principalSeries F N χ := by
  refine ⟨hsm, fun a w g => ?_⟩
  have hup : (((Iwasawa.diagonalUnits a : Langlands.GeneralLinear N F) *
      (w : Langlands.GeneralLinear N F) : Langlands.GeneralLinear N F) :
        Matrix (Fin N) (Fin N) F).IsUpperTriangular := by
    rw [Units.val_mul, Iwasawa.diagonalUnits_val]
    exact (Matrix.blockTriangular_diagonal _).mul w.2.1
  let p : B.parabolic F := ⟨_, B.mem_parabolic_of_isUpperTriangular _ hup⟩
  obtain ⟨v, hv, hpv⟩ := eq_unipotent_mul_leviEmbedding p
  let e : ∀ j : Fin B.length, Fin (B.size j) → Fˣ := fun j b => a (B.indexEquiv ⟨j, b⟩)
  let m := B.leviProjection F p
  let u : B.Levi F := fun j => Iwasawa.diagonalUnits (e j)⁻¹ * m j
  have hentry : ∀ (j : Fin B.length) (b c : Fin (B.size j)),
      (u j : Matrix (Fin (B.size j)) (Fin (B.size j)) F) b c =
        ((w : Langlands.GeneralLinear N F) : Matrix (Fin N) (Fin N) F)
          (B.index j b) (B.index j c) := by
    intro j b c
    change ((Iwasawa.diagonalUnits (e j)⁻¹ : Langlands.GeneralLinear (B.size j) F) *
      m j : Matrix (Fin (B.size j)) (Fin (B.size j)) F) b c = _
    rw [Iwasawa.diagonalUnits_val, Matrix.diagonal_mul]
    change _ * (((Iwasawa.diagonalUnits a : Langlands.GeneralLinear N F) :
      Matrix (Fin N) (Fin N) F) * ((w : Langlands.GeneralLinear N F) :
        Matrix (Fin N) (Fin N) F)) (B.index j b) (B.index j c) = _
    rw [Iwasawa.diagonalUnits_val, Matrix.diagonal_mul, ← mul_assoc]
    change (((e j b)⁻¹ : Fˣ) : F) * (e j b : F) * _ = _
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  have hu : ∀ j, u j ∈ upperUnipotent (B.size j) F := by
    intro j
    refine ⟨fun b c hcb => ?_, fun b => ?_⟩
    · rw [hentry]
      exact w.2.1 ((indexEquiv_lt_iff j c b).mpr hcb)
    · rw [hentry]
      exact w.2.2 _
  have hm : m = fun j => Iwasawa.diagonalUnits (e j) * u j := by
    funext j
    simp only [u, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  have hglob : globalDiagonal e = a := by
    funext x
    simp only [globalDiagonal, e]
    rw [Sigma.eta, Equiv.apply_symm_apply]
  have h1 : f ((Iwasawa.diagonalUnits a : Langlands.GeneralLinear N F) *
      (w : Langlands.GeneralLinear N F) * g) = f (B.leviEmbedding F m * g) := by
    change f ((p : Langlands.GeneralLinear N F) * g) = _
    rw [hpv, mul_assoc, hinv v hv]
  have h2 : f (B.leviEmbedding F m * g) = inducingCharacter B s m * slice B s f g m := by
    simp only [slice]
    rw [← mul_assoc, mul_inv_cancel₀ (inducingCharacter_ne_zero s m), one_mul]
  have h3 : slice B s f g 1 = f g := by
    simp only [slice, map_one, one_mul]
    rw [show inducingCharacter B s 1 = 1 from
      inducingCharacter_eq_one_of_upperUnipotent s fun i => one_mem _, inv_one, one_mul]
  rw [h1, h2, hm, hslice g e u hu, h3, ← hglob, principalSeriesCharacter_globalDiagonal hχ e]
  have hdu : (fun j => Iwasawa.diagonalUnits (e j) * u j) =
      (fun j => (Iwasawa.diagonalUnits (e j) : Langlands.GeneralLinear (B.size j) F)) * u := rfl
  rw [hdu, inducingCharacter_mul, inducingCharacter_eq_one_of_upperUnipotent s hu, mul_one,
    mul_assoc]

/-! ### Transfer data with source `I(δ, s)` -/

/-- The slice at `1` of a `K`-finite function is `K_M`-finite. -/
theorem finiteDimensional_slice_translates {h : Langlands.GeneralLinear N F → ℂ}
    (hfin : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : unitaryCompact F N =>
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) (k : Langlands.GeneralLinear N F)
        h))) :
    FiniteDimensional ℂ (Submodule.span ℂ
      (Set.range fun k : leviCompact F B => fun m => slice B s h 1 (m * (k : B.Levi F)))) := by
  refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span ℂ (Set.range
    fun k : unitaryCompact F N => Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F)
      (k : Langlands.GeneralLinear N F) h)).map (sliceLinear s 1)) ?_
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨q, rfl⟩
  refine ⟨_, Submodule.subset_span ⟨⟨_, leviEmbedding_mem_unitaryCompact_of_mem q.2⟩, rfl⟩, ?_⟩
  funext m
  simp only [sliceLinear_apply, slice, mul_one, map_mul, inducingCharacter_mul,
    inducingCharacter_eq_one s q.2]
  rfl

variable (s) in
/-- The transfer data with source `I(δ, s)_K` and block spaces `(δ_i)_{K_i}`, for blockwise maps
`L_i` into target spaces `V_i`. -/
def inducedTransferData (δ : Blocks F B)
    {V : ∀ i : Fin B.length, Submodule ℂ (Langlands.GeneralLinear (B.size i) F → ℂ)}
    (hV : ∀ i, ∀ v ∈ V i, ContMDiff (matrixModel F (B.size i)) 𝓘(ℝ, ℂ) ∞ v)
    (L : ∀ i : Fin B.length, (Langlands.GeneralLinear (B.size i) F → ℂ) →ₗ[ℂ]
      (Langlands.GeneralLinear (B.size i) F → ℂ))
    (hL : ∀ i, ∀ v ∈ (δ i).KFinite, L i v ∈ V i)
    (htr : ∀ i, ∀ v ∈ (δ i).KFinite, ∀ k ∈ unitaryCompact F (B.size i),
      L i (fun t => v (t * k)) = fun t => L i v (t * k))
    (hder : ∀ i, ∀ v ∈ (δ i).KFinite, ∀ Y : Matrix (Fin (B.size i)) (Fin (B.size i)) F,
      L i (rightDerivative (matrixModel F (B.size i)) Y v) =
        rightDerivative (matrixModel F (B.size i)) Y (L i v)) :
    TransferData F B s V where
  S := inducedKFinite δ s
  U i := (δ i).KFinite
  L := L
  smooth _ hh := hh.1.1
  translate _ hh _ hk := rightTranslation_mem_kFiniteFunctions _ _
    (fun k _ _ hf => rightTranslation_mem_inducedSpace hf k) hh hk
  derivative _ hh X := ⟨rightDerivative_mem_inducedSpace hh.1 X,
    rightDerivative_mem_kFiniteVectors (inducedSpace δ s) (unitaryCompact F N) (fun _ hf => hf.1)
      (fun k _ _ hf => rightTranslation_mem_inducedSpace hf k) hh X⟩
  invariant _ hh := (hh.1.2 []).1
  finite _ hh := (mem_kFiniteVectors_iff _ _ _).mp hh.2
  slice_mem _ hh := mem_leviSpan_kFinite ((hh.1.2 []).2 1)
    (finiteDimensional_slice_translates ((mem_kFiniteVectors_iff _ _ _).mp hh.2))
  smooth_U i v hv := (δ i).smooth v hv.1
  smooth_V := hV
  mem_L := hL
  translate_L := htr
  derivative_L := hder

end LeviTensor

end Langlands.NormalizedIntertwining.Archimedean
