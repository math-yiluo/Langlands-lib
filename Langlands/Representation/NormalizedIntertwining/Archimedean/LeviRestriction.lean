import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviPrincipalSeries
import Langlands.Covering.KazhdanPatterson.BlockUnipotentLifts

/-!
# Restriction of principal-series functions to the blocks of the Levi

Let `F = ℝ` or `ℂ` and `B` a block shape of `N`. The restriction of a function `f` on
`GL_N(F)` to the block `i` is `t ↦ χ_s(ι_i t)⁻¹ f(ι_i t)`, where `ι_i t ∈ M` has `t` in the
block `i` and `1` elsewhere. For a `K`-finite function of the principal series of `χ` whose
restrictions (and those of its `K`-translates) lie in spaces `U_i`, the slice at `1` lies in
the span of products of functions of the `U_i`. This gives transfer data whose source is a
space of `K`-finite principal-series functions. See the paired Markdown.
-/

noncomputable section

open Matrix
open scoped Manifold ContDiff NNReal Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

set_option backward.isDefEq.respectTransparency false

namespace LeviTensor

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

/-! ### The block inclusion -/

/-- `ι_i t = (1, …, t, …, 1) ∈ M`, with `t` in the block `i`. -/
abbrev blockSingle (i : Fin B.length) (t : Langlands.GeneralLinear (B.size i) F) : B.Levi F :=
  Pi.mulSingle (M := fun j : Fin B.length => Langlands.GeneralLinear (B.size j) F) i t

theorem blockSingle_same (i : Fin B.length) (t : Langlands.GeneralLinear (B.size i) F) :
    blockSingle i t i = t :=
  Pi.mulSingle_eq_same _ _

theorem blockSingle_ne {i j : Fin B.length} (h : j ≠ i) (t : Langlands.GeneralLinear (B.size i) F) :
    blockSingle i t j = 1 :=
  Pi.mulSingle_eq_of_ne h _

theorem blockSingle_mul (i : Fin B.length) (t t' : Langlands.GeneralLinear (B.size i) F) :
    blockSingle i (t * t') = blockSingle i t * blockSingle i t' :=
  Pi.mulSingle_mul _ _ _

theorem blockSingle_mem_leviCompact {i : Fin B.length} {k : Langlands.GeneralLinear (B.size i) F}
    (hk : k ∈ unitaryCompact F (B.size i)) : blockSingle i k ∈ leviCompact F B := by
  rw [leviCompact, Subgroup.mem_pi]
  intro j _
  by_cases hj : j = i
  · subst hj
    rw [blockSingle_same]
    exact hk
  · rw [blockSingle_ne hj]
    exact one_mem _

theorem detCharacter_neg (n : ℕ) (z : ℂ) (g : Langlands.GeneralLinear n F) :
    detCharacter F n (-z) g = (detCharacter F n z g)⁻¹ :=
  Complex.cpow_neg _ _

theorem inducingCharacter_blockSingle (s : Fin B.length → ℂ) (i : Fin B.length)
    (t : Langlands.GeneralLinear (B.size i) F) :
    inducingCharacter B s (blockSingle i t) =
      detCharacter F (B.size i) (s i + (blockHalfExponent B.size i : ℂ)) t := by
  rw [inducingCharacter_eq_prodFun]
  simp only [prodFun]
  rw [Finset.prod_eq_single i (fun j _ hj => by
      rw [blockSingle_ne hj]
      exact detCharacter_eq_one_of_det _ (by simp))
    (fun h => absurd (Finset.mem_univ i) h), blockSingle_same]

/-- The matrix of `ι_i(X)` for every matrix `X`: `X` in the block `i`, the identity in the
other diagonal blocks. -/
def blockInclusionMatrix (i : Fin B.length) (X : Matrix (Fin (B.size i)) (Fin (B.size i)) F) :
    Matrix (Fin N) (Fin N) F :=
  Matrix.reindex B.indexEquiv B.indexEquiv (Matrix.blockDiagonal'
    (Function.update (fun j => (1 : Matrix (Fin (B.size j)) (Fin (B.size j)) F)) i X))

theorem blockInclusionMatrix_val (i : Fin B.length) (t : Langlands.GeneralLinear (B.size i) F) :
    blockInclusionMatrix i (t : Matrix (Fin (B.size i)) (Fin (B.size i)) F) =
      (B.leviEmbedding F (blockSingle i t) : Matrix (Fin N) (Fin N) F) := by
  have hfam : Function.update (fun j => (1 : Matrix (Fin (B.size j)) (Fin (B.size j)) F)) i
      (t : Matrix (Fin (B.size i)) (Fin (B.size i)) F) =
        fun j => ((blockSingle i t j : Langlands.GeneralLinear (B.size j) F) :
          Matrix (Fin (B.size j)) (Fin (B.size j)) F) := by
    funext j
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, blockSingle_same]
    · rw [Function.update_of_ne hj, blockSingle_ne hj, Units.val_one]
  ext x y
  rw [blockInclusionMatrix, hfam]
  rfl

theorem contDiff_blockInclusionMatrix (i : Fin B.length) :
    ContDiff ℝ ∞ (blockInclusionMatrix (F := F) (B := B) i) := by
  rw [← contDiffOn_univ]
  refine contDiffOn_matrix_of_entries fun x y => ?_
  rw [contDiffOn_univ]
  obtain ⟨⟨j, a⟩, rfl⟩ := B.indexEquiv.surjective x
  obtain ⟨⟨k, b⟩, rfl⟩ := B.indexEquiv.surjective y
  simp only [blockInclusionMatrix, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply]
  by_cases hjk : j = k
  · subst hjk
    simp only [Matrix.blockDiagonal'_apply_eq]
    by_cases hji : j = i
    · subst hji
      simp only [Function.update_self]
      exact contDiff_matrixEntry a b
    · simp only [Function.update_of_ne hji]
      exact contDiff_const
  · simp only [Matrix.blockDiagonal'_apply_ne _ _ _ hjk]
    exact contDiff_const

/-- `t ↦ f(ι_i t)` is smooth for smooth `f`. -/
theorem contMDiff_comp_blockSingle (i : Fin B.length) {f : Langlands.GeneralLinear N F → ℂ}
    (hf : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f) :
    ContMDiff (matrixModel F (B.size i)) 𝓘(ℝ, ℂ) ∞
      (fun t => f (B.leviEmbedding F (blockSingle i t))) := by
  refine contMDiff_of_contDiffOn (ψ := fun X => unitsExtension f (blockInclusionMatrix i X)) ?_
    fun t => ?_
  · refine (contDiffOn_unitsExtension hf).comp (contDiff_blockInclusionMatrix i).contDiffOn ?_
    intro X hX
    obtain ⟨u, rfl⟩ := hX
    change IsUnit (blockInclusionMatrix i (u : Matrix (Fin (B.size i)) (Fin (B.size i)) F))
    rw [blockInclusionMatrix_val i u]
    exact Units.isUnit _
  · rw [blockInclusionMatrix_val, unitsExtension_val]

/-! ### Block restriction -/

variable (s : Fin B.length → ℂ)

/-- The restriction of `f` to the block `i`: `t ↦ slice_1 f (ι_i t) = χ_s(ι_i t)⁻¹ f(ι_i t)`. -/
def blockRestriction (i : Fin B.length) :
    (Langlands.GeneralLinear N F → ℂ) →ₗ[ℂ] (Langlands.GeneralLinear (B.size i) F → ℂ) where
  toFun f t := slice B s f 1 (blockSingle i t)
  map_add' f₁ f₂ := by
    funext t
    simp only [slice, Pi.add_apply]
    ring
  map_smul' c f := by
    funext t
    simp only [slice, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem blockRestriction_apply (i : Fin B.length) (f : Langlands.GeneralLinear N F → ℂ)
    (t : Langlands.GeneralLinear (B.size i) F) :
    blockRestriction s i f t = slice B s f 1 (blockSingle i t) :=
  rfl

theorem blockRestriction_eq (i : Fin B.length) (f : Langlands.GeneralLinear N F → ℂ) :
    blockRestriction s i f = fun t =>
      detCharacter F (B.size i) (-(s i + (blockHalfExponent B.size i : ℂ))) t *
        f (B.leviEmbedding F (blockSingle i t)) := by
  funext t
  rw [blockRestriction_apply, slice, inducingCharacter_blockSingle, mul_one, detCharacter_neg]

theorem contMDiff_blockRestriction (i : Fin B.length) {f : Langlands.GeneralLinear N F → ℂ}
    (hf : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f) :
    ContMDiff (matrixModel F (B.size i)) 𝓘(ℝ, ℂ) ∞ (blockRestriction s i f) := by
  rw [blockRestriction_eq]
  exact contMDiff_mul_fun (contMDiff_detCharacter _ _) (contMDiff_comp_blockSingle i hf)

/-- Right translation by `k ∈ K_i` commutes with block restriction. -/
theorem rightTranslation_blockRestriction (i : Fin B.length) (f : Langlands.GeneralLinear N F → ℂ)
    {k : Langlands.GeneralLinear (B.size i) F} (hk : k ∈ unitaryCompact F (B.size i)) :
    Whittaker.rightTranslation ℂ (Langlands.GeneralLinear (B.size i) F) k
        (blockRestriction s i f) =
      blockRestriction s i (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F)
        (B.leviEmbedding F (blockSingle i k)) f) := by
  funext t
  change blockRestriction s i f (t * k) = _
  simp only [blockRestriction_apply, slice, mul_one, blockSingle_mul, map_mul,
    inducingCharacter_mul, inducingCharacter_eq_one s (blockSingle_mem_leviCompact hk)]
  rfl

/-- The right `K_i`-translates of the restriction of a `K`-finite function span a
finite-dimensional space. -/
theorem finiteDimensional_blockRestriction_translates (i : Fin B.length)
    {h : Langlands.GeneralLinear N F → ℂ}
    (hfin : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : unitaryCompact F N =>
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) (k : Langlands.GeneralLinear N F)
        h))) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : unitaryCompact F (B.size i) =>
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear (B.size i) F)
        (k : Langlands.GeneralLinear (B.size i) F) (blockRestriction s i h))) := by
  refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span ℂ (Set.range
    fun k : unitaryCompact F N => Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F)
      (k : Langlands.GeneralLinear N F) h)).map (blockRestriction s i)) ?_
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨k, rfl⟩
  refine ⟨_, Submodule.subset_span ⟨⟨_, leviEmbedding_mem_unitaryCompact_of_mem
    (blockSingle_mem_leviCompact k.2)⟩, rfl⟩, ?_⟩
  exact (rightTranslation_blockRestriction s i h k.2).symm

/-! ### Restrictions of principal-series functions -/

variable {χ : ℕ → Fˣ → ℂ} {χb : ∀ _ : Fin B.length, ℕ → Fˣ → ℂ}

omit [RCLike F] in
theorem principalSeriesCharacter_one' {F : Type} [RCLike F] (n : ℕ) {c : ℕ → Fˣ → ℂ}
    (hc : ∀ a : Fin n, c a 1 = 1) : principalSeriesCharacter F n c 1 = 1 := by
  simp only [principalSeriesCharacter, Pi.one_apply, hc, Units.val_one, norm_one, one_pow,
    Complex.ofReal_one, Complex.one_cpow, mul_one, Finset.prod_const_one]

theorem positionCharacter_one
    (hχ : ∀ (i : Fin B.length) (a : Fin (B.size i)) (x : Fˣ),
      χ (B.indexEquiv ⟨i, a⟩) x = χb i a x * ((‖(x : F)‖ ^ Module.finrank ℝ F : ℝ) : ℂ) ^ s i)
    (hχb : ∀ (j : Fin B.length) (a : Fin (B.size j)), χb j a 1 = 1) (p : Fin N) : χ p 1 = 1 := by
  obtain ⟨⟨i, a⟩, rfl⟩ := B.indexEquiv.surjective p
  rw [hχ, hχb]
  simp

/-- Principal-series functions of characters trivial at `1` are left invariant under upper
unipotent elements. -/
theorem apply_upperUnipotent_mul (hχ1 : ∀ p : Fin N, χ p 1 = 1) {f : Langlands.GeneralLinear N F → ℂ}
    (hf : f ∈ principalSeries F N χ) {u : Langlands.GeneralLinear N F}
    (hu : u ∈ upperUnipotent N F) (g : Langlands.GeneralLinear N F) : f (u * g) = f g := by
  have h := hf.2 1 ⟨u, hu⟩ g
  rwa [map_one, one_mul, principalSeriesCharacter_one' N hχ1, one_mul] at h

variable {s}

/-- **Restrictions of principal-series functions.** The block restriction maps `PS(χ)` to the
block principal series `PS(χb_i)`. -/
theorem blockRestriction_mem_principalSeries
    (hχ : ∀ (i : Fin B.length) (a : Fin (B.size i)) (x : Fˣ),
      χ (B.indexEquiv ⟨i, a⟩) x = χb i a x * ((‖(x : F)‖ ^ Module.finrank ℝ F : ℝ) : ℂ) ^ s i)
    (hχb : ∀ (j : Fin B.length) (a : Fin (B.size j)), χb j a 1 = 1)
    {f : Langlands.GeneralLinear N F → ℂ} (hf : f ∈ principalSeries F N χ) (i : Fin B.length) :
    blockRestriction s i f ∈ principalSeries F (B.size i) (χb i) := by
  refine ⟨contMDiff_blockRestriction s i hf.1, fun a u t => ?_⟩
  let e : ∀ j : Fin B.length, Fin (B.size j) → Fˣ :=
    Pi.mulSingle (M := fun j : Fin B.length => Fin (B.size j) → Fˣ) i a
  have hu : ∀ j, blockSingle i (u : Langlands.GeneralLinear (B.size i) F) j ∈
      upperUnipotent (B.size j) F := by
    intro j
    by_cases hj : j = i
    · subst hj
      rw [blockSingle_same]
      exact u.2
    · rw [blockSingle_ne hj]
      exact one_mem _
  have key := slice_leviBorel hχ hf 1 e hu (blockSingle i t)
  have h1 : (fun j => Iwasawa.diagonalUnits (e j) *
      blockSingle i (u : Langlands.GeneralLinear (B.size i) F) j) * blockSingle i t =
        blockSingle i ((Iwasawa.diagonalUnits a : Langlands.GeneralLinear (B.size i) F) *
          (u : Langlands.GeneralLinear (B.size i) F) * t) := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp only [Pi.mul_apply, e, Pi.mulSingle_eq_same]
    · simp only [Pi.mul_apply, blockSingle_ne hj, e, Pi.mulSingle_eq_of_ne hj, map_one, mul_one]
  have h2 : ∏ j, principalSeriesCharacter F (B.size j) (χb j) (e j) =
      principalSeriesCharacter F (B.size i) (χb i) a := by
    rw [Finset.prod_eq_single i (fun j _ hj => by
        simp only [e, Pi.mulSingle_eq_of_ne hj]
        exact principalSeriesCharacter_one' _ (hχb j))
      (fun h => absurd (Finset.mem_univ i) h)]
    simp only [e, Pi.mulSingle_eq_same]
  rw [h1, h2] at key
  simpa only [blockRestriction_apply] using key

/-! ### Slices from block restrictions -/

/-- Every element of `M` with one block varying factors as a Borel element of `M` (with
trivial block `i`), the varying block, and an element of `K_M` (with trivial block `i`). -/
theorem exists_update_eq (m : B.Levi F) (i : Fin B.length) :
    ∃ (e : ∀ j : Fin B.length, Fin (B.size j) → Fˣ) (u k : B.Levi F),
      (∀ j, u j ∈ upperUnipotent (B.size j) F) ∧ k ∈ leviCompact F B ∧
        ∀ t, Function.update m i t =
          (fun j => Iwasawa.diagonalUnits (e j) * u j) * (blockSingle i t * k) := by
  classical
  choose a u k hk hm using fun j =>
    PrincipalSeries.exists_diagonalUnits_mul_upperUnipotent_mul_unitaryCompact (m j)
  refine ⟨Function.update a i 1,
    Function.update (fun j => (u j : Langlands.GeneralLinear (B.size j) F)) i 1,
    Function.update k i 1, fun j => ?_, ?_, fun t => ?_⟩
  · by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      exact one_mem _
    · rw [Function.update_of_ne hj]
      exact (u j).2
  · rw [leviCompact, Subgroup.mem_pi]
    intro j _
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      exact one_mem _
    · rw [Function.update_of_ne hj]
      exact hk j
  · funext j
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self, Pi.mul_apply, blockSingle_same, map_one, one_mul,
        mul_one]
    · simp only [Function.update_of_ne hj, Pi.mul_apply, blockSingle_ne hj, one_mul]
      exact hm j

theorem slice_update_eq
    (hχ : ∀ (i : Fin B.length) (a : Fin (B.size i)) (x : Fˣ),
      χ (B.indexEquiv ⟨i, a⟩) x = χb i a x * ((‖(x : F)‖ ^ Module.finrank ℝ F : ℝ) : ℂ) ^ s i)
    {f : Langlands.GeneralLinear N F → ℂ} (hf : f ∈ principalSeries F N χ) {m : B.Levi F}
    {i : Fin B.length} {e : ∀ j : Fin B.length, Fin (B.size j) → Fˣ} {u k : B.Levi F}
    (hu : ∀ j, u j ∈ upperUnipotent (B.size j) F) (hk : k ∈ leviCompact F B)
    (hmk : ∀ t, Function.update m i t =
      (fun j => Iwasawa.diagonalUnits (e j) * u j) * (blockSingle i t * k)) :
    (fun t => slice B s f 1 (Function.update m i t)) =
      (∏ j, principalSeriesCharacter F (B.size j) (χb j) (e j)) •
        blockRestriction s i (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F)
          (B.leviEmbedding F k) f) := by
  funext t
  rw [hmk, slice_leviBorel hχ hf 1 e hu, Pi.smul_apply, smul_eq_mul, blockRestriction_apply]
  congr 1
  simp only [slice, mul_one, map_mul, inducingCharacter_mul, inducingCharacter_eq_one s hk]
  rfl

/-- **Slices from block restrictions.** If the block restrictions of the `K`-translates of a
`K`-finite function `h ∈ PS(χ)` lie in spaces `U_i`, then `slice_1 h ∈ leviSpan U`. -/
theorem slice_mem_leviSpan_of_blockRestriction
    (hχ : ∀ (i : Fin B.length) (a : Fin (B.size i)) (x : Fˣ),
      χ (B.indexEquiv ⟨i, a⟩) x = χb i a x * ((‖(x : F)‖ ^ Module.finrank ℝ F : ℝ) : ℂ) ^ s i)
    {U : ∀ i : Fin B.length, Submodule ℂ (Langlands.GeneralLinear (B.size i) F → ℂ)}
    {h : Langlands.GeneralLinear N F → ℂ} (hh : h ∈ principalSeries F N χ)
    (hfin : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : unitaryCompact F N =>
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) (k : Langlands.GeneralLinear N F)
        h)))
    (hU : ∀ i, ∀ k ∈ unitaryCompact F N,
      blockRestriction s i (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) k h) ∈ U i) :
    slice B s h 1 ∈ leviSpan U := by
  set W := Submodule.span ℂ (Set.range fun k : unitaryCompact F N =>
    Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) (k : Langlands.GeneralLinear N F) h)
    with hWdef
  let A : ∀ i : Fin B.length, Submodule ℂ (Langlands.GeneralLinear (B.size i) F → ℂ) :=
    fun i => W.map (blockRestriction s i)
  have hA : ∀ i, FiniteDimensional ℂ (A i) := fun i => inferInstance
  have hAU : ∀ i, A i ≤ U i := by
    intro i
    refine Submodule.map_span_le _ _ _ |>.mpr ?_
    rintro _ ⟨k, rfl⟩
    exact hU i k k.2
  refine leviSpan_mono hAU (mem_leviSpan_of_partial (A := A) fun m i => ?_)
  obtain ⟨e, u, k, hu, hk, hmk⟩ := exists_update_eq m i
  rw [slice_update_eq hχ hh hu hk hmk]
  exact Submodule.smul_mem _ _ (Submodule.mem_map_of_mem (Submodule.subset_span
    ⟨⟨_, leviEmbedding_mem_unitaryCompact_of_mem hk⟩, rfl⟩))

variable (s) in
/-- Transfer data whose source is a space `S` of `K`-finite principal-series functions, stable
under `K` and right derivatives, with block spaces `U_i` containing the block restrictions
of the functions of `S`. -/
def restrictionTransferData
    (hχ : ∀ (i : Fin B.length) (a : Fin (B.size i)) (x : Fˣ),
      χ (B.indexEquiv ⟨i, a⟩) x = χb i a x * ((‖(x : F)‖ ^ Module.finrank ℝ F : ℝ) : ℂ) ^ s i)
    (hχb : ∀ (j : Fin B.length) (a : Fin (B.size j)), χb j a 1 = 1)
    (S : Submodule ℂ (Langlands.GeneralLinear N F → ℂ))
    (hS : ∀ h ∈ S, h ∈ principalSeries F N χ)
    (hfin : ∀ h ∈ S, FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : unitaryCompact F N =>
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) (k : Langlands.GeneralLinear N F)
        h)))
    (htr : ∀ h ∈ S, ∀ k ∈ unitaryCompact F N,
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) k h ∈ S)
    (hder : ∀ h ∈ S, ∀ X : Matrix (Fin N) (Fin N) F, rightDerivative (matrixModel F N) X h ∈ S)
    (U : ∀ i : Fin B.length, Submodule ℂ (Langlands.GeneralLinear (B.size i) F → ℂ))
    (hU : ∀ i, ∀ h ∈ S, blockRestriction s i h ∈ U i)
    (hsmU : ∀ i, ∀ v ∈ U i, ContMDiff (matrixModel F (B.size i)) 𝓘(ℝ, ℂ) ∞ v)
    {V : ∀ i : Fin B.length, Submodule ℂ (Langlands.GeneralLinear (B.size i) F → ℂ)}
    (hV : ∀ i, ∀ v ∈ V i, ContMDiff (matrixModel F (B.size i)) 𝓘(ℝ, ℂ) ∞ v)
    (L : ∀ i : Fin B.length, (Langlands.GeneralLinear (B.size i) F → ℂ) →ₗ[ℂ]
      (Langlands.GeneralLinear (B.size i) F → ℂ))
    (hL : ∀ i, ∀ v ∈ U i, L i v ∈ V i)
    (htrL : ∀ i, ∀ v ∈ U i, ∀ k ∈ unitaryCompact F (B.size i),
      L i (fun t => v (t * k)) = fun t => L i v (t * k))
    (hderL : ∀ i, ∀ v ∈ U i, ∀ Y : Matrix (Fin (B.size i)) (Fin (B.size i)) F,
      L i (rightDerivative (matrixModel F (B.size i)) Y v) =
        rightDerivative (matrixModel F (B.size i)) Y (L i v)) :
    TransferData F B s V where
  S := S
  U := U
  L := L
  smooth h hh := (hS h hh).1
  translate h hh k hk := htr h hh k hk
  derivative h hh X := hder h hh X
  invariant h hh _ hu g := apply_upperUnipotent_mul (positionCharacter_one s hχ hχb) (hS h hh)
    (BlockShape.unipotentSubgroup_le_upperUnipotent B hu) g
  finite h hh := hfin h hh
  slice_mem h hh := slice_mem_leviSpan_of_blockRestriction hχ (hS h hh) (hfin h hh)
    fun i k hk => hU i _ (htr h hh k hk)
  smooth_U := hsmU
  smooth_V := hV
  mem_L := hL
  translate_L := htrL
  derivative_L := hderL

end LeviTensor

end Langlands.NormalizedIntertwining.Archimedean
