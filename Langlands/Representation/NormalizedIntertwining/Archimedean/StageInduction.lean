import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactRestriction
import Langlands.Representation.NormalizedIntertwining.Archimedean.StageTensor
import Langlands.Global.ArchimedeanBlockCompactLevi
import Langlands.Representation.Parabolic.FlattenedJacquetComparisonProof

/-!
# Induction in stages for archimedean block induction: the induced map

For a block shape `C` of `N`, a coarse parameter `z ∈ ℂ^{C.length}` and a linear map `L` on
functions on the block Levi `M_C`, `Stages.stageMap C z L` sends a function `f` on `GL_N(F)`
to the function `q κ ↦ χ_{C,z}(m_q) · L(slice of f at κ)(m_q)`, `q` in the upper block parabolic
with Levi part `m_q` and `κ` unitary. For `L = ⊗_i T_i` this is the induction of `⊗_i T_i`
from the parabolic of `C`. This file proves the formula for every Iwasawa factorization,
compact equivariance, and its behaviour for a refinement `D` of `C`: the slices along the
flattened shape and invariance under the flattened unipotent radical. See the paired
Markdown.
-/

noncomputable section

open scoped NNReal

namespace Langlands.NormalizedIntertwining.Archimedean.Stages

open Langlands.GeneralLinear Langlands.Archimedean
open Langlands.Global.ArchimedeanCompactBlocks
open Langlands.Geometric (BlockRefinement)

variable {F : Type} [RCLike F] {N : ℕ} (C : BlockShape N)

/-! ### Characters -/

/-- The determinant of a unitary matrix has absolute value `1`. -/
theorem normalizedDeterminantAbs_of_mem {n : ℕ} {g : Langlands.GeneralLinear n F}
    (hg : g ∈ unitaryCompact F n) : normalizedDeterminantAbs F n g = 1 := by
  apply Units.ext
  apply NNReal.eq
  rw [normalizedDeterminantAbs_apply]
  have h : ‖Matrix.det (g : Matrix (Fin n) (Fin n) F)‖ = 1 :=
    CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary hg)
  simp [h]

/-- The determinant of an upper block parabolic element is the product of the determinants of
its diagonal blocks. -/
theorem determinant_parabolic {R : Type*} [CommRing R] {n : ℕ} (B : BlockShape n)
    (g : B.parabolic R) :
    determinant g.val = ∏ i, determinant (B.leviProjection R g i) := by
  let M : Matrix B.Index B.Index R := g.val.val.submatrix B.indexEquiv B.indexEquiv
  have hM : M.BlockTriangular Sigma.fst := g.property
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.val_det_apply, ← Matrix.det_submatrix_equiv_self B.indexEquiv]
  change M.det = _
  rw [hM.det_fintype, Units.coe_prod]
  apply Finset.prod_congr rfl
  intro i _
  let e : Fin (B.size i) ≃ {a : B.Index // a.1 = i} :=
    Equiv.ofBijective (fun a => ⟨⟨i, a⟩, rfl⟩) (by
      constructor
      · intro a b h
        exact Sigma.mk.inj_iff.mp (congrArg Subtype.val h) |>.2 |> eq_of_heq
      · rintro ⟨⟨j, a⟩, h⟩
        dsimp only at h
        subst j
        exact ⟨a, rfl⟩)
  rw [← Matrix.det_submatrix_equiv_self e]
  rfl

/-- Elements of the unipotent radical have determinant `1`. -/
theorem determinant_of_mem_unipotent {n : ℕ} (B : BlockShape n) {u : Langlands.GeneralLinear n F}
    (hu : u ∈ B.unipotentSubgroup F) : determinant u = 1 := by
  obtain ⟨h, hh, rfl⟩ := hu
  change determinant h.val = 1
  rw [determinant_parabolic B h]
  have h1 : B.leviProjection F h = 1 := hh
  simp [h1]

theorem inducingCharacter_mul (z : Fin C.length → ℂ) (m m' : C.Levi F) :
    inducingCharacter C z (m * m') = inducingCharacter C z m * inducingCharacter C z m' := by
  unfold inducingCharacter
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact congrArg Units.val (map_mul (Shahidi.complexPower (normalizedDeterminantAbs F (C.size i))
    (z i + (blockHalfExponent C.size i : ℂ))) (m i) (m' i))

/-- The inducing character is trivial on Levi elements whose blocks have determinants of
absolute value `1`. -/
theorem inducingCharacter_eq_one (z : Fin C.length → ℂ) (k : C.Levi F)
    (hk : ∀ i, normalizedDeterminantAbs F (C.size i) (k i) = 1) :
    inducingCharacter C z k = 1 := by
  unfold inducingCharacter
  refine Finset.prod_eq_one fun i _ => ?_
  rw [hk i]
  simp

theorem inducingCharacter_of_compact (z : Fin C.length → ℂ) (k : C.Levi F)
    (hk : ∀ i, k i ∈ unitaryCompact F (C.size i)) : inducingCharacter C z k = 1 :=
  inducingCharacter_eq_one C z k fun i => normalizedDeterminantAbs_of_mem (hk i)

theorem inducingCharacter_of_unipotent {D : BlockRefinement C} (z : Fin C.length → ℂ)
    (n : C.Levi F) (hn : ∀ i, n i ∈ (D i).unipotentSubgroup F) : inducingCharacter C z n = 1 :=
  inducingCharacter_eq_one C z n fun i => by
    simp [normalizedDeterminantAbs, determinant_of_mem_unipotent (D i) (hn i)]

/-! ### Slices -/

/-- The slice at `g` as a linear map of the function. -/
def sliceMap (z : Fin C.length → ℂ) (g : Langlands.GeneralLinear N F) :
    (Langlands.GeneralLinear N F → ℂ) →ₗ[ℂ] (C.Levi F → ℂ) where
  toFun f := slice C z f g
  map_add' f₁ f₂ := by
    funext m
    simp [slice, mul_add]
  map_smul' c f := by
    funext m
    simp only [slice, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The slice at `ι(k) g`, for `k` in the compact part of the Levi, is the right translate by
`k` of the slice at `g`. -/
theorem slice_leviEmbedding_mul (z : Fin C.length → ℂ) (f : Langlands.GeneralLinear N F → ℂ)
    (k : C.Levi F) (hk : ∀ i, k i ∈ unitaryCompact F (C.size i))
    (g : Langlands.GeneralLinear N F) :
    slice C z f (C.leviEmbedding F k * g) = fun m => slice C z f g (m * k) := by
  funext m
  simp only [slice, map_mul, mul_assoc, inducingCharacter_mul,
    inducingCharacter_of_compact C z k hk, mul_one]

theorem slice_mul_right (z : Fin C.length → ℂ) (f : Langlands.GeneralLinear N F → ℂ)
    (g k : Langlands.GeneralLinear N F) :
    slice C z f (g * k) = slice C z (fun x => f (x * k)) g := by
  funext m
  simp only [slice, mul_assoc]

/-! ### The induced map -/

/-- The parabolic factor of a chosen factorization `g = q κ`, `q` in the upper block parabolic
and `κ` unitary. -/
def iwasawaParabolic (g : Langlands.GeneralLinear N F) : C.parabolic F :=
  (exists_parabolic_mul_unitary (B := C) g).choose

/-- The unitary factor of the chosen factorization `g = q κ`. -/
def iwasawaCompact (g : Langlands.GeneralLinear N F) : unitaryCompact F N :=
  (exists_parabolic_mul_unitary (B := C) g).choose_spec.choose

theorem iwasawa_eq (g : Langlands.GeneralLinear N F) :
    g = (iwasawaParabolic C g : Langlands.GeneralLinear N F) *
      (iwasawaCompact C g : Langlands.GeneralLinear N F) :=
  (exists_parabolic_mul_unitary (B := C) g).choose_spec.choose_spec

/-- The induced map: `f ↦ (q κ ↦ χ_{C,z}(m_q) · L(slice of f at κ)(m_q))`, computed with the
chosen factorization `g = q κ`. -/
def stageMap (z : Fin C.length → ℂ) (L : (C.Levi F → ℂ) →ₗ[ℂ] (C.Levi F → ℂ)) :
    (Langlands.GeneralLinear N F → ℂ) →ₗ[ℂ] (Langlands.GeneralLinear N F → ℂ) where
  toFun f g := inducingCharacter C z (C.leviProjection F (iwasawaParabolic C g)) *
    L (sliceMap C z (iwasawaCompact C g) f) (C.leviProjection F (iwasawaParabolic C g))
  map_add' f₁ f₂ := by
    funext g
    simp only [map_add, Pi.add_apply, mul_add]
  map_smul' c f := by
    funext g
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- `L` commutes with right translation by compact Levi elements on the slices of `f` at unitary
points. -/
def IsSliceEquivariant (z : Fin C.length → ℂ) (L : (C.Levi F → ℂ) →ₗ[ℂ] (C.Levi F → ℂ))
    (f : Langlands.GeneralLinear N F → ℂ) : Prop :=
  ∀ κ : Langlands.GeneralLinear N F, κ ∈ unitaryCompact F N →
    ∀ k : C.Levi F, (∀ i, k i ∈ unitaryCompact F (C.size i)) →
      L (fun m => slice C z f κ (m * k)) = fun m => L (slice C z f κ) (m * k)

variable {C}

/-- **The formula of the induced map** for every factorization `q κ`. -/
theorem stageMap_apply {z : Fin C.length → ℂ} {L : (C.Levi F → ℂ) →ₗ[ℂ] (C.Levi F → ℂ)}
    {f : Langlands.GeneralLinear N F → ℂ} (hf : IsSliceEquivariant C z L f) (q : C.parabolic F)
    {κ : Langlands.GeneralLinear N F} (hκ : κ ∈ unitaryCompact F N) :
    stageMap C z L f ((q : Langlands.GeneralLinear N F) * κ) =
      inducingCharacter C z (C.leviProjection F q) *
        L (slice C z f κ) (C.leviProjection F q) := by
  set g := (q : Langlands.GeneralLinear N F) * κ with hg_def
  set q' := iwasawaParabolic C g
  set κ' := iwasawaCompact C g
  have hg : (q' : Langlands.GeneralLinear N F) * κ' = q * κ := (iwasawa_eq C g).symm
  let p : C.parabolic F := q'⁻¹ * q
  have hp : (p : Langlands.GeneralLinear N F) = κ' * κ⁻¹ := by
    change (q' : Langlands.GeneralLinear N F)⁻¹ * q = κ' * κ⁻¹
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hg, mul_inv_cancel_right]
  have hpK : (p : Langlands.GeneralLinear N F) ∈ unitaryCompact F N := by
    rw [hp]
    exact mul_mem κ'.2 (inv_mem hκ)
  set k := C.leviProjection F p
  have hk : ∀ i, k i ∈ unitaryCompact F (C.size i) := fun i =>
    (compactLeviProjection F C p hpK i).2
  have hpk : C.leviEmbedding F k = p :=
    congrArg Subtype.val (compactLeviEmbedding_projection F C p hpK)
  have hκ' : (κ' : Langlands.GeneralLinear N F) = C.leviEmbedding F k * κ := by
    rw [hpk, hp, inv_mul_cancel_right]
  have hq : C.leviProjection F q = C.leviProjection F q' * k := by
    rw [← map_mul]
    congr 1
    simp [p]
  change inducingCharacter C z (C.leviProjection F q') *
    L (slice C z f κ') (C.leviProjection F q') = _
  rw [hκ', slice_leviEmbedding_mul C z f k hk, hf κ hκ k hk, hq, inducingCharacter_mul,
    inducingCharacter_of_compact C z k hk, mul_one]

/-- **Compact equivariance**: right translation by a unitary `k₀` commutes with the induced
map. -/
theorem stageMap_mul_compact {z : Fin C.length → ℂ} {L : (C.Levi F → ℂ) →ₗ[ℂ] (C.Levi F → ℂ)}
    {f : Langlands.GeneralLinear N F → ℂ} (hf : IsSliceEquivariant C z L f)
    (g : Langlands.GeneralLinear N F) {k₀ : Langlands.GeneralLinear N F}
    (hk₀ : k₀ ∈ unitaryCompact F N) :
    stageMap C z L f (g * k₀) = stageMap C z L (fun x => f (x * k₀)) g := by
  conv_lhs => rw [iwasawa_eq C g, mul_assoc]
  rw [stageMap_apply hf _ (mul_mem (iwasawaCompact C g).2 hk₀), slice_mul_right]
  rfl

/-! ### A refinement of the coarse shape -/

section Flatten

variable (D : BlockRefinement C)

/-- An element of the flattened Levi as an element of the coarse Levi: its blocks are the
block diagonal matrices of the refinement. -/
abbrev coarseLevi (x : (C.flatten D).Levi F) : C.Levi F :=
  (Geometric.flattenedLeviEquiv F C D x).val

theorem coarseLevi_apply (x : (C.flatten D).Levi F) (i : Fin C.length) :
    coarseLevi D x i = (D i).leviEmbedding F (Geometric.flattenedLeviProductEquiv F C D x i) :=
  rfl

theorem leviEmbedding_coarseLevi (x : (C.flatten D).Levi F) :
    C.leviEmbedding F (coarseLevi D x) = (C.flatten D).leviEmbedding F x :=
  Geometric.flattenedLeviEquiv_embedding F C D x

/-- The flattened unipotent radical: parabolic for `C`, with Levi blocks in the unipotent
radicals of the refinement. -/
theorem mem_flatten_unipotentSubgroup_iff (u : Langlands.GeneralLinear N F) :
    u ∈ (C.flatten D).unipotentSubgroup F ↔
      ∃ hu : u ∈ C.parabolic F, ∀ i, C.leviProjection F ⟨u, hu⟩ i ∈ (D i).unipotentSubgroup F := by
  rw [← Parabolic.flattenedUnipotentComparison F N C D]
  change u ∈ Parabolic.leviPreimage F C (Geometric.refinedUnipotent F C D) ↔ _
  rw [Parabolic.mem_leviPreimage_iff]
  simp only [Geometric.mem_refinedUnipotent]

/-- Sums of block sizes of the flattened shape over a set of blocks. -/
theorem sum_flatten_size_filter (p : ((i : Fin C.length) × Fin (D i).length) → Prop)
    [DecidablePred p] :
    ∑ k ∈ Finset.univ.filter (fun k => p ((C.flattenBlockEquiv D).symm k)),
        (C.flatten D).size k =
      ∑ i, ∑ j ∈ Finset.univ.filter (fun j => p ⟨i, j⟩), (D i).size j := by
  calc _ = ∑ q : (i : Fin C.length) × Fin (D i).length,
        if p q then (D q.1).size q.2 else 0 := by
        rw [Finset.sum_filter]
        exact Fintype.sum_equiv (C.flattenBlockEquiv D).symm _ _ fun k => rfl
    _ = _ := by
        rw [Fintype.sum_sigma]
        simp only [Finset.sum_filter]

theorem sum_lex (i : Fin C.length) (r : Fin C.length → Prop) [DecidablePred r] (hr : ¬ r i)
    (t : ℕ → Prop) [DecidablePred t] :
    ∑ i', ∑ j' ∈ Finset.univ.filter (fun j' : Fin (D i').length => r i' ∨ (i' = i ∧ t j'.val)),
        (D i').size j' =
      ∑ i' ∈ Finset.univ.filter r, C.size i' +
        ∑ j' ∈ Finset.univ.filter (fun j' : Fin (D i).length => t j'.val), (D i).size j' := by
  rw [Fintype.sum_eq_add_sum_compl i, add_comm]
  congr 1
  · have h : ∀ i' ∈ ({i}ᶜ : Finset (Fin C.length)),
        ∑ j' ∈ Finset.univ.filter (fun j' : Fin (D i').length => r i' ∨ (i' = i ∧ t j'.val)),
          (D i').size j' = if r i' then C.size i' else 0 := by
      intro i' hi'
      have hne : i' ≠ i := by simpa using hi'
      by_cases hri : r i'
      · simp only [hri, true_or, ↓reduceIte, Finset.filter_true]
        exact (D i').sum_eq
      · simp only [hri, ↓reduceIte]
        rw [Finset.filter_false_of_mem fun j' _ => by simp [hne]]
        rfl
    rw [Finset.sum_congr rfl h, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    congr 1
    ext i'
    simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_singleton, Finset.mem_univ,
      true_and, and_iff_right_iff_imp]
    intro hri heq
    exact hr (heq ▸ hri)
  · congr 1
    ext j'
    simp [hr]

/-- The half exponents of the normalized induction add along a refinement. -/
theorem blockHalfExponent_flatten (i : Fin C.length) (j : Fin (D i).length) :
    blockHalfExponent (C.flatten D).size (C.flattenBlockEquiv D ⟨i, j⟩) =
      blockHalfExponent C.size i + blockHalfExponent (D i).size j := by
  set e := C.flattenBlockEquiv D
  have hgt : Finset.univ.filter (fun k => e ⟨i, j⟩ < k) =
      Finset.univ.filter (fun k => (fun q : (i : Fin C.length) × Fin (D i).length =>
        i < q.1 ∨ (q.1 = i ∧ j.val < q.2.val)) (e.symm k)) := by
    refine Finset.filter_congr fun k _ => ?_
    have h := C.flattenBlockEquiv_lt_iff D ⟨i, j⟩ (e.symm k)
    rw [Equiv.apply_symm_apply] at h
    rw [h]
    exact or_congr_right (and_congr_left' eq_comm)
  have hlt : Finset.univ.filter (fun k => k < e ⟨i, j⟩) =
      Finset.univ.filter (fun k => (fun q : (i : Fin C.length) × Fin (D i).length =>
        q.1 < i ∨ (q.1 = i ∧ q.2.val < j.val)) (e.symm k)) := by
    refine Finset.filter_congr fun k _ => ?_
    have h := C.flattenBlockEquiv_lt_iff D (e.symm k) ⟨i, j⟩
    rw [Equiv.apply_symm_apply] at h
    exact h
  have h1 := sum_flatten_size_filter D (fun q => i < q.1 ∨ (q.1 = i ∧ j.val < q.2.val))
  have h2 := sum_flatten_size_filter D (fun q => q.1 < i ∨ (q.1 = i ∧ q.2.val < j.val))
  rw [sum_lex D i (fun i' => i < i') (lt_irrefl i) (fun n => j.val < n)] at h1
  rw [sum_lex D i (fun i' => i' < i) (lt_irrefl i) (fun n => n < j.val)] at h2
  unfold blockHalfExponent
  rw [hgt, hlt, h1, h2]
  have h3 : ∀ j' : Fin (D i).length, (j < j' ↔ j.val < j'.val) := fun j' => Iff.rfl
  have h4 : ∀ j' : Fin (D i).length, (j' < j ↔ j'.val < j.val) := fun j' => Iff.rfl
  simp only [h3, h4]
  push_cast
  ring

/-- `log |det g|_F`. -/
def logDet {n : ℕ} (g : Langlands.GeneralLinear n F) : ℝ :=
  Real.log ((normalizedDeterminantAbs F n g : ℝ≥0) : ℝ)

theorem inducingCharacter_eq_exp {n : ℕ} (B : BlockShape n) (s : Fin B.length → ℂ)
    (m : B.Levi F) :
    inducingCharacter B s m =
      Complex.exp (∑ i, (s i + (blockHalfExponent B.size i : ℂ)) * (logDet (m i) : ℂ)) := by
  unfold inducingCharacter
  rw [Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hpos : (0 : ℝ) < ((normalizedDeterminantAbs F (B.size i) (m i) : ℝ≥0) : ℝ) :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (normalizedDeterminantAbs F (B.size i) (m i)).ne_zero)
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'), logDet,
    Complex.ofReal_log hpos.le, mul_comm]

theorem logDet_leviEmbedding {n : ℕ} (B : BlockShape n) (y : B.Levi F) :
    logDet (B.leviEmbedding F y) = ∑ j, logDet (y j) := by
  have h : normalizedDeterminantAbs F n (B.leviEmbedding F y) =
      ∏ j, normalizedDeterminantAbs F (B.size j) (y j) := by
    simp only [normalizedDeterminantAbs, MonoidHom.comp_apply,
      Parabolic.FlattenedModulusCalculation.determinant_leviEmbedding, map_prod]
  unfold logDet
  rw [h, Units.coe_prod, NNReal.coe_prod, Real.log_prod]
  intro j _
  exact NNReal.coe_ne_zero.mpr (normalizedDeterminantAbs F (B.size j) (y j)).ne_zero

theorem logDet_reindex {a b : ℕ} (e : Fin a ≃ Fin b) (g : Langlands.GeneralLinear a F) :
    logDet (reindex e g) = logDet g := by
  have h : determinant (reindex e g) = determinant g := by
    apply Units.ext
    change (Matrix.reindex e e g.val).det = g.val.det
    rw [Matrix.det_reindex_self]
  unfold logDet normalizedDeterminantAbs
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, h]

/-- **The inducing characters along a refinement**: for every coarse parameter `z`, the
flattened character at `s` is the coarse character at `z` times the characters of the
refinement at `s|_i - z_i`. -/
theorem inducingCharacter_flatten (s : Fin (C.flatten D).length → ℂ) (z : Fin C.length → ℂ)
    (x : (C.flatten D).Levi F) :
    inducingCharacter (C.flatten D) s x = inducingCharacter C z (coarseLevi D x) *
      ∏ i, inducingCharacter (D i) (fun j => s (C.flattenBlockEquiv D ⟨i, j⟩) - z i)
        (Geometric.flattenedLeviProductEquiv F C D x i) := by
  have hx : ∀ i j, logDet (x (C.flattenBlockEquiv D ⟨i, j⟩)) =
      logDet (Geometric.flattenedLeviProductEquiv F C D x i j) := fun i j => by
    rw [Geometric.flattenedLeviProductEquiv_apply F C D x i j, logDet_reindex]
  simp only [inducingCharacter_eq_exp, ← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  rw [← Fintype.sum_equiv (C.flattenBlockEquiv D) (fun q => (s (C.flattenBlockEquiv D q) +
      (blockHalfExponent (C.flatten D).size (C.flattenBlockEquiv D q) : ℂ)) *
        (logDet (x (C.flattenBlockEquiv D q)) : ℂ)) _ fun q => rfl, Fintype.sum_sigma]
  simp only [coarseLevi_apply, logDet_leviEmbedding, blockHalfExponent_flatten, hx,
    Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

variable {D}

/-- **Slices along the flattened shape.** -/
theorem slice_flatten_stageMap {z : Fin C.length → ℂ} {L : (C.Levi F → ℂ) →ₗ[ℂ] (C.Levi F → ℂ)}
    {f : Langlands.GeneralLinear N F → ℂ} (hf : IsSliceEquivariant C z L f)
    (s : Fin (C.flatten D).length → ℂ) (q : C.parabolic F) {κ : Langlands.GeneralLinear N F}
    (hκ : κ ∈ unitaryCompact F N) (x : (C.flatten D).Levi F) :
    slice (C.flatten D) s (stageMap C z L f) ((q : Langlands.GeneralLinear N F) * κ) x =
      (∏ i, inducingCharacter (D i) (fun j => s (C.flattenBlockEquiv D ⟨i, j⟩) - z i)
        (Geometric.flattenedLeviProductEquiv F C D x i))⁻¹ *
        (inducingCharacter C z (C.leviProjection F q) *
          L (slice C z f κ) (coarseLevi D x * C.leviProjection F q)) := by
  have h : (C.flatten D).leviEmbedding F x * ((q : Langlands.GeneralLinear N F) * κ) =
      ((C.leviInParabolic F (coarseLevi D x) * q : C.parabolic F) :
        Langlands.GeneralLinear N F) * κ := by
    rw [← leviEmbedding_coarseLevi, Subgroup.coe_mul, C.leviInParabolic_val, mul_assoc]
  show (inducingCharacter (C.flatten D) s x)⁻¹ * stageMap C z L f
      ((C.flatten D).leviEmbedding F x * ((q : Langlands.GeneralLinear N F) * κ)) = _
  rw [h, stageMap_apply hf _ hκ, map_mul, C.leviProjection_section, inducingCharacter_mul,
    inducingCharacter_flatten D s z x]
  have hc := inducingCharacter_ne_zero z (coarseLevi D x)
  generalize inducingCharacter C z (coarseLevi D x) = c at hc ⊢
  rw [mul_inv, mul_assoc c, mul_comm c⁻¹, mul_assoc _ c⁻¹, inv_mul_cancel_left₀ hc]

/-- **Invariance under the flattened unipotent radical**, when the values of `L` on the slices
are invariant under left translation by the unipotent radicals of the refinement. -/
theorem stageMap_unipotent {z : Fin C.length → ℂ} {L : (C.Levi F → ℂ) →ₗ[ℂ] (C.Levi F → ℂ)}
    {f : Langlands.GeneralLinear N F → ℂ} (hf : IsSliceEquivariant C z L f)
    (hL : ∀ κ : Langlands.GeneralLinear N F, κ ∈ unitaryCompact F N →
      ∀ n : C.Levi F, (∀ i, n i ∈ (D i).unipotentSubgroup F) →
        ∀ m, L (slice C z f κ) (n * m) = L (slice C z f κ) m)
    {u : Langlands.GeneralLinear N F} (hu : u ∈ (C.flatten D).unipotentSubgroup F)
    (g : Langlands.GeneralLinear N F) :
    stageMap C z L f (u * g) = stageMap C z L f g := by
  obtain ⟨hu', hn⟩ := (mem_flatten_unipotentSubgroup_iff D u).mp hu
  have h : u * g = ((⟨u, hu'⟩ * iwasawaParabolic C g : C.parabolic F) :
      Langlands.GeneralLinear N F) * (iwasawaCompact C g : Langlands.GeneralLinear N F) := by
    conv_lhs => rw [iwasawa_eq C g]
    rw [Subgroup.coe_mul, mul_assoc]
  conv_rhs => rw [iwasawa_eq C g]
  rw [h, stageMap_apply hf _ (iwasawaCompact C g).2, stageMap_apply hf _ (iwasawaCompact C g).2,
    map_mul, inducingCharacter_mul, inducingCharacter_of_unipotent C z _ hn, one_mul,
    hL _ (iwasawaCompact C g).2 _ hn]

end Flatten

end Langlands.NormalizedIntertwining.Archimedean.Stages
