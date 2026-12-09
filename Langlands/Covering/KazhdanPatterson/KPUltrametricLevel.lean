import Langlands.Group.GL.PrincipalBlockElimination
import Langlands.Group.GL.UpperBruhatCells
import Langlands.Covering.KazhdanPatterson.PowerNeighborhoods
import Langlands.GroupScheme.Rational.GeneralLinearCharacterMatrices

/-!
# Congruence neighbourhoods of the identity in `GL_r` over an ultrametric field

Let `F` be a normed field whose norm satisfies the strong triangle inequality. For `0 < ρ ≤ 1`,
`ultrametricLevel F hF r hρ hρ1` is the set of `g ∈ GL_r(F)` such that all entries of `g - 1` and of
`g⁻¹ - 1` have norm `< ρ`. It is an open subgroup, and these subgroups form a basis of
neighbourhoods of the identity. Every element factors as `n t l` with `n` upper unitriangular, `t`
diagonal and `l` lower unitriangular, all three in the subgroup (an Iwahori factorization, obtained
from the elimination `Langlands.GeneralLinear.BlockShape.exists_blockLDU` over the unit ball).
When `F` is complete and the integer `e` is nonzero in `F`, the diagonal elements of the subgroup are
`e`-th powers for `ρ` small.
-/

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.GeneralLinear Filter Topology

variable {F : Type*} [NormedField F] (hF : ∀ x y : F, ‖x + y‖ ≤ max ‖x‖ ‖y‖)

section Ultrametric

include hF in
/-- The strong triangle inequality for finite sums. -/
theorem norm_sum_lt_of_forall_lt {ι : Type*} (s : Finset ι) (f : ι → F) {c : ℝ} (hc : 0 < c)
    (h : ∀ i ∈ s, ‖f i‖ < c) : ‖∑ i ∈ s, f i‖ < c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hF _ _).trans_lt (max_lt (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- The closed unit ball of an ultrametric field, as a subring. -/
def unitBallSubring : Subring F where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, norm_mul] at ha hb ⊢
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans hb
  one_mem' := by simp
  add_mem' {a b} ha hb := (hF a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa only [Set.mem_ofPred_eq, norm_neg] using ha

theorem mem_unitBallSubring {x : F} : x ∈ unitBallSubring hF ↔ ‖x‖ ≤ 1 := Iff.rfl

theorem isUnit_unitBallSubring_iff (x : unitBallSubring hF) : IsUnit x ↔ ‖(x : F)‖ = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : ‖((u : unitBallSubring hF) : F)‖ * ‖(((u⁻¹ : (unitBallSubring hF)ˣ) :
        unitBallSubring hF) : F)‖ = 1 := by
      rw [← norm_mul, ← Subring.coe_mul, Units.mul_inv, Subring.coe_one, norm_one]
    have ha : ‖((u : unitBallSubring hF) : F)‖ ≤ 1 := (u : unitBallSubring hF).2
    have hb : ‖(((u⁻¹ : (unitBallSubring hF)ˣ) : unitBallSubring hF) : F)‖ ≤ 1 :=
      ((u⁻¹ : (unitBallSubring hF)ˣ) : unitBallSubring hF).2
    nlinarith [norm_nonneg ((u : unitBallSubring hF) : F),
      norm_nonneg (((u⁻¹ : (unitBallSubring hF)ˣ) : unitBallSubring hF) : F)]
  · intro hx
    have hx0 : (x : F) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hx
      exact zero_ne_one hx
    have hinv : (x : F)⁻¹ ∈ unitBallSubring hF := by
      rw [mem_unitBallSubring, norm_inv, hx, inv_one]
    exact isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, Subtype.ext (by simp [hx0])⟩

/-- The unit ball of an ultrametric field is a local ring. -/
theorem isLocalRing_unitBallSubring : IsLocalRing (unitBallSubring hF) := by
  apply IsLocalRing.of_nonunits_add
  intro a b ha hb
  have hlt : ∀ c : unitBallSubring hF, c ∈ nonunits (unitBallSubring hF) ↔ ‖(c : F)‖ < 1 := by
    intro c
    rw [mem_nonunits_iff, isUnit_unitBallSubring_iff]
    exact ⟨fun h => lt_of_le_of_ne c.2 h, fun h => ne_of_lt h⟩
  rw [hlt] at ha hb ⊢
  rw [Subring.coe_add]
  exact (hF _ _).trans_lt (max_lt ha hb)

/-- The ideal of elements of norm `< ρ` of the unit ball. -/
def levelIdeal {ρ : ℝ} (hρ : 0 < ρ) : Ideal (unitBallSubring hF) where
  carrier := {x | ‖(x : F)‖ < ρ}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Subring.coe_add] at ha hb ⊢
    exact (hF _ _).trans_lt (max_lt ha hb)
  zero_mem' := by simpa using hρ
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Subring.coe_mul, norm_mul] at hx ⊢
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) c.2) hx

theorem levelIdeal_le_maximalIdeal {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    letI := isLocalRing_unitBallSubring hF
    levelIdeal hF hρ ≤ IsLocalRing.maximalIdeal (unitBallSubring hF) := by
  let _ := isLocalRing_unitBallSubring hF
  intro x hx
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_unitBallSubring_iff]
  exact ne_of_lt (lt_of_lt_of_le hx hρ1)

include hF in
theorem norm_le_one_of_norm_sub_one_lt {r : ℕ} {A : Matrix (Fin r) (Fin r) F} {ρ : ℝ}
    (hρ1 : ρ ≤ 1) (hA : ∀ i j, ‖(A - 1) i j‖ < ρ) (i j : Fin r) : ‖A i j‖ ≤ 1 := by
  have h := hF ((A - 1) i j) ((1 : Matrix (Fin r) (Fin r) F) i j)
  rw [Matrix.sub_apply, sub_add_cancel] at h
  refine h.trans (max_le ((hA i j).le.trans hρ1) ?_)
  by_cases hij : i = j
  · subst hij
    simp
  · simp [Matrix.one_apply_ne hij]

include hF in
/-- The entries of `A * B - 1` are small when those of `A - 1` and `B - 1` are. -/
theorem norm_mul_sub_one_lt {r : ℕ} {A B : Matrix (Fin r) (Fin r) F} {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (hA : ∀ i j, ‖(A - 1) i j‖ < ρ) (hB : ∀ i j, ‖(B - 1) i j‖ < ρ) (i j : Fin r) :
    ‖(A * B - 1) i j‖ < ρ := by
  have he : A * B - 1 = (A - 1) * (B - 1) + (A - 1) + (B - 1) := by noncomm_ring
  rw [he, Matrix.add_apply, Matrix.add_apply, Matrix.mul_apply]
  refine (hF _ _).trans_lt (max_lt ((hF _ _).trans_lt (max_lt ?_ (hA i j))) (hB i j))
  refine norm_sum_lt_of_forall_lt hF _ _ hρ fun k _ => ?_
  rw [norm_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) ((hB k j).le.trans hρ1)) (hA i k)

include hF in
/-- If the entries of `g⁻¹` have norm `≤ 1` and those of `g - 1` norm `< ρ`, the entries of
`g⁻¹ - 1` have norm `< ρ`. -/
theorem norm_inv_sub_one_lt {r : ℕ} (g : GeneralLinear r F) {ρ : ℝ} (hρ : 0 < ρ)
    (hinv : ∀ i j, ‖((g⁻¹ : GeneralLinear r F) : Matrix (Fin r) (Fin r) F) i j‖ ≤ 1)
    (hg : ∀ i j, ‖((g : Matrix (Fin r) (Fin r) F) - 1) i j‖ < ρ) (i j : Fin r) :
    ‖(((g⁻¹ : GeneralLinear r F) : Matrix (Fin r) (Fin r) F) - 1) i j‖ < ρ := by
  have he : ((g⁻¹ : GeneralLinear r F) : Matrix (Fin r) (Fin r) F) - 1 =
      -(((g⁻¹ : GeneralLinear r F) : Matrix (Fin r) (Fin r) F) *
        ((g : Matrix (Fin r) (Fin r) F) - 1)) := by
    rw [Matrix.mul_sub, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one, neg_sub]
  rw [he, Matrix.neg_apply, norm_neg, Matrix.mul_apply]
  refine norm_sum_lt_of_forall_lt hF _ _ hρ fun k _ => ?_
  rw [norm_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hinv i k)) (hg k j)

end Ultrametric

section Level

variable (r : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)

/-- The congruence subgroup of `GL_r(F)` of the elements `g` such that the entries of `g - 1` and
of `g⁻¹ - 1` have norm `< ρ`. -/
def ultrametricLevel : Subgroup (GeneralLinear r F) where
  carrier := {g | (∀ i j, ‖((g : Matrix (Fin r) (Fin r) F) - 1) i j‖ < ρ) ∧
    ∀ i j, ‖(((g⁻¹ : GeneralLinear r F) : Matrix (Fin r) (Fin r) F) - 1) i j‖ < ρ}
  mul_mem' {g h} hg hh := by
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · rw [Units.val_mul]
      exact norm_mul_sub_one_lt hF hρ hρ1 hg.1 hh.1 i j
    · rw [mul_inv_rev, Units.val_mul]
      exact norm_mul_sub_one_lt hF hρ hρ1 hh.2 hg.2 i j
  one_mem' := by
    refine ⟨fun i j => ?_, fun i j => ?_⟩ <;> simpa using hρ
  inv_mem' {g} hg := by
    refine ⟨hg.2, fun i j => ?_⟩
    rw [inv_inv]
    exact hg.1 i j

variable {r hρ hρ1}

theorem mem_ultrametricLevel {g : GeneralLinear r F} :
    g ∈ ultrametricLevel hF r hρ hρ1 ↔
      (∀ i j, ‖((g : Matrix (Fin r) (Fin r) F) - 1) i j‖ < ρ) ∧
        ∀ i j, ‖(((g⁻¹ : GeneralLinear r F) : Matrix (Fin r) (Fin r) F) - 1) i j‖ < ρ :=
  Iff.rfl

theorem mem_ultrametricLevel_of_inv {g : GeneralLinear r F}
    (hinv : ∀ i j, ‖((g⁻¹ : GeneralLinear r F) : Matrix (Fin r) (Fin r) F) i j‖ ≤ 1)
    (hg : ∀ i j, ‖((g : Matrix (Fin r) (Fin r) F) - 1) i j‖ < ρ) :
    g ∈ ultrametricLevel hF r hρ hρ1 :=
  ⟨hg, norm_inv_sub_one_lt hF g hρ hinv hg⟩

variable (r hρ hρ1)

/-- The congruence subgroups are open. -/
theorem isOpen_ultrametricLevel :
    IsOpen (ultrametricLevel hF r hρ hρ1 : Set (GeneralLinear r F)) := by
  have hc1 (i j : Fin r) : Continuous fun g : GeneralLinear r F =>
      ((g : Matrix (Fin r) (Fin r) F) - 1) i j :=
    ((Units.continuous_val (M := Matrix (Fin r) (Fin r) F)).sub continuous_const).matrix_elem i j
  have hc2 (i j : Fin r) : Continuous fun g : GeneralLinear r F =>
      (((g⁻¹ : GeneralLinear r F) : Matrix (Fin r) (Fin r) F) - 1) i j :=
    ((Units.continuous_coe_inv (M := Matrix (Fin r) (Fin r) F)).sub continuous_const).matrix_elem i j
  have hset : (ultrametricLevel hF r hρ hρ1 : Set (GeneralLinear r F)) =
      (⋂ i, ⋂ j, {g : GeneralLinear r F | ‖((g : Matrix (Fin r) (Fin r) F) - 1) i j‖ < ρ}) ∩
        ⋂ i, ⋂ j, {g : GeneralLinear r F | ‖(((g⁻¹ : GeneralLinear r F) : Matrix (Fin r) (Fin r) F) - 1) i j‖ < ρ} := by
    ext g
    simp only [SetLike.mem_coe, mem_ultrametricLevel, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq]
  rw [hset]
  refine (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_).inter
    (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_)
  · exact isOpen_lt ((hc1 i j).norm) continuous_const
  · exact isOpen_lt ((hc2 i j).norm) continuous_const

variable {r}

/-- The congruence subgroups increase with the radius: for `ρ ≤ ρ'` the subgroup of radius `ρ` is
contained in the subgroup of radius `ρ'`. -/
theorem ultrametricLevel_mono {ρ' : ℝ} (hρ' : 0 < ρ') (hρ1' : ρ' ≤ 1) (h : ρ ≤ ρ') :
    ultrametricLevel hF r hρ hρ1 ≤ ultrametricLevel hF r hρ' hρ1' :=
  fun _ hg => ⟨fun i j => (hg.1 i j).trans_le h, fun i j => (hg.2 i j).trans_le h⟩

/-- The congruence subgroups form a basis of neighbourhoods of the identity. -/
theorem exists_ultrametricLevel_subset {W : Set (GeneralLinear r F)}
    (hW : W ∈ 𝓝 (1 : GeneralLinear r F)) :
    ∃ (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1),
      (ultrametricLevel hF r hρ hρ1 : Set (GeneralLinear r F)) ⊆ W := by
  let Φ : GeneralLinear r F → (Fin r → Fin r → F) × (Fin r → Fin r → F) :=
    fun (g : GeneralLinear r F) => (fun i j => (g : Matrix (Fin r) (Fin r) F) i j,
      fun i j => ((g⁻¹ : GeneralLinear r F) : Matrix (Fin r) (Fin r) F) i j)
  have hΦ : Topology.IsInducing Φ := by
    have h1 : Topology.IsInducing
        (fun p : Matrix (Fin r) (Fin r) F × (Matrix (Fin r) (Fin r) F)ᵐᵒᵖ =>
          ((fun i j => p.1 i j : Fin r → Fin r → F), (fun i j => p.2.unop i j : Fin r → Fin r → F))) :=
      ((Homeomorph.refl (Matrix (Fin r) (Fin r) F)).prodCongr
        (MulOpposite.opHomeomorph.symm)).isInducing
    exact h1.comp (Units.isInducing_embedProduct)
  rw [hΦ.nhds_eq_comap, Filter.mem_comap] at hW
  obtain ⟨t, ht, htW⟩ := hW
  obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhds_iff.mp ht
  refine ⟨min ε 1, lt_min hε one_pos, min_le_right _ _, fun g hg => htW (hεt ?_)⟩
  rw [SetLike.mem_coe, mem_ultrametricLevel] at hg
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  have hmin : min ε 1 ≤ ε := min_le_left _ _
  constructor
  · refine (dist_pi_lt_iff hε).mpr fun i => (dist_pi_lt_iff hε).mpr fun j => ?_
    rw [dist_eq_norm]
    exact lt_of_lt_of_le (by simpa [Φ] using hg.1 i j) hmin
  · refine (dist_pi_lt_iff hε).mpr fun i => (dist_pi_lt_iff hε).mpr fun j => ?_
    rw [dist_eq_norm]
    exact lt_of_lt_of_le (by simpa [Φ] using hg.2 i j) hmin

end Level

section Factorization

variable {r : ℕ} {ρ : ℝ} {hρ : 0 < ρ} {hρ1 : ρ ≤ 1}

theorem coe_one_apply_unitBallSubring {ι : Type*} [DecidableEq ι] (x y : ι) :
    (((1 : Matrix ι ι (unitBallSubring hF)) x y : unitBallSubring hF) : F) =
      (1 : Matrix ι ι F) x y := by
  by_cases h : x = y
  · subst h
    simp
  · simp [Matrix.one_apply_ne h]

/-- The image in `GL_r(F)` of an invertible matrix over the unit ball which is congruent to `1`
modulo the level ideal lies in the congruence subgroup. -/
theorem map_mem_ultrametricLevel (a : GL (Fin r) (unitBallSubring hF))
    (ha : ∀ x y, a x y - (1 : Matrix (Fin r) (Fin r) (unitBallSubring hF)) x y ∈
      levelIdeal hF hρ) :
    Matrix.GeneralLinearGroup.map (unitBallSubring hF).subtype a ∈
      ultrametricLevel hF r hρ hρ1 := by
  refine mem_ultrametricLevel_of_inv hF (fun i j => ?_) (fun i j => ?_)
  · rw [← map_inv, Matrix.GeneralLinearGroup.map_apply]
    exact (a⁻¹ i j).2
  · have h := ha i j
    change ‖((a i j - (1 : Matrix (Fin r) (Fin r) (unitBallSubring hF)) i j :
      unitBallSubring hF) : F)‖ < ρ at h
    rw [AddSubgroupClass.coe_sub, coe_one_apply_unitBallSubring] at h
    rw [Matrix.sub_apply, Matrix.GeneralLinearGroup.map_apply]
    exact h

/-- **Iwahori factorization** of the congruence subgroups: every element is `n t l` with `n` upper
unitriangular, `t` diagonal and `l` lower unitriangular, all three in the subgroup. -/
theorem ultrametricLevel_factor {g : GeneralLinear r F} (hg : g ∈ ultrametricLevel hF r hρ hρ1) :
    ∃ n t l : GeneralLinear r F, n ∈ upperUnipotent r F ∧ n ∈ ultrametricLevel hF r hρ hρ1 ∧
      (∀ i j, i ≠ j → t i j = 0) ∧ t ∈ ultrametricLevel hF r hρ hρ1 ∧
      l ∈ lowerUnipotent r F ∧ l ∈ ultrametricLevel hF r hρ hρ1 ∧ g = n * t * l := by
  let _ := isLocalRing_unitBallSubring hF
  have hJ := levelIdeal_le_maximalIdeal hF hρ hρ1
  let M : Matrix (Fin r) (Fin r) (unitBallSubring hF) := fun i j =>
    ⟨(g : Matrix (Fin r) (Fin r) F) i j, norm_le_one_of_norm_sub_one_lt hF hρ1 hg.1 i j⟩
  have hM : ∀ x y, M x y - (1 : Matrix (Fin r) (Fin r) (unitBallSubring hF)) x y ∈
      levelIdeal hF hρ := by
    intro x y
    change ‖((M x y - (1 : Matrix (Fin r) (Fin r) (unitBallSubring hF)) x y :
      unitBallSubring hF) : F)‖ < ρ
    rw [AddSubgroupClass.coe_sub, coe_one_apply_unitBallSubring]
    exact hg.1 x y
  obtain ⟨L, Dm, U, hL, hD, hU, hLDU⟩ :=
    BlockShape.exists_blockLDU hJ r (ι := Fin r) (Fintype.card_fin r) Fin.rev M hM
  let l0 : GL (Fin r) (unitBallSubring hF) :=
    Matrix.GeneralLinearGroup.mk'' L (BlockShape.isUnit_det_of_congr hJ L fun x y => (hL x y).2.2)
  let d0 : GL (Fin r) (unitBallSubring hF) :=
    Matrix.GeneralLinearGroup.mk'' Dm (BlockShape.isUnit_det_of_congr hJ Dm fun x y => (hD x y).2)
  let u0 : GL (Fin r) (unitBallSubring hF) :=
    Matrix.GeneralLinearGroup.mk'' U (BlockShape.isUnit_det_of_congr hJ U fun x y => (hU x y).2.2)
  let f := (unitBallSubring hF).subtype
  refine ⟨Matrix.GeneralLinearGroup.map f l0, Matrix.GeneralLinearGroup.map f d0,
    Matrix.GeneralLinearGroup.map f u0, ?_, map_mem_ultrametricLevel hF l0 fun x y => (hL x y).2.2,
    fun i j hij => ?_, map_mem_ultrametricLevel hF d0 fun x y => (hD x y).2, ?_,
    map_mem_ultrametricLevel hF u0 fun x y => (hU x y).2.2, ?_⟩
  · refine (mem_upperUnipotent_iff _ _ _).mpr ⟨fun i j hji => ?_, fun i => ?_⟩
    · rw [Matrix.GeneralLinearGroup.map_apply]
      change f (L i j) = 0
      rw [(hL i j).1 (Fin.rev_lt_rev.mpr hji), map_zero]
    · rw [Matrix.GeneralLinearGroup.map_apply]
      change f (L i i) = 1
      rw [(hL i i).2.1 rfl, Matrix.one_apply_eq, map_one]
  · rw [Matrix.GeneralLinearGroup.map_apply]
    change f (Dm i j) = 0
    rw [(hD i j).1 (Fin.rev_injective.ne hij), map_zero]
  · refine (mem_lowerUnipotent_iff _ _ _).mpr ⟨fun i j hij => ?_, fun i => ?_⟩
    · rw [Matrix.GeneralLinearGroup.map_apply]
      change f (U i j) = 0
      rw [(hU i j).1 (Fin.rev_lt_rev.mpr hij), map_zero]
    · rw [Matrix.GeneralLinearGroup.map_apply]
      change f (U i i) = 1
      rw [(hU i i).2.1 rfl, Matrix.one_apply_eq, map_one]
  · rw [← map_mul, ← map_mul]
    refine Units.ext (Matrix.ext fun i j => ?_)
    change (g : Matrix (Fin r) (Fin r) F) i j =
      Matrix.GeneralLinearGroup.map f (l0 * d0 * u0) i j
    rw [Matrix.GeneralLinearGroup.map_apply]
    change (g : Matrix (Fin r) (Fin r) F) i j = f ((L * Dm * U) i j)
    rw [← hLDU]
    rfl

end Factorization

section Powers

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

/-- Near `1`, every element of a complete nontrivially normed field is an `e`-th power when the
integer `e` is nonzero in the field. -/
theorem exists_pow_eq_of_norm_sub_one_lt (e : ℕ) (he : (e : 𝕜) ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : 𝕜, ‖x - 1‖ < ε → ∃ c : 𝕜ˣ, (c : 𝕜) ^ e = x := by
  have h := powerMapOpenAtOne_units (F := 𝕜) (R := 𝕜) e he
  have hrange : Set.range (fun c : 𝕜ˣ => c ^ e) ∈ 𝓝 (1 : 𝕜ˣ) := by
    rw [← h]
    exact Filter.mem_map.mpr (Filter.univ_mem' fun c => ⟨c, rfl⟩)
  rw [Units.isEmbedding_val₀.isInducing.nhds_eq_comap, Filter.mem_comap] at hrange
  obtain ⟨s, hs, hsub⟩ := hrange
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨min ε 1, lt_min hε one_pos, fun x hx => ?_⟩
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp only [zero_sub, norm_neg, norm_one] at hx
    exact (lt_irrefl _ (hx.trans_le (min_le_right _ _)))
  have hmem : Units.mk0 x hx0 ∈ Units.val ⁻¹' s := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    exact hx.trans_le (min_le_left _ _)
  obtain ⟨c, hc⟩ := hsub hmem
  exact ⟨c, by rw [← Units.val_pow_eq_pow_val]; exact congrArg Units.val hc⟩

/-- Diagonal elements of `GL_r` with entries near `1` are `e`-th powers in the diagonal torus. -/
theorem exists_eq_diagonalMatrixUnits_pow {r : ℕ} (e : ℕ) (he : (e : 𝕜) ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : GeneralLinear r 𝕜, (∀ i j, i ≠ j → t i j = 0) →
      (∀ i, ‖t i i - 1‖ < ε) →
        ∃ d : Fin r → 𝕜ˣ, t = GroupScheme.GeneralLinear.diagonalMatrixUnits 𝕜 (d ^ e) := by
  obtain ⟨ε, hε, hpow⟩ := exists_pow_eq_of_norm_sub_one_lt e he
  refine ⟨ε, hε, fun t ht hd => ?_⟩
  choose d hdt using fun i => hpow (t i i) (hd i)
  refine ⟨d, Units.ext (Matrix.ext fun i j => ?_)⟩
  rw [GroupScheme.GeneralLinear.diagonalMatrixUnits_val]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq, Pi.pow_apply, Units.val_pow_eq_pow_val, hdt]
  · rw [Matrix.diagonal_apply_ne _ hij]
    exact ht i j hij

end Powers

end Langlands.KazhdanPatterson
