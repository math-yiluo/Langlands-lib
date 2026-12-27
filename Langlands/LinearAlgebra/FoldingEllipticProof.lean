import Langlands.LinearAlgebra.FoldingEllipticDominance
import Langlands.LinearAlgebra.FoldingEllipticStatement

/-! # Elliptic proportions under folding -/

noncomputable section

namespace Langlands.LinearAlgebra.FoldingElliptic

open Langlands.LinearAlgebra.DominantTriangular Langlands.LinearAlgebra.WeylCharacter

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}

/-! ### Generic points -/

/-- A subgroup contains a point at which each of finitely many linear forms vanishes only if
it vanishes on the whole subgroup. -/
theorem exists_generic {α : Type*} (f : α → M →ₗ[ℤ] ℤ) (F : AddSubgroup M) (s : Finset α) :
    ∃ x ∈ F, ∀ i ∈ s, f i x = 0 → ∀ z ∈ F, f i z = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, zero_mem _, by simp⟩
  | insert a s ha ih =>
    obtain ⟨x, hxF, hx⟩ := ih
    by_cases hvan : ∀ z ∈ F, f a z = 0
    · refine ⟨x, hxF, fun i hi h0 => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hvan
      · exact hx i hi h0
    push Not at hvan
    obtain ⟨y, hyF, hy⟩ := hvan
    set n : ℤ := ∑ i ∈ insert a s, |f i y| + 1 with hn_def
    have hn : ∀ i ∈ insert a s, |f i y| < n := fun i hi => by
      have := Finset.single_le_sum (f := fun i => |f i y|) (fun i _ => abs_nonneg _) hi
      linarith
    refine ⟨n • x + y, add_mem (zsmul_mem hxF n) hyF, fun i hi h0 => ?_⟩
    rw [map_add, map_zsmul, smul_eq_mul] at h0
    have hni := hn i hi
    have h1 := neg_abs_le (f i y)
    have h2 := le_abs_self (f i y)
    have hn0 : 0 < n := lt_of_le_of_lt (abs_nonneg _) hni
    rcases lt_trichotomy (f i x) 0 with hc | hc | hc
    · have : n * f i x ≤ n * (-1) := mul_le_mul_of_nonneg_left (by omega) hn0.le
      linarith
    · rw [hc, mul_zero, zero_add] at h0
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact absurd h0 hy
      · exact hx i hi' hc
    · have : n * 1 ≤ n * f i x := mul_le_mul_of_nonneg_left (by omega) hn0.le
      linarith

/-! ### Fixed points -/

variable (P) in
/-- The `θ`-fixed elements annihilated by the coroots indexed by `K`. -/
def fixedFace (θ : M ≃ₗ[ℤ] M) (K : Set ι) : Set M :=
  {x | θ x = x ∧ ∀ k ∈ K, P.coroot' k x = 0}

/-- The fixed points of `w ∘ θ`. -/
def twistedFixed (θ w : M ≃ₗ[ℤ] M) : AddSubgroup M where
  carrier := {x | w (θ x) = x}
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, map_add] at *
    rw [hx, hy]
  zero_mem' := by simp
  neg_mem' {x} hx := by
    simp only [Set.mem_ofPred_eq, map_neg] at *
    rw [hx]

/-- The common fixed points of `θ` and `v`. -/
def fixedPoints (θ v : M ≃ₗ[ℤ] M) : AddSubgroup M where
  carrier := {x | θ x = x ∧ v x = x}
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, map_add] at *
    rw [hx.1, hx.2, hy.1, hy.2]
    exact ⟨rfl, rfl⟩
  zero_mem' := by simp
  neg_mem' {x} hx := by
    simp only [Set.mem_ofPred_eq, map_neg] at *
    rw [hx.1, hx.2]
    exact ⟨rfl, rfl⟩

theorem mem_twistedFixed {θ w : M ≃ₗ[ℤ] M} {x : M} : x ∈ twistedFixed θ w ↔ w (θ x) = x :=
  Iff.rfl

theorem mem_fixedPoints {θ v : M ≃ₗ[ℤ] M} {x : M} : x ∈ fixedPoints θ v ↔ θ x = x ∧ v x = x :=
  Iff.rfl

variable (P) in
/-- The elements of the standard parabolic subgroup of `K` commuting with `θ`. -/
def fixedParabolic (θ : M ≃ₗ[ℤ] M) (K : Set ι) : Subgroup (M ≃ₗ[ℤ] M) :=
  parabolic P K ⊓ Subgroup.centralizer {θ}

theorem mem_fixedParabolic {θ w : M ≃ₗ[ℤ] M} {K : Set ι} :
    w ∈ fixedParabolic P θ K ↔ w ∈ parabolic P K ∧ θ * w * θ⁻¹ = w := by
  rw [fixedParabolic, Subgroup.mem_inf, Subgroup.mem_centralizer_iff]
  simp only [Set.mem_singleton_iff, forall_eq]
  rw [mul_inv_eq_iff_eq_mul]

variable (P) in
/-- The elements `w` of the standard parabolic subgroup of `K` such that the fixed points of
`w ∘ θ` are exactly the `θ`-fixed elements annihilated by the coroots of `K`. -/
def ellipticSet (θ : M ≃ₗ[ℤ] M) (K : Set ι) : Set (M ≃ₗ[ℤ] M) :=
  {w | w ∈ parabolic P K ∧ (twistedFixed θ w : Set M) = fixedFace P θ K}

variable (P) in
/-- The elements `w` of the standard parabolic subgroup of `K` commuting with `θ` whose fixed
points among the `θ`-fixed elements are exactly those annihilated by the coroots of `K`. -/
def fixedEllipticSet (θ : M ≃ₗ[ℤ] M) (K : Set ι) : Set (M ≃ₗ[ℤ] M) :=
  {w | w ∈ fixedParabolic P θ K ∧ (fixedPoints θ w : Set M) = fixedFace P θ K}

/-- Conjugating `w ∘ θ` by `u` moves its fixed points by `u`. -/
theorem twistedFixed_conj (θ u w : M ≃ₗ[ℤ] M) :
    (twistedFixed θ (u * w * (θ * u⁻¹ * θ⁻¹)) : Set M) = u '' (twistedFixed θ w : Set M) := by
  ext y
  simp only [SetLike.mem_coe, mem_twistedFixed, Set.mem_image]
  change u (w (θ (u.symm (θ.symm (θ y))))) = y ↔ _
  rw [θ.symm_apply_apply]
  constructor
  · intro hy
    refine ⟨u.symm y, ?_, u.apply_symm_apply y⟩
    apply u.injective
    rw [u.apply_symm_apply]
    exact hy
  · rintro ⟨z, hz, rfl⟩
    rw [u.symm_apply_apply, hz]

/-- Conjugating by an element commuting with `θ` moves the common fixed points with `θ`. -/
theorem fixedPoints_conj {θ u : M ≃ₗ[ℤ] M} (hu : θ * u * θ⁻¹ = u) (v : M ≃ₗ[ℤ] M) :
    (fixedPoints θ (u * v * u⁻¹) : Set M) = u '' (fixedPoints θ v : Set M) := by
  have hcomm : ∀ x, θ (u x) = u (θ x) := fun x => by
    have e : θ * u = u * θ := by rw [← mul_inv_eq_iff_eq_mul, hu]
    exact DFunLike.congr_fun e x
  ext y
  simp only [SetLike.mem_coe, mem_fixedPoints, Set.mem_image]
  change θ y = y ∧ u (v (u.symm y)) = y ↔ _
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨u.symm y, ⟨?_, ?_⟩, u.apply_symm_apply y⟩
    · apply u.injective
      rw [← hcomm, u.apply_symm_apply, h1]
    · apply u.injective
      rw [u.apply_symm_apply]
      exact h2
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    rw [u.symm_apply_apply, hcomm, h1, h2]
    exact ⟨rfl, rfl⟩

/-- Elements of `parabolic P K` fix `fixedFace P θ K` pointwise. -/
theorem image_fixedFace {θ u : M ≃ₗ[ℤ] M} {K : Set ι} (hu : u ∈ parabolic P K) :
    u '' fixedFace P θ K = fixedFace P θ K :=
  Set.EqOn.image_eq_self fun _ hx => parabolic_apply_eq hu hx.2

theorem image_mul (u v : M ≃ₗ[ℤ] M) (S : Set M) : (u * v : M ≃ₗ[ℤ] M) '' S = u '' (v '' S) :=
  Set.image_comp u v S

/-! ### Faces and based automorphisms -/

section Based

variable {b : P.Base} {θ : M ≃ₗ[ℤ] M} {σ : Equiv.Perm ι}

theorem IsBasedAut.coroot_apply_eq_zero (h : IsBasedAut P b θ σ) {K : Set ι}
    (hK : IsStable σ K) {z : M} (hz : ∀ k ∈ K, P.coroot' k z = 0) :
    ∀ k ∈ K, P.coroot' k (θ z) = 0 := fun k hk => by
  have e := h.coroot_apply (σ.symm k) z
  rw [Equiv.apply_symm_apply] at e
  rw [e]
  exact hz _ ((hK _).mp (by rwa [Equiv.apply_symm_apply]))

theorem IsDominant.isDominantOn {b : P.Base} {J : Set ι} (hJ : J ⊆ b.support) {x : M}
    (hx : IsDominant P b x) : IsDominantOn P J x := fun j hj => hx ⟨j, hJ hj⟩

theorem IsBasedAut.faceVector_mem_fixedFace [Finite ι] [P.IsReduced] (h : IsBasedAut P b θ σ)
    {K : Set ι} (hK : IsStable σ K) : faceVector b K ∈ fixedFace P θ K :=
  ⟨h.apply_faceVector hK, fun _ hk => coroot_faceVector_eq_zero b hk⟩

variable [Finite ι] [P.IsReduced]

/-- An element of `parabolic P J` fixing the face vector of `K ⊆ J` lies in `parabolic P K`. -/
theorem mem_parabolic_of_apply_faceVector (b : P.Base) {J K : Set ι} (hJ : J ⊆ b.support)
    (hKJ : K ⊆ J) {v : M ≃ₗ[ℤ] M} (hv : v ∈ parabolic P J)
    (hf : v (faceVector b K) = faceVector b K) : v ∈ parabolic P K := by
  have hd : IsDominantOn P J (faceVector b K) :=
    IsDominant.isDominantOn hJ (isDominant_faceVector b (hKJ.trans hJ))
  refine parabolic_mono (fun j hj => ?_) (mem_parabolic_of_isDominantOn b hJ hd hv (by rwa [hf]))
  by_contra hjK
  exact (coroot_faceVector_pos b (hKJ.trans hJ) (hJ hj.1) hjK).ne' hj.2

omit [Finite ι] [P.IsReduced] in
theorem IsBasedAut.twistedFixed_eq_fixedFace (h : IsBasedAut P b θ σ) {K : Set ι}
    (hK : IsStable σ K) {w : M ≃ₗ[ℤ] M} (hw : w ∈ parabolic P K)
    (hsub : ∀ z ∈ twistedFixed θ w, ∀ k ∈ K, P.coroot' k z = 0) :
    (twistedFixed θ w : Set M) = fixedFace P θ K := by
  ext z
  simp only [SetLike.mem_coe, mem_twistedFixed]
  constructor
  · intro hz
    have hker := hsub z hz
    have hθ := h.coroot_apply_eq_zero hK hker
    have e : w (θ z) = θ z := parabolic_apply_eq hw hθ
    exact ⟨e.symm.trans hz, hker⟩
  · intro hz
    rw [hz.1]
    exact parabolic_apply_eq hw hz.2

omit [Finite ι] [P.IsReduced] in
theorem fixedPoints_eq_fixedFace {K : Set ι} {v : M ≃ₗ[ℤ] M} (hv : v ∈ parabolic P K)
    (hsub : ∀ z ∈ fixedPoints θ v, ∀ k ∈ K, P.coroot' k z = 0) :
    (fixedPoints θ v : Set M) = fixedFace P θ K := by
  ext z
  simp only [SetLike.mem_coe, mem_fixedPoints]
  constructor
  · intro hz
    exact ⟨hz.1, hsub z hz⟩
  · intro hz
    exact ⟨hz.1, parabolic_apply_eq hv hz.2⟩

theorem IsBasedAut.mem_parabolic_of_twistedFixed_eq (h : IsBasedAut P b θ σ) {J K : Set ι}
    (hJ : J ⊆ b.support) (hKJ : K ⊆ J) (hK : IsStable σ K) {w : M ≃ₗ[ℤ] M}
    (hw : w ∈ parabolic P J) (he : (twistedFixed θ w : Set M) = fixedFace P θ K) :
    w ∈ parabolic P K := by
  have hf := h.faceVector_mem_fixedFace hK
  rw [← he] at hf
  have hf' : w (faceVector b K) = faceVector b K := by
    have e := (h.faceVector_mem_fixedFace hK).1
    rw [SetLike.mem_coe, mem_twistedFixed, e] at hf
    exact hf
  exact mem_parabolic_of_apply_faceVector b hJ hKJ hw hf'

theorem IsBasedAut.mem_parabolic_of_fixedPoints_eq (h : IsBasedAut P b θ σ) {J K : Set ι}
    (hJ : J ⊆ b.support) (hKJ : K ⊆ J) (hK : IsStable σ K) {v : M ≃ₗ[ℤ] M}
    (hv : v ∈ parabolic P J) (he : (fixedPoints θ v : Set M) = fixedFace P θ K) :
    v ∈ parabolic P K := by
  have hf := h.faceVector_mem_fixedFace hK
  rw [← he] at hf
  exact mem_parabolic_of_apply_faceVector b hJ hKJ hv hf.2

/-! ### Decomposition of the fixed spaces -/

/-- Every fixed space of `w ∘ θ`, for `w` in a `θ`-stable standard parabolic subgroup, is moved by
the subgroup onto a face `fixedFace P θ K` of a `θ`-stable subset `K`. -/
theorem IsBasedAut.exists_twistedFixed_eq (h : IsBasedAut P b θ σ) {J : Set ι}
    (hJS : J ⊆ b.support) (hJ : IsStable σ J) {w : M ≃ₗ[ℤ] M} (hw : w ∈ parabolic P J) :
    ∃ K, K ⊆ J ∧ IsStable σ K ∧ ∃ u ∈ parabolic P J,
      u '' (twistedFixed θ w : Set M) = fixedFace P θ K := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨x, hxF, hx⟩ := exists_generic P.coroot' (twistedFixed θ w) Finset.univ
  obtain ⟨u, hu, hux⟩ := exists_isDominantOn b hJS x
  set K : Set ι := {j | j ∈ J ∧ P.coroot' j (u x) = 0} with hK_def
  set w' := u * w * (θ * u⁻¹ * θ⁻¹) with hw'_def
  have hw' : w' ∈ parabolic P J :=
    mul_mem (mul_mem hu hw) (h.conj_mem_parabolic hJ (inv_mem hu))
  have hF : (twistedFixed θ w' : Set M) = u '' (twistedFixed θ w : Set M) :=
    twistedFixed_conj θ u w
  have hux' : w' (θ (u x)) = u x := by
    have : u x ∈ (twistedFixed θ w' : Set M) := by
      rw [hF]; exact Set.mem_image_of_mem _ hxF
    exact this
  have hθd : IsDominantOn P J (θ (u x)) := h.isDominantOn_apply hJ hux
  have hfix : θ (u x) = u x :=
    (apply_eq_of_isDominantOn b hJS hθd hw' (by rw [hux']; exact hux)).symm.trans hux'
  have hw'x : w' (u x) = u x := by
    conv_lhs => rw [← hfix]
    exact hux'
  have hw'K : w' ∈ parabolic P K :=
    mem_parabolic_of_isDominantOn b hJS hux hw' (by rw [hw'x]; exact hux)
  have hKs : IsStable σ K := fun i => by
    have e : P.coroot' (σ i) (u x) = P.coroot' i (u x) := by
      conv_lhs => rw [← hfix]
      exact h.coroot_apply i (u x)
    simp only [hK_def, Set.mem_ofPred_eq, hJ i, e]
  have hsub : ∀ z ∈ twistedFixed θ w', ∀ k ∈ K, P.coroot' k z = 0 := by
    intro z hz k hk
    have hz' : z ∈ u '' (twistedFixed θ w : Set M) := by rw [← hF]; exact hz
    obtain ⟨z₀, hz₀, rfl⟩ := hz'
    obtain ⟨j, hj⟩ := exists_coroot_apply_eq (parabolic_le_reflectionGroup J hu) k
    rw [hj]
    have hjx : P.coroot' j x = 0 := by rw [← hj]; exact hk.2
    exact hx j (Finset.mem_univ _) hjx z₀ hz₀
  refine ⟨K, fun j hj => hj.1, hKs, u, hu, ?_⟩
  rw [← hF]
  exact h.twistedFixed_eq_fixedFace hKs hw'K hsub

/-- The analogue of `exists_twistedFixed_eq` for elements commuting with `θ`, acting on the
`θ`-fixed elements. -/
theorem IsBasedAut.exists_fixedPoints_eq (h : IsBasedAut P b θ σ) {J : Set ι}
    (hJS : J ⊆ b.support) (hJ : IsStable σ J) {v : M ≃ₗ[ℤ] M} (hv : v ∈ parabolic P J) :
    ∃ K, K ⊆ J ∧ IsStable σ K ∧ ∃ u ∈ fixedParabolic P θ J,
      u '' (fixedPoints θ v : Set M) = fixedFace P θ K := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨x, hxF, hx⟩ := exists_generic P.coroot' (fixedPoints θ v) Finset.univ
  obtain ⟨u, hu, huθ, hux⟩ := h.exists_fixed_isDominantOn hJS hJ hxF.1
  set K : Set ι := {j | j ∈ J ∧ P.coroot' j (u x) = 0} with hK_def
  set v' := u * v * u⁻¹ with hv'_def
  have hv' : v' ∈ parabolic P J := mul_mem (mul_mem hu hv) (inv_mem hu)
  have hF : (fixedPoints θ v' : Set M) = u '' (fixedPoints θ v : Set M) := fixedPoints_conj huθ v
  have hux' : u x ∈ fixedPoints θ v' := by
    have : u x ∈ (fixedPoints θ v' : Set M) := by
      rw [hF]; exact Set.mem_image_of_mem _ hxF
    exact this
  have hfix : θ (u x) = u x := hux'.1
  have hv'K : v' ∈ parabolic P K :=
    mem_parabolic_of_isDominantOn b hJS hux hv' (by rw [hux'.2]; exact hux)
  have hKs : IsStable σ K := fun i => by
    have e : P.coroot' (σ i) (u x) = P.coroot' i (u x) := by
      conv_lhs => rw [← hfix]
      exact h.coroot_apply i (u x)
    simp only [hK_def, Set.mem_ofPred_eq, hJ i, e]
  have hsub : ∀ z ∈ fixedPoints θ v', ∀ k ∈ K, P.coroot' k z = 0 := by
    intro z hz k hk
    have hz' : z ∈ u '' (fixedPoints θ v : Set M) := by rw [← hF]; exact hz
    obtain ⟨z₀, hz₀, rfl⟩ := hz'
    obtain ⟨j, hj⟩ := exists_coroot_apply_eq (parabolic_le_reflectionGroup J hu) k
    rw [hj]
    have hjx : P.coroot' j x = 0 := by rw [← hj]; exact hk.2
    exact hx j (Finset.mem_univ _) hjx z₀ hz₀
  refine ⟨K, fun j hj => hj.1, hKs, u, mem_fixedParabolic.mpr ⟨hu, huθ⟩, ?_⟩
  rw [← hF]
  exact fixedPoints_eq_fixedFace hv'K hsub

end Based

/-! ### Double counting -/

section Counting

/-- The number of pairs `(K', v)` with `act v (A K) = A K'`. -/
def pairCount {H I Y : Type*} (act : H → Y → Y) (A : I → Y) (K : I) : ℕ :=
  Nat.card {p : I × H // act p.2 (A K) = A p.1}

theorem pairCount_eq_sum {H I Y : Type*} [Fintype H] [Fintype I] (act : H → Y → Y) (A : I → Y)
    (K : I) : pairCount act A K = ∑ K₂ : I, Nat.card {u : H // act u (A K) = A K₂} := by
  rw [pairCount, Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype
    fun (K₂ : I) (u : H) => act u (A K) = A K₂), Nat.card_sigma]

/-- Double counting of the pairs `(x, (K, u))` with `act u (F x) = A K`: if every `x` has such a
pair, and each `(K, u)` belongs to exactly `e K` elements `x`, then
`#X = #H · ∑_K e K / pairCount act A K`. -/
theorem card_eq_mul_sum {X H I Y : Type*} [Fintype X] [Group H] [Fintype H] [Fintype I]
    (act : H → Y → Y) (hact : ∀ u v y, act (u * v) y = act u (act v y))
    (F : X → Y) (A : I → Y) (e : I → ℕ)
    (hex : ∀ x, ∃ K u, act u (F x) = A K)
    (he : ∀ K u, Nat.card {x // act u (F x) = A K} = e K) :
    (Nat.card X : ℚ) = Nat.card H * ∑ K, (e K : ℚ) / pairCount act A K := by
  classical
  have hfib : ∀ x K u, act u (F x) = A K →
      Nat.card {p : I × H // act p.2 (F x) = A p.1} = pairCount act A K := by
    intro x K u hu
    exact Nat.card_congr
      { toFun := fun p => ⟨(p.1.1, p.1.2 * u⁻¹), by
          show act (p.1.2 * u⁻¹) (A K) = A p.1.1
          rw [← hu, ← hact, inv_mul_cancel_right]
          exact p.2⟩
        invFun := fun p => ⟨(p.1.1, p.1.2 * u), by
          show act (p.1.2 * u) (F x) = A p.1.1
          rw [hact, hu]
          exact p.2⟩
        left_inv := fun p => Subtype.ext (Prod.ext rfl (inv_mul_cancel_right _ _))
        right_inv := fun p => Subtype.ext (Prod.ext rfl (mul_inv_cancel_right _ _)) }
  have hrow : ∀ x : X, ∑ p : I × H,
      (if act p.2 (F x) = A p.1 then (1 : ℚ) / pairCount act A p.1 else 0) = 1 := by
    intro x
    obtain ⟨K, u, hu⟩ := hex x
    have hc := hfib x K u hu
    have hpos : 0 < pairCount act A K := by
      rw [← hc]
      exact Nat.card_pos_iff.mpr ⟨⟨⟨(K, u), hu⟩⟩, inferInstance⟩
    have hterm : ∀ p : I × H,
        (if act p.2 (F x) = A p.1 then (1 : ℚ) / pairCount act A p.1 else 0) =
          if act p.2 (F x) = A p.1 then (1 : ℚ) / pairCount act A K else 0 := by
      intro p
      split_ifs with hp
      · rw [← hfib x p.1 p.2 hp, hc]
      · rfl
    rw [Finset.sum_congr rfl fun p _ => hterm p, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul]
    have hcard : ((Finset.univ.filter fun p : I × H => act p.2 (F x) = A p.1).card : ℚ) =
        pairCount act A K := by
      rw [← hc, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hcard]
    have : (pairCount act A K : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
    field_simp
  have hcol : ∀ p : I × H, ∑ x : X,
      (if act p.2 (F x) = A p.1 then (1 : ℚ) / pairCount act A p.1 else 0) =
        e p.1 / pairCount act A p.1 := by
    intro p
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← he p.1 p.2,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    ring
  calc (Nat.card X : ℚ) = ∑ x : X, ∑ p : I × H,
        (if act p.2 (F x) = A p.1 then (1 : ℚ) / pairCount act A p.1 else 0) := by
        rw [Finset.sum_congr rfl fun x _ => hrow x, Nat.card_eq_fintype_card]
        simp
    _ = ∑ p : I × H, ∑ x : X,
        (if act p.2 (F x) = A p.1 then (1 : ℚ) / pairCount act A p.1 else 0) :=
        Finset.sum_comm
    _ = ∑ p : I × H, (e p.1 : ℚ) / pairCount act A p.1 :=
        Finset.sum_congr rfl fun p _ => hcol p
    _ = ∑ K : I, ∑ _u : H, (e K : ℚ) / pairCount act A K := Fintype.sum_prod_type _
    _ = ∑ K : I, (Nat.card H : ℚ) * ((e K : ℚ) / pairCount act A K) := by
        refine Finset.sum_congr rfl fun K _ => ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    _ = _ := by rw [Finset.mul_sum]

theorem div_eq_div_of_mul_eq {e e' c c' w w' : ℚ} (hw : w ≠ 0) (hc : c ≠ 0) (hc' : c' ≠ 0)
    (h1 : e * w' = e' * w) (h2 : c * w' = c' * w) : e / c = e' / c' := by
  rw [div_eq_div_iff hc hc']
  apply mul_right_cancel₀ hw
  linear_combination c * h1 - e * h2

theorem mul_eq_mul_of_div_eq {e e' c c' w w' : ℚ} (hc : c ≠ 0) (hc' : c' ≠ 0)
    (h3 : e / c = e' / c') (h2 : c * w' = c' * w) : e * w' = e' * w := by
  rw [div_eq_div_iff hc hc'] at h3
  apply mul_right_cancel₀ hc'
  linear_combination w' * h3 + e' * h2

end Counting

/-! ### Fibres, chambers and the induction -/

section Main

variable {b : P.Base} {θ : M ≃ₗ[ℤ] M} {σ : Equiv.Perm ι} [Finite ι] [P.IsReduced]

omit [Finite ι] [P.IsReduced] in
theorem fixedParabolic_le (θ : M ≃ₗ[ℤ] M) (K : Set ι) :
    fixedParabolic P θ K ≤ parabolic P K :=
  inf_le_left

instance (θ : M ≃ₗ[ℤ] M) (K : Set ι) : Finite (fixedParabolic P θ K) :=
  Finite.of_injective _ (Subgroup.inclusion_injective (fixedParabolic_le θ K))

theorem IsBasedAut.card_twisted_fiber (h : IsBasedAut P b θ σ) {J K : Set ι}
    (hJS : J ⊆ b.support) (hJ : IsStable σ J) (hKJ : K ⊆ J) (hK : IsStable σ K)
    (u : parabolic P J) :
    Nat.card {w : parabolic P J //
        (u : M ≃ₗ[ℤ] M) '' (twistedFixed θ w : Set M) = fixedFace P θ K} =
      Nat.card (ellipticSet P θ K) := by
  set c : (M ≃ₗ[ℤ] M) → (M ≃ₗ[ℤ] M) :=
    fun w => (u : M ≃ₗ[ℤ] M) * w * (θ * (u : M ≃ₗ[ℤ] M)⁻¹ * θ⁻¹) with hc_def
  have hmem : ∀ w : {w : parabolic P J //
      (u : M ≃ₗ[ℤ] M) '' (twistedFixed θ w : Set M) = fixedFace P θ K},
      c w.1 ∈ ellipticSet P θ K := by
    intro w
    have hcJ : c w.1 ∈ parabolic P J :=
      mul_mem (mul_mem u.2 w.1.2) (h.conj_mem_parabolic hJ (inv_mem u.2))
    have hF : (twistedFixed θ (c w.1) : Set M) = fixedFace P θ K := by
      rw [hc_def, twistedFixed_conj]
      exact w.2
    exact ⟨h.mem_parabolic_of_twistedFixed_eq hJS hKJ hK hcJ hF, hF⟩
  refine Nat.card_eq_of_bijective (fun w => ⟨c w.1, hmem w⟩) ⟨fun w₁ w₂ he => ?_, fun w' => ?_⟩
  · have e : c w₁.1 = c w₂.1 := congrArg Subtype.val he
    exact Subtype.ext (Subtype.ext (mul_left_cancel (mul_right_cancel e)))
  · obtain ⟨w', hw'K, hw'F⟩ := w'
    set w : M ≃ₗ[ℤ] M := (u : M ≃ₗ[ℤ] M)⁻¹ * w' * (θ * u * θ⁻¹) with hw_def
    have hwJ : w ∈ parabolic P J :=
      mul_mem (mul_mem (inv_mem u.2) (parabolic_mono hKJ hw'K)) (h.conj_mem_parabolic hJ u.2)
    have hcw : c w = w' := by
      rw [hc_def, hw_def]
      group
    refine ⟨⟨⟨w, hwJ⟩, ?_⟩, Subtype.ext hcw⟩
    change (u : M ≃ₗ[ℤ] M) '' (twistedFixed θ w : Set M) = fixedFace P θ K
    rw [← twistedFixed_conj θ (u : M ≃ₗ[ℤ] M) w]
    change (twistedFixed θ (c w) : Set M) = _
    rw [hcw]
    exact hw'F

theorem IsBasedAut.card_fixed_fiber (h : IsBasedAut P b θ σ) {J K : Set ι}
    (hJS : J ⊆ b.support) (hKJ : K ⊆ J) (hK : IsStable σ K) (u : fixedParabolic P θ J) :
    Nat.card {v : fixedParabolic P θ J //
        (u : M ≃ₗ[ℤ] M) '' (fixedPoints θ v : Set M) = fixedFace P θ K} =
      Nat.card (fixedEllipticSet P θ K) := by
  obtain ⟨huJ, huθ⟩ := mem_fixedParabolic.mp u.2
  set c : (M ≃ₗ[ℤ] M) → (M ≃ₗ[ℤ] M) :=
    fun v => (u : M ≃ₗ[ℤ] M) * v * (u : M ≃ₗ[ℤ] M)⁻¹ with hc_def
  have hmem : ∀ v : {v : fixedParabolic P θ J //
      (u : M ≃ₗ[ℤ] M) '' (fixedPoints θ v : Set M) = fixedFace P θ K},
      c v.1 ∈ fixedEllipticSet P θ K := by
    intro v
    obtain ⟨hvJ, hvθ⟩ := mem_fixedParabolic.mp v.1.2
    have hcJ : c v.1 ∈ parabolic P J := mul_mem (mul_mem huJ hvJ) (inv_mem huJ)
    have hcθ : θ * c v.1 * θ⁻¹ = c v.1 := by
      calc θ * c v.1 * θ⁻¹ = (θ * u * θ⁻¹) * (θ * v.1 * θ⁻¹) * (θ * u * θ⁻¹)⁻¹ := by
            rw [hc_def]; group
        _ = c v.1 := by rw [huθ, hvθ]
    have hF : (fixedPoints θ (c v.1) : Set M) = fixedFace P θ K := by
      rw [hc_def, fixedPoints_conj huθ]
      exact v.2
    exact ⟨mem_fixedParabolic.mpr ⟨h.mem_parabolic_of_fixedPoints_eq hJS hKJ hK hcJ hF, hcθ⟩, hF⟩
  refine Nat.card_eq_of_bijective (fun v => ⟨c v.1, hmem v⟩) ⟨fun v₁ v₂ he => ?_, fun v' => ?_⟩
  · have e : c v₁.1 = c v₂.1 := congrArg Subtype.val he
    exact Subtype.ext (Subtype.ext (mul_left_cancel (mul_right_cancel e)))
  · obtain ⟨v', hv'K, hv'F⟩ := v'
    obtain ⟨hv'K', hv'θ⟩ := mem_fixedParabolic.mp hv'K
    set v : M ≃ₗ[ℤ] M := (u : M ≃ₗ[ℤ] M)⁻¹ * v' * u with hv_def
    have hvθ : θ * v * θ⁻¹ = v := by
      calc θ * v * θ⁻¹ = (θ * u * θ⁻¹)⁻¹ * (θ * v' * θ⁻¹) * (θ * u * θ⁻¹) := by
            rw [hv_def]; group
        _ = v := by rw [huθ, hv'θ]
    have hvJ : v ∈ fixedParabolic P θ J :=
      mem_fixedParabolic.mpr ⟨mul_mem (mul_mem (inv_mem huJ) (parabolic_mono hKJ hv'K')) huJ, hvθ⟩
    have hcv : c v = v' := by
      rw [hc_def, hv_def]
      group
    refine ⟨⟨⟨v, hvJ⟩, ?_⟩, Subtype.ext hcv⟩
    change (u : M ≃ₗ[ℤ] M) '' (fixedPoints θ v : Set M) = fixedFace P θ K
    rw [← fixedPoints_conj huθ v]
    change (fixedPoints θ (c v) : Set M) = _
    rw [hcv]
    exact hv'F

/-- Two elements of the reflection group differing by an element of `parabolic P K`, whose
inverses both send the sum of the positive roots to elements dominant on `K`, coincide. -/
theorem eq_of_isDominantOn_inv_rho2 (b : P.Base) {K : Set ι} (hK : K ⊆ b.support)
    {m m' : M ≃ₗ[ℤ] M} (hm : m ∈ reflectionGroup P) (hmm' : m⁻¹ * m' ∈ parabolic P K)
    (hd : IsDominantOn P K (m⁻¹ (rho2 b))) (hd' : IsDominantOn P K (m'⁻¹ (rho2 b))) :
    m = m' := by
  have hu : m'⁻¹ * m ∈ parabolic P K := by
    have := inv_mem hmm'
    rwa [mul_inv_rev, inv_inv] at this
  have hreg : ∀ j ∈ K, P.coroot' j (m⁻¹ (rho2 b)) ≠ 0 := fun j _ => by
    obtain ⟨k, hk⟩ := exists_coroot_apply_eq (inv_mem hm) j
    rw [hk]
    exact coroot_rho2_ne_zero b k
  have hux : IsDominantOn P K ((m'⁻¹ * m) (m⁻¹ (rho2 b))) := by
    change IsDominantOn P K (m'⁻¹ (m (m.symm (rho2 b))))
    rwa [m.apply_symm_apply]
  exact (inv_mul_eq_one.mp (eq_one_of_isDominantOn b hK hd hreg hu hux)).symm

/-- Chamber count: for `θ`-stable `K, K₂ ⊆ J`, the elements of `parabolic P J` moving
`fixedFace P θ K` onto `fixedFace P θ K₂` form `n` cosets of `parabolic P K`, and those commuting
with `θ` form `n` cosets of `fixedParabolic P θ K`, for the same `n`. -/
theorem IsBasedAut.chamber_count (h : IsBasedAut P b θ σ) {J K K₂ : Set ι}
    (hJS : J ⊆ b.support) (hJ : IsStable σ J) (hKJ : K ⊆ J) (hK : IsStable σ K) :
    Nat.card {x : parabolic P J // (x : M ≃ₗ[ℤ] M) '' fixedFace P θ K = fixedFace P θ K₂} *
        Nat.card (fixedParabolic P θ K) =
      Nat.card {x : fixedParabolic P θ J //
          (x : M ≃ₗ[ℤ] M) '' fixedFace P θ K = fixedFace P θ K₂} *
        Nat.card (parabolic P K) := by
  have hKS : K ⊆ b.support := hKJ.trans hJS
  have himg : ∀ m u : M ≃ₗ[ℤ] M, u ∈ parabolic P K →
      m '' fixedFace P θ K = fixedFace P θ K₂ → (m * u) '' fixedFace P θ K = fixedFace P θ K₂ :=
    fun m u hu hm => by rw [image_mul, image_fixedFace hu, hm]
  have hfixC : ∀ m : M ≃ₗ[ℤ] M, m ∈ parabolic P J → m '' fixedFace P θ K = fixedFace P θ K₂ →
      IsDominantOn P K (m⁻¹ (rho2 b)) → θ * m * θ⁻¹ = m := by
    intro m hmJ hmA hmd
    have hm₂J : θ * m * θ⁻¹ ∈ parabolic P J := h.conj_mem_parabolic hJ hmJ
    have hf := h.faceVector_mem_fixedFace hK
    have hmf : m (faceVector b K) ∈ fixedFace P θ K₂ := by
      rw [← hmA]
      exact Set.mem_image_of_mem _ hf
    have hfix : (m⁻¹ * (θ * m * θ⁻¹)) (faceVector b K) = faceVector b K := by
      change m.symm (θ (m (θ.symm (faceVector b K)))) = faceVector b K
      rw [θ.symm_apply_eq.mpr hf.1.symm, hmf.1, m.symm_apply_apply]
    have hW : m⁻¹ * (θ * m * θ⁻¹) ∈ parabolic P K :=
      mem_parabolic_of_apply_faceVector b hJS hKJ (mul_mem (inv_mem hmJ) hm₂J) hfix
    have hd₂ : IsDominantOn P K ((θ * m * θ⁻¹)⁻¹ (rho2 b)) := by
      have e1 : (θ * m * θ⁻¹)⁻¹ = θ * m⁻¹ * θ⁻¹ := by group
      rw [e1]
      change IsDominantOn P K (θ (m.symm (θ.symm (rho2 b))))
      rw [θ.symm_apply_eq.mpr h.apply_rho2.symm]
      exact h.isDominantOn_apply hK hmd
    exact (eq_of_isDominantOn_inv_rho2 b hKS (parabolic_le_reflectionGroup J hmJ) hW hmd
      hd₂).symm
  let C := {m : parabolic P J // (m : M ≃ₗ[ℤ] M) '' fixedFace P θ K = fixedFace P θ K₂ ∧
    IsDominantOn P K ((m : M ≃ₗ[ℤ] M)⁻¹ (rho2 b))}
  have hinj : ∀ (m m' : C) (u u' : M ≃ₗ[ℤ] M), u ∈ parabolic P K → u' ∈ parabolic P K →
      (m : M ≃ₗ[ℤ] M) * u = (m' : M ≃ₗ[ℤ] M) * u' → m = m' ∧ u = u' := by
    intro m m' u u' hu hu' e
    have e2 : (m' : M ≃ₗ[ℤ] M) = m * u * u'⁻¹ := by rw [e]; group
    have hmm' : ((m : M ≃ₗ[ℤ] M))⁻¹ * m' ∈ parabolic P K := by
      have e3 : ((m : M ≃ₗ[ℤ] M))⁻¹ * m' = u * u'⁻¹ := by rw [e2]; group
      rw [e3]
      exact mul_mem hu (inv_mem hu')
    have hmeq : (m : M ≃ₗ[ℤ] M) = m' := eq_of_isDominantOn_inv_rho2 b hKS
      (parabolic_le_reflectionGroup J m.1.2) hmm' m.2.2 m'.2.2
    have hm : m = m' := Subtype.ext (Subtype.ext hmeq)
    refine ⟨hm, ?_⟩
    rw [hmeq] at e
    exact mul_left_cancel e
  have hsurj : ∀ x : parabolic P J, (x : M ≃ₗ[ℤ] M) '' fixedFace P θ K = fixedFace P θ K₂ →
      ∃ (m : C) (u : M ≃ₗ[ℤ] M), u ∈ parabolic P K ∧ (m : M ≃ₗ[ℤ] M) * u = x := by
    intro x hx
    obtain ⟨u, hu, hud⟩ := exists_isDominantOn b hKS ((x : M ≃ₗ[ℤ] M)⁻¹ (rho2 b))
    refine ⟨⟨⟨x * u⁻¹, mul_mem x.2 (parabolic_mono hKJ (inv_mem hu))⟩,
      himg _ _ (inv_mem hu) hx, ?_⟩, u, hu, by group⟩
    change IsDominantOn P K (((x : M ≃ₗ[ℤ] M) * u⁻¹)⁻¹ (rho2 b))
    rw [mul_inv_rev, inv_inv]
    exact hud
  have hcard1 : Nat.card (C × parabolic P K) =
      Nat.card {x : parabolic P J // (x : M ≃ₗ[ℤ] M) '' fixedFace P θ K = fixedFace P θ K₂} := by
    refine Nat.card_eq_of_bijective (fun p => ⟨⟨p.1.1 * p.2, mul_mem p.1.1.2
      (parabolic_mono hKJ p.2.2)⟩, himg _ _ p.2.2 p.1.2.1⟩) ⟨?_, ?_⟩
    · rintro ⟨m, u⟩ ⟨m', u'⟩ he
      have e : (m : M ≃ₗ[ℤ] M) * u = (m' : M ≃ₗ[ℤ] M) * u' :=
        congrArg (fun z => ((z.1 : parabolic P J) : M ≃ₗ[ℤ] M)) he
      obtain ⟨hm, hu⟩ := hinj m m' u u' u.2 u'.2 e
      rw [hm, Subtype.ext hu]
    · rintro ⟨x, hx⟩
      obtain ⟨m, u, hu, hmu⟩ := hsurj x hx
      exact ⟨(m, ⟨u, hu⟩), Subtype.ext (Subtype.ext hmu)⟩
  have hcard2 : Nat.card (C × fixedParabolic P θ K) =
      Nat.card {x : fixedParabolic P θ J //
        (x : M ≃ₗ[ℤ] M) '' fixedFace P θ K = fixedFace P θ K₂} := by
    have hmθ : ∀ m : C, θ * (m : M ≃ₗ[ℤ] M) * θ⁻¹ = m := fun m =>
      hfixC m m.1.2 m.2.1 m.2.2
    refine Nat.card_eq_of_bijective (fun p => ⟨⟨p.1.1 * p.2, mem_fixedParabolic.mpr
      ⟨mul_mem p.1.1.2 (parabolic_mono hKJ (fixedParabolic_le θ K p.2.2)), by
        obtain ⟨-, hpθ⟩ := mem_fixedParabolic.mp p.2.2
        calc θ * ((p.1.1 : M ≃ₗ[ℤ] M) * p.2) * θ⁻¹ =
              (θ * (p.1.1 : M ≃ₗ[ℤ] M) * θ⁻¹) * (θ * p.2 * θ⁻¹) := by group
          _ = _ := by rw [hmθ p.1, hpθ]⟩⟩,
      himg _ _ (fixedParabolic_le θ K p.2.2) p.1.2.1⟩) ⟨?_, ?_⟩
    · rintro ⟨m, u⟩ ⟨m', u'⟩ he
      have e : (m : M ≃ₗ[ℤ] M) * u = (m' : M ≃ₗ[ℤ] M) * u' :=
        congrArg (fun z => ((z.1 : fixedParabolic P θ J) : M ≃ₗ[ℤ] M)) he
      obtain ⟨hm, hu⟩ := hinj m m' u u' (fixedParabolic_le θ K u.2)
        (fixedParabolic_le θ K u'.2) e
      rw [hm, Subtype.ext hu]
    · rintro ⟨x, hx⟩
      obtain ⟨hxJ, hxθ⟩ := mem_fixedParabolic.mp x.2
      obtain ⟨m, u, hu, hmu⟩ := hsurj ⟨x, hxJ⟩ hx
      have huθ : θ * u * θ⁻¹ = u := by
        have e : u = (m : M ≃ₗ[ℤ] M)⁻¹ * x := by
          rw [← hmu]
          group
        calc θ * u * θ⁻¹ = (θ * (m : M ≃ₗ[ℤ] M) * θ⁻¹)⁻¹ * (θ * x * θ⁻¹) := by
              rw [e]; group
          _ = u := by rw [hmθ m, hxθ, e]
      exact ⟨(m, ⟨u, mem_fixedParabolic.mpr ⟨hu, huθ⟩⟩), Subtype.ext (Subtype.ext hmu)⟩
  rw [← hcard1, ← hcard2, Nat.card_prod, Nat.card_prod]
  ring

theorem IsBasedAut.card_ellipticSet_mul (h : IsBasedAut P b θ σ) :
    ∀ n, ∀ J : Set ι, J.ncard = n → J ⊆ b.support → IsStable σ J →
      Nat.card (ellipticSet P θ J) * Nat.card (fixedParabolic P θ J) =
        Nat.card (fixedEllipticSet P θ J) * Nat.card (parabolic P J) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro J hn hJS hJ
  let I := {K : Set ι // K ⊆ J ∧ IsStable σ K}
  let _ : Fintype I := Fintype.ofFinite I
  let _ : Fintype (parabolic P J) := Fintype.ofFinite _
  let _ : Fintype (fixedParabolic P θ J) := Fintype.ofFinite _
  let A : I → Set M := fun K => fixedFace P θ K.1
  let act : parabolic P J → Set M → Set M := fun u S => (u : M ≃ₗ[ℤ] M) '' S
  let act' : fixedParabolic P θ J → Set M → Set M := fun u S => (u : M ≃ₗ[ℤ] M) '' S
  have htw := card_eq_mul_sum act (fun u v S => image_mul _ _ S)
    (fun w : parabolic P J => (twistedFixed θ w : Set M)) A
    (fun K => Nat.card (ellipticSet P θ K.1))
    (fun w => by
      obtain ⟨K, hKJ, hK, u, hu, hF⟩ := h.exists_twistedFixed_eq hJS hJ w.2
      exact ⟨⟨K, hKJ, hK⟩, ⟨u, hu⟩, hF⟩)
    (fun K u => h.card_twisted_fiber hJS hJ K.2.1 K.2.2 u)
  have hfx := card_eq_mul_sum act' (fun u v S => image_mul _ _ S)
    (fun v : fixedParabolic P θ J => (fixedPoints θ v : Set M)) A
    (fun K => Nat.card (fixedEllipticSet P θ K.1))
    (fun v => by
      obtain ⟨K, hKJ, hK, u, hu, hF⟩ :=
        h.exists_fixedPoints_eq hJS hJ (mem_fixedParabolic.mp v.2).1
      exact ⟨⟨K, hKJ, hK⟩, ⟨u, hu⟩, hF⟩)
    (fun K u => h.card_fixed_fiber hJS K.2.1 K.2.2 u)
  have hWJ : (Nat.card (parabolic P J) : ℚ) ≠ 0 := by
    have : 0 < Nat.card (parabolic P J) := Nat.card_pos
    exact_mod_cast this.ne'
  have hWJ' : (Nat.card (fixedParabolic P θ J) : ℚ) ≠ 0 := by
    have : 0 < Nat.card (fixedParabolic P θ J) := Nat.card_pos
    exact_mod_cast this.ne'
  have hsum1 : ∑ K : I, (Nat.card (ellipticSet P θ K.1) : ℚ) / pairCount act A K = 1 := by
    have h2 : (Nat.card (parabolic P J) : ℚ) *
        ((∑ K : I, (Nat.card (ellipticSet P θ K.1) : ℚ) / pairCount act A K) - 1) = 0 := by
      rw [mul_sub, mul_one, ← htw, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hWJ)
  have hsum2 : ∑ K : I, (Nat.card (fixedEllipticSet P θ K.1) : ℚ) / pairCount act' A K = 1 := by
    have h2 : (Nat.card (fixedParabolic P θ J) : ℚ) *
        ((∑ K : I, (Nat.card (fixedEllipticSet P θ K.1) : ℚ) / pairCount act' A K) - 1) = 0 := by
      rw [mul_sub, mul_one, ← hfx, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hWJ')
  have hpc : ∀ K : I, (pairCount act A K : ℚ) ≠ 0 := fun K => by
    have : 0 < pairCount act A K :=
      Nat.card_pos_iff.mpr ⟨⟨⟨(K, 1), image_fixedFace (one_mem _)⟩⟩, inferInstance⟩
    exact_mod_cast this.ne'
  have hpc' : ∀ K : I, (pairCount act' A K : ℚ) ≠ 0 := fun K => by
    have : 0 < pairCount act' A K :=
      Nat.card_pos_iff.mpr ⟨⟨⟨(K, 1), image_fixedFace (one_mem _)⟩⟩, inferInstance⟩
    exact_mod_cast this.ne'
  have hch : ∀ K : I, (pairCount act A K : ℚ) * Nat.card (fixedParabolic P θ K.1) =
      pairCount act' A K * Nat.card (parabolic P K.1) := by
    intro K
    rw [pairCount_eq_sum, pairCount_eq_sum]
    push_cast
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun K₂ _ => ?_
    exact_mod_cast h.chamber_count hJS hJ K.2.1 K.2.2
  set J₀ : I := ⟨J, subset_rfl, hJ⟩ with hJ₀
  have hterm : ∀ K : I, K ≠ J₀ → (Nat.card (ellipticSet P θ K.1) : ℚ) / pairCount act A K =
      (Nat.card (fixedEllipticSet P θ K.1) : ℚ) / pairCount act' A K := by
    intro K hK
    have hlt : K.1.ncard < n := by
      rw [← hn]
      exact Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr
        ⟨K.2.1, fun e => hK (Subtype.ext e)⟩)
    have hih := ih _ hlt K.1 rfl (K.2.1.trans hJS) K.2.2
    have hWK : (Nat.card (parabolic P K.1) : ℚ) ≠ 0 := by
      have : 0 < Nat.card (parabolic P K.1) := Nat.card_pos
      exact_mod_cast this.ne'
    exact div_eq_div_of_mul_eq hWK (hpc K) (hpc' K) (by exact_mod_cast hih) (hch K)
  have hrest : ∑ K ∈ Finset.univ.erase J₀,
        (Nat.card (ellipticSet P θ K.1) : ℚ) / pairCount act A K =
      ∑ K ∈ Finset.univ.erase J₀,
        (Nat.card (fixedEllipticSet P θ K.1) : ℚ) / pairCount act' A K :=
    Finset.sum_congr rfl fun K hK => hterm K (Finset.ne_of_mem_erase hK)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ J₀)] at hsum1 hsum2
  have hJterm : (Nat.card (ellipticSet P θ J₀.1) : ℚ) / pairCount act A J₀ =
      (Nat.card (fixedEllipticSet P θ J₀.1) : ℚ) / pairCount act' A J₀ := by
    linarith
  have hfin := mul_eq_mul_of_div_eq (hpc J₀) (hpc' J₀) hJterm (hch J₀)
  exact_mod_cast hfin

omit [Finite ι] [P.IsReduced] in
theorem word_mem_parabolic (b : P.Base) (L : List b.support) :
    word b L ∈ parabolic P b.support := by
  induction L with
  | nil => exact one_mem _
  | cons a L ih =>
    rw [word_cons]
    exact mul_mem (reflection_mem_parabolic a.2) ih

theorem parabolic_support_eq (b : P.Base) : parabolic P b.support = reflectionGroup P := by
  refine le_antisymm (parabolic_le_reflectionGroup _) ((Subgroup.closure_le _).mpr ?_)
  rintro _ ⟨i, rfl⟩
  obtain ⟨L, hL⟩ := exists_word_eq_reflection b i
  rw [← hL]
  exact word_mem_parabolic b L

/-- Folding identity for elliptic elements, for the whole base. -/
theorem IsBasedAut.card_ellipticSet_support (h : IsBasedAut P b θ σ) :
    Nat.card (ellipticSet P θ b.support) * Nat.card (fixedParabolic P θ b.support) =
      Nat.card (fixedEllipticSet P θ b.support) * Nat.card (parabolic P b.support) :=
  h.card_ellipticSet_mul _ _ rfl subset_rfl fun i => h.mem_support_iff i

end Main

end Langlands.LinearAlgebra.FoldingElliptic

namespace Langlands.LinearAlgebra
open FoldingElliptic

theorem foldingElliptic : FoldingEllipticStatement := by
  intro ι M N _ _ _ P _ b θ σ hr hc hb
  have h : IsBasedAut P b θ σ := ⟨hr,hc,hb⟩
  have he := h.card_ellipticSet_support
  unfold ellipticSet fixedEllipticSet fixedParabolic at he
  rw [parabolic_support_eq b] at he
  exact he

end Langlands.LinearAlgebra
