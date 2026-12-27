import Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointForm

/-! # Isotropic eigenvectors of block diagonal isometries -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight ClassicalPinned MatrixWeight PinnedRoot OppositeRoot
open scoped Matrix

namespace ClassicalAdjoint

namespace AntiForm

section Eigen

variable {d : ℕ}

theorem mulVec_single_col (M : Mat d) (a : Fin d) : M *ᵥ Pi.single a 1 = fun i => M i a := by
  funext i
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- A matrix preserving a nonzero subspace has an eigenvector in it. -/
theorem exists_eigen_of_stable (x : Mat d) {W : Submodule ℂ (Fin d → ℂ)}
    (hW : ∀ v ∈ W, x *ᵥ v ∈ W) (hne : W ≠ ⊥) :
    ∃ v ∈ W, v ≠ 0 ∧ ∃ μ : ℂ, x *ᵥ v = μ • v := by
  have hW' : ∀ v ∈ W, Matrix.toLin' x v ∈ W := fun v hv => by
    rw [Matrix.toLin'_apply]; exact hW v hv
  let φ : Module.End ℂ W := (Matrix.toLin' x).restrict hW'
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hne
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue φ
  obtain ⟨w, hw⟩ := hμ.exists_hasEigenvector
  refine ⟨w.1, w.2, fun h => hw.2 (Subtype.ext h), μ, ?_⟩
  have := congrArg Subtype.val hw.apply_eq_smul
  simpa [φ, LinearMap.restrict_apply, Matrix.toLin'_apply] using this

/-- The linear form `w ↦ bil S v w`. -/
def bilR (S : Signs d) (v : Fin d → ℂ) : (Fin d → ℂ) →ₗ[ℂ] ℂ where
  toFun w := bil S v w
  map_add' w w' := bil_add_right S v w w'
  map_smul' t w := by rw [bil_smul_right]; rfl

theorem bilR_apply (S : Signs d) (v w : Fin d → ℂ) : bilR S v w = bil S v w := rfl

/-- Cutting a subspace by a hyperplane lowers its dimension by at most one. -/
theorem finrank_inf_ker (W : Submodule ℂ (Fin d → ℂ)) (φ : (Fin d → ℂ) →ₗ[ℂ] ℂ) :
    Module.finrank ℂ W ≤ Module.finrank ℂ (W ⊓ LinearMap.ker φ : Submodule ℂ (Fin d → ℂ)) + 1 := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq W (LinearMap.ker φ)
  have h2 := LinearMap.finrank_range_add_finrank_ker φ
  have h3 : Module.finrank ℂ (LinearMap.range φ) ≤ 1 := by
    have := Submodule.finrank_le (LinearMap.range φ)
    rwa [Module.finrank_self] at this
  have h4 := Submodule.finrank_le (W ⊔ LinearMap.ker φ)
  omega

/-- The eigenvalue of an anisotropic eigenvector of an isometry is `±1`. -/
theorem eigen_sq {S : Signs d} {x : Mat d} (hx : Iso S x) {v : Fin d → ℂ} {μ : ℂ}
    (hv : x *ᵥ v = μ • v) (hvv : bil S v v ≠ 0) : μ * μ = 1 := by
  have h := bil_mulVec hx v v
  rw [hv, bil_smul_left, bil_smul_right] at h
  have h' : (μ * μ - 1) * bil S v v = 0 := by linear_combination h
  rcases mul_eq_zero.mp h' with h'' | h''
  · linear_combination h''
  · exact absurd h'' hvv

/-- The orthogonal of an eigenvector with nonzero eigenvalue inside a stable subspace is
stable. -/
theorem stable_inf_ker {S : Signs d} {x : Mat d} (hx : Iso S x) {W : Submodule ℂ (Fin d → ℂ)}
    (hW : ∀ v ∈ W, x *ᵥ v ∈ W) {v : Fin d → ℂ} {μ : ℂ} (hv : x *ᵥ v = μ • v) (hμ : μ ≠ 0) :
    ∀ w ∈ W ⊓ LinearMap.ker (bilR S v), x *ᵥ w ∈ W ⊓ LinearMap.ker (bilR S v) := by
  intro w hw
  rw [Submodule.mem_inf, LinearMap.mem_ker, bilR_apply] at hw ⊢
  refine ⟨hW w hw.1, ?_⟩
  have h := bil_mulVec hx v w
  rw [hv, bil_smul_left, hw.2] at h
  exact (mul_eq_zero.mp h).resolve_left hμ

/-- Two orthogonal anisotropic eigenvectors with the same eigenvalue span an isotropic
eigenvector. -/
theorem isotropic_of_pair {S : Signs d} {x : Mat d} {W : Submodule ℂ (Fin d → ℂ)}
    {p q : Fin d → ℂ} {κ : ℂ} (hpW : p ∈ W) (hqW : q ∈ W) (hp : x *ᵥ p = κ • p)
    (hq : x *ᵥ q = κ • q) (hpq : bil S p q = 0) (hpp : bil S p p ≠ 0) (hqq : bil S q q ≠ 0) :
    ∃ v ∈ W, v ≠ 0 ∧ bil S v v = 0 ∧ ∃ μ : ℂ, x *ᵥ v = μ • v := by
  obtain ⟨t, ht⟩ := IsAlgClosed.isSquare (-bil S p p / bil S q q)
  have hqp : bil S q p = 0 := by rw [bil_comm, hpq, mul_zero]
  have ht' : t * t * bil S q q = -bil S p p := by rw [← ht, div_mul_cancel₀ _ hqq]
  refine ⟨p + t • q, W.add_mem hpW (W.smul_mem t hqW), ?_, ?_, κ, ?_⟩
  · intro h
    have h' := congrArg (fun v => bil S v p) h
    simp only [bil_add_left, bil_smul_left, hqp, mul_zero, add_zero, bil_zero_left] at h'
    exact hpp h'
  · rw [bil_add_left, bil_add_right, bil_add_right, bil_smul_left, bil_smul_left,
      bil_smul_right, bil_smul_right, hpq, hqp]
    linear_combination ht'
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, hp, hq, smul_add, smul_comm κ t q]

/-- An isometry preserving a subspace of dimension at least three has an isotropic
eigenvector in it. -/
theorem exists_isotropic_of_three {S : Signs d} {x : Mat d} (hx : Iso S x)
    {W : Submodule ℂ (Fin d → ℂ)} (hW : ∀ v ∈ W, x *ᵥ v ∈ W) (h3 : 3 ≤ Module.finrank ℂ W) :
    ∃ v ∈ W, v ≠ 0 ∧ bil S v v = 0 ∧ ∃ μ : ℂ, x *ᵥ v = μ • v := by
  have ne_bot : ∀ U : Submodule ℂ (Fin d → ℂ), 1 ≤ Module.finrank ℂ U → U ≠ ⊥ := by
    intro U hU h
    rw [h, finrank_bot] at hU
    omega
  obtain ⟨v, hvW, hv0, l1, hv⟩ := exists_eigen_of_stable x hW (ne_bot W (by omega))
  by_cases hvv : bil S v v = 0
  · exact ⟨v, hvW, hv0, hvv, l1, hv⟩
  have hl1 := eigen_sq hx hv hvv
  have hl10 : l1 ≠ 0 := fun h => by rw [h, zero_mul] at hl1; exact zero_ne_one hl1
  have hW1 := stable_inf_ker hx hW hv hl10
  have h1 : 2 ≤ Module.finrank ℂ (W ⊓ LinearMap.ker (bilR S v) : Submodule ℂ (Fin d → ℂ)) := by
    have := finrank_inf_ker W (bilR S v); omega
  obtain ⟨u, huW1, hu0, l2, hu⟩ := exists_eigen_of_stable x hW1 (ne_bot _ (by omega))
  have huW : u ∈ W := (Submodule.mem_inf.mp huW1).1
  have hvu : bil S v u = 0 := (Submodule.mem_inf.mp huW1).2
  by_cases huu : bil S u u = 0
  · exact ⟨u, huW, hu0, huu, l2, hu⟩
  have hl2 := eigen_sq hx hu huu
  have hl20 : l2 ≠ 0 := fun h => by rw [h, zero_mul] at hl2; exact zero_ne_one hl2
  have hW2 := stable_inf_ker hx hW1 hu hl20
  have h2 : 1 ≤ Module.finrank ℂ
      ((W ⊓ LinearMap.ker (bilR S v)) ⊓ LinearMap.ker (bilR S u) : Submodule ℂ (Fin d → ℂ)) := by
    have := finrank_inf_ker (W ⊓ LinearMap.ker (bilR S v)) (bilR S u); omega
  obtain ⟨z, hzW2, hz0, l3, hz⟩ := exists_eigen_of_stable x hW2 (ne_bot _ h2)
  have hzW1 := (Submodule.mem_inf.mp hzW2).1
  have hzW : z ∈ W := (Submodule.mem_inf.mp hzW1).1
  have hvz : bil S v z = 0 := (Submodule.mem_inf.mp hzW1).2
  have huz : bil S u z = 0 := (Submodule.mem_inf.mp hzW2).2
  by_cases hzz : bil S z z = 0
  · exact ⟨z, hzW, hz0, hzz, l3, hz⟩
  have hl3 := eigen_sq hx hz hzz
  by_cases e1 : l1 = l2
  · subst e1; exact isotropic_of_pair hvW huW hv hu hvu hvv huu
  by_cases e2 : l1 = l3
  · subst e2; exact isotropic_of_pair hvW hzW hv hz hvz hvv hzz
  have opp : ∀ l, l * l = 1 → l1 ≠ l → l = -l1 := by
    intro l hl hne
    have : (l1 - l) * (l1 + l) = 0 := by linear_combination hl1 - hl
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) hne
    · linear_combination h
  have e3 : l2 = l3 := by rw [opp l2 hl2 e1, opp l3 hl3 e2]
  subst e3
  exact isotropic_of_pair huW hzW hu hz huz huu hzz

end Eigen

section Isotropic

variable {d : ℕ} {T : Type} [AddCommGroup T] [DecidableEq T]

/-- A block diagonal isometry of determinant one has an isotropic eigenvector supported on
the class of the coordinate `0`. When the form is symmetric, the class of `0` is `0` and no
inner coordinate has class `0`, this eigenvector has a nonzero coordinate at `0`. -/
theorem exists_isotropic_eigen (S : Signs (d + 2)) {c : Fin (d + 2) → T}
    (hc : ∀ a, c a.rev = -c a) (hT : ∀ γ : T, γ + γ = 0 → γ = 0) {x : Mat (d + 2)}
    (hx : Iso S x) (hdet : x.det = 1) (hb : Blocks c false x) :
    ∃ f : Fin (d + 2) → ℂ, f ≠ 0 ∧ f ∈ classSpace c (c 0) ∧ bil S f f = 0 ∧
      (∃ μ : ℂ, x *ᵥ f = μ • f) ∧
      (S.ε ≠ -1 → c 0 = 0 → (∀ b, c (inner b) ≠ 0) → f 0 ≠ 0) := by
  have hW : ∀ v ∈ classSpace c (c 0), x *ᵥ v ∈ classSpace c (c 0) :=
    fun v hv => mulVec_mem_classSpace hb hv
  have he0 : (Pi.single 0 1 : Fin (d + 2) → ℂ) ∈ classSpace c (c 0) :=
    single_mem_classSpace c 0
  have he0ne : (Pi.single 0 1 : Fin (d + 2) → ℂ) ≠ 0 := by
    intro h
    have h1 := congrFun h 0
    simp at h1
  have hne : classSpace c (c 0) ≠ ⊥ := by
    intro h
    rw [h] at he0
    exact he0ne ((Submodule.mem_bot ℂ).mp he0)
  by_cases hε : S.ε = -1
  · obtain ⟨f, hfW, hf0, μ, hf⟩ := exists_eigen_of_stable x hW hne
    refine ⟨f, hf0, hfW, ?_, ⟨μ, hf⟩, fun h => absurd hε h⟩
    have h := bil_comm S f f
    rw [hε] at h
    linear_combination h / 2
  by_cases h0 : c 0 = 0
  swap
  · obtain ⟨f, hfW, hf0, μ, hf⟩ := exists_eigen_of_stable x hW hne
    refine ⟨f, hf0, hfW, ?_, ⟨μ, hf⟩, fun _ h => absurd h h0⟩
    refine bil_eq_zero_of_classSpace hc S ?_ hfW hfW
    intro h
    apply h0
    apply hT
    nth_rewrite 1 [h]
    exact neg_add_cancel _
  have hε1 : S.ε = 1 := (mul_self_eq_one_iff.mp S.sq).resolve_right hε
  have hcl : c (Fin.last (d + 1)) = 0 := by rw [← rev_zero, hc, h0, neg_zero]
  by_cases hex : ∃ b, c (inner b) = 0
  · obtain ⟨b, hb0⟩ := hex
    let p : Fin 3 → Fin (d + 2) := ![0, inner b, Fin.last (d + 1)]
    have hp : Function.Injective p := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp_all [p, inner_ne_zero, inner_ne_last, (inner_ne_zero b).symm,
          (inner_ne_last b).symm, (zero_ne_last (d := d)).symm]
    have hli : LinearIndependent ℂ (fun i => (Pi.single (p i) 1 : Fin (d + 2) → ℂ)) := by
      have := (Pi.basisFun ℂ (Fin (d + 2))).linearIndependent.comp p hp
      simpa [Function.comp_def] using this
    have hcp : ∀ i, c (p i) = c 0 := by
      intro i
      fin_cases i <;> simp [p, hb0, h0, hcl]
    have hspan : Submodule.span ℂ (Set.range fun i => (Pi.single (p i) 1 : Fin (d + 2) → ℂ)) ≤
        classSpace c (c 0) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      show (Pi.single (p i) 1 : Fin (d + 2) → ℂ) ∈ classSpace c (c 0)
      rw [← hcp i]
      exact single_mem_classSpace c (p i)
    have h3 : 3 ≤ Module.finrank ℂ (classSpace c (c 0)) := by
      have := Submodule.finrank_mono hspan
      rw [finrank_span_eq_card hli, Fintype.card_fin] at this
      exact this
    obtain ⟨f, hfW, hf0, hff, μ, hf⟩ := exists_isotropic_of_three hx hW h3
    exact ⟨f, hf0, hfW, hff, ⟨μ, hf⟩, fun _ _ h => absurd hb0 (h b)⟩
  simp only [not_exists] at hex
  have hz : ∀ j a, c a = 0 → x (inner j) a = 0 := by
    intro j a ha
    by_contra hne
    have e := hb _ _ hne
    simp only [Bool.false_eq_true, ↓reduceIte] at e
    exact hex j (e.trans ha)
  have hsl : S.s (Fin.last (d + 1)) = S.s 0 := by rw [← rev_zero, S.rev, hε1, one_mul]
  have key : ∀ a b, c a = 0 → c b = 0 →
      x 0 a * S.s 0 * x (Fin.last (d + 1)) b + x (Fin.last (d + 1)) a * S.s 0 * x 0 b =
        gramOf S a b := by
    intro a b ha hb'
    have h := (iso_iff S x).mp hx a b
    rw [bil_apply, sum_inner, Finset.sum_eq_zero fun j _ => by rw [hz j a ha, zero_mul, zero_mul],
      add_zero, rev_zero, rev_last, hsl] at h
    exact h
  let e : Fin 2 ≃ {a // c a = 0} :=
    { toFun := ![⟨0, h0⟩, ⟨Fin.last (d + 1), hcl⟩]
      invFun := fun a => if a.1 = 0 then 0 else 1
      left_inv := by
        intro i
        fin_cases i
        · simp
        · simp [(zero_ne_last (d := d)).symm]
      right_inv := by
        rintro ⟨a, ha⟩
        rcases cases_inner a with rfl | rfl | ⟨j, rfl⟩
        · simp
        · simp [(zero_ne_last (d := d)).symm]
        · exact absurd ha (hex j) }
  rw [det_eq_det_classSub_zero hc hT S hx hb, ← Matrix.det_submatrix_equiv_self e,
    Matrix.det_fin_two] at hdet
  simp only [Matrix.submatrix_apply, e, Equiv.coe_fn_mk, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hdet
  have k1 := key 0 0 h0 h0
  have k3 := key 0 (Fin.last (d + 1)) h0 hcl
  simp only [gramOf_apply, rev_zero, zero_ne_last, ↓reduceIte] at k1 k3
  have hs := S.ne 0
  have hx00 : x 0 0 * x (Fin.last (d + 1)) (Fin.last (d + 1)) = 1 := by
    apply mul_left_cancel₀ hs
    linear_combination (k3 + S.s 0 * hdet) / 2
  have hl0 : x (Fin.last (d + 1)) 0 = 0 := by
    have h2 : (2 * S.s 0 * x 0 0) * x (Fin.last (d + 1)) 0 = 0 := by linear_combination k1
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h (mul_ne_zero (mul_ne_zero two_ne_zero hs) (left_ne_zero_of_mul_eq_one hx00))
    · exact h
  refine ⟨Pi.single 0 1, he0ne, he0, ?_, ⟨x 0 0, ?_⟩, fun _ _ _ => by simp⟩
  · rw [bil_single_single, gramOf_apply, rev_zero]
    simp
  · rw [mulVec_single_col]
    funext i
    rcases cases_inner i with rfl | rfl | ⟨j, rfl⟩
    · simp
    · simp [hl0, (zero_ne_last (d := d)).symm]
    · simp [hz j 0 h0, inner_ne_zero]

end Isotropic

end AntiForm

end ClassicalAdjoint

end Langlands.Endoscopy.GenericIntertwining
