import Langlands.Endoscopy.Parameter.DeligneExtension
import Langlands.Endoscopy.Parameter.LocalWeilDeligne

noncomputable section
namespace Langlands.Endoscopy.Parameter
open LocalKind Matrix.SpecialLinearGroup Weil.Local Correspondence

universe u v
namespace DeligneExtension
variable {W : Type u} [Group W] [TopologicalSpace W] {N : ℕ}
    (φ ψ : LRep nonarchimedean W N)

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private def act : SL₂ →* Mat N :=
  (Units.coeHom _).comp (φ.val.comp (deligneIn nonarchimedean W))

private def orbit (A : Mat N) (s : SL₂) := act ψ s * A * act φ s⁻¹

private theorem orbit_mul (A : Mat N) (s t : SL₂) :
    orbit φ ψ A (s*t) = act ψ s * orbit φ ψ A t * act φ s⁻¹ := by
  simp only [orbit, mul_inv_rev, map_mul, mul_assoc]

private theorem orbit_regular (A : Mat N) (i j : Fin N) :
    Regular (fun s => orbit φ ψ A s i j) := by
  have h (ρ : LRep nonarchimedean W N) (k l : Fin N) : Regular (fun s => act ρ s k l) :=
    ρ.property.2.2 k l
  simp only [orbit, Matrix.mul_apply]
  apply regular_sum
  intro k
  apply Regular.mul _ (h φ k j).inv
  apply regular_sum
  exact fun l => (h ψ i l).mul (regular_const _)

private theorem root_add (s t : ℂ) : deligneRoot (s+t) = deligneRoot s * deligneRoot t := by
  apply Subtype.ext
  rw [coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [deligneRoot, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private theorem root_zero : deligneRoot 0 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [deligneRoot]

private theorem root_inv (s : ℂ) : (deligneRoot s)⁻¹ = deligneRoot (-s) := by
  rw [inv_eq_iff_mul_eq_one, ← root_add, add_neg_cancel, root_zero]

private theorem deriv_mul {a b : ℂ → Mat N} {a' b' : Mat N} {z : ℂ}
    (ha : ∀ i j, HasDerivAt (fun t => a t i j) (a' i j) z)
    (hb : ∀ i j, HasDerivAt (fun t => b t i j) (b' i j) z) (i j : Fin N) :
    HasDerivAt (fun t => (a t * b t) i j) ((a' * b z + a z * b') i j) z := by
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => (ha i k).mul (hb k j)

private theorem deriv_const (A : Mat N) (i j : Fin N) :
    HasDerivAt (fun _ : ℂ => A i j) ((0 : Mat N) i j) 0 := hasDerivAt_const _ _

private theorem orbit_root (A : Mat N) (ha : A * deligneMonodromy φ = deligneMonodromy ψ * A)
    (z : ℂ) : orbit φ ψ A (deligneRoot z) = A := by
  have hr (i j : Fin N) : HasDerivAt (fun t => act φ (deligneRoot t)⁻¹ i j)
      ((-deligneMonodromy φ) i j) 0 := by
    simp only [root_inv, Matrix.neg_apply]
    simpa [Function.comp_def] using! (hasDerivAt_rootAction φ i j).comp_of_eq (0 : ℂ)
      (hasDerivAt_id' (0 : ℂ)).neg (by simp)
  have h₀ (i j : Fin N) : HasDerivAt (fun t => orbit φ ψ A (deligneRoot t) i j)
      ((0 : Mat N) i j) 0 := by
    have h := deriv_mul (a := fun t => act ψ (deligneRoot t) * A)
      (b := fun t => act φ (deligneRoot t)⁻¹)
      (deriv_mul (a := fun t => act ψ (deligneRoot t)) (b := fun _ => A)
        (a' := deligneMonodromy ψ) (b' := 0) (hasDerivAt_rootAction ψ) (deriv_const A)) hr i j
    simp only [root_zero, inv_one, map_one, mul_one, one_mul, mul_zero, add_zero, mul_neg,
      ha, add_neg_cancel] at h
    exact h
  have hd (i j : Fin N) (x : ℂ) :
      HasDerivAt (fun t => orbit φ ψ A (deligneRoot t) i j) 0 x := by
    have h := deriv_mul (a := fun t => act ψ (deligneRoot x) * orbit φ ψ A (deligneRoot t))
      (b := fun _ => act φ (deligneRoot x)⁻¹) (b' := 0)
      (deriv_mul (a := fun _ => act ψ (deligneRoot x)) (b := fun t => orbit φ ψ A (deligneRoot t))
        (a' := 0) (b' := 0) (deriv_const _) h₀) (deriv_const _) i j
    simp only [← orbit_mul, ← root_add, zero_mul, mul_zero, add_zero, Matrix.zero_apply] at h
    have hx : HasDerivAt (fun t => orbit φ ψ A (deligneRoot (x+t)) i j) 0 (x-x) := by
      rwa [sub_self]
    have ht := hx.comp (h := fun t => t-x) x ((hasDerivAt_id' x).sub_const x)
    simpa [Function.comp_def, add_sub_cancel, add_comm x] using ht
  ext i j
  have h := is_const_of_deriv_eq_zero (fun x => (hd i j x).differentiableAt)
    (fun x => (hd i j x).deriv) z 0
  simpa only [root_zero, orbit, inv_one, map_one, one_mul, mul_one] using h

private theorem orbit_extend (A : Mat N) (ha : A * deligneMonodromy φ = deligneMonodromy ψ * A) :
    ∃ H : SL₂ → ℂ → Mat N, (∀ s, Continuous (H s)) ∧ (∀ s, H s 0 = H 1 0) ∧
      ∀ s t (ht : t ≠ 0), H s t = orbit φ ψ A (s * diag2 t ht) := by
  have hu (s : SL₂) (z : ℂ) : orbit φ ψ A (s * deligneRoot z) = orbit φ ψ A s := by
    rw [orbit_mul, orbit_root φ ψ A ha]
    rfl
  choose H hc he using fun i j => (orbit_regular φ ψ A i j).extend
    (fun s z => congrArg (fun M => M i j) (hu s z))
  refine ⟨fun s t => Matrix.of (fun i j => H i j (s.val 0 0 * t, s.val 1 0 * t)),
    fun s => continuous_matrix (fun i j => (hc i j).comp (by fun_prop)),
    fun s => by simp, fun s t ht => ?_⟩
  ext i j
  simpa [coe_mul, diag2_coe' ht, Matrix.mul_apply, Fin.sum_univ_two] using he i j (s * diag2 t ht)

private theorem zero_eq {α : Type*} [TopologicalSpace α] [T2Space α]
    {f g : ℂ → α} (hf : Continuous f) (hg : Continuous g) (h : ∀ t, t ≠ 0 → f t = g t) :
    f 0 = g 0 := congrFun (Continuous.ext_on (dense_compl_singleton 0) hf hg h) 0

private theorem act_cancel (s : SL₂) : act φ s⁻¹ * act φ s = 1 := by
  rw [← map_mul, inv_mul_cancel, map_one]

private theorem orbit_inv (A B : Mat N) (h : A*B = 1) (s : SL₂) :
    orbit φ ψ A s * orbit ψ φ B s = 1 := by
  unfold orbit
  rw [← mul_assoc, ← mul_assoc, mul_assoc (act ψ s * A), act_cancel, mul_one,
    mul_assoc (act ψ s) A B, h, mul_one, ← map_mul, mul_inv_cancel, map_one]

variable [IsTopologicalGroup W] (ν : WeilNorm W)

private theorem graph_commute (w : W) (t : ℂ) (ht : t ≠ 0) :
    (wdWeil ν φ w).val * act φ (diag2 t ht) = act φ (diag2 t ht) * (wdWeil ν φ w).val := by
  have h : (w, ν.diagonal w) * (1, diag2 t ht) = (1, diag2 t ht) * (w, ν.diagonal w) := by
    refine Prod.ext (show w * 1 = 1 * w by simp) ?_
    change ν.diagonal w * diag2 t ht = diag2 t ht * ν.diagonal w
    apply Subtype.ext
    have hv : (ν.diagonal w).val = !![(ν.half w : ℂ), 0; 0, (ν.half w : ℂ)⁻¹] :=
      diag2_coe' (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (ν.positive w)).ne')
    rw [coe_mul, coe_mul, hv, diag2_coe' ht]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  exact congrArg Units.val ((map_mul φ.val _ _).symm.trans ((congrArg φ.val h).trans
    (map_mul φ.val _ _)))

/-- Passage from an invertible intertwiner for the graph and monodromy to
an invertible simultaneous intertwiner. -/
theorem simultaneous (A : ComplexGL N)
    (ha : A.val * deligneMonodromy φ = deligneMonodromy ψ * A.val)
    (hw : ∀ w, A.val * (wdWeil ν φ w).val = (wdWeil ν ψ w).val * A.val) :
    ∃ B : ComplexGL N, ∀ t, B * φ.val t = ψ.val t * B := by
  obtain ⟨H,hc,h₀,he⟩ := orbit_extend φ ψ A.val ha
  have hai : A.inv * deligneMonodromy ψ = deligneMonodromy φ * A.inv := by
    calc
      _ = A.inv * (deligneMonodromy ψ * A.val) * A.inv := by
        rw [mul_assoc, mul_assoc, Units.val_inv, mul_one]
      _ = _ := by rw [← ha, ← mul_assoc, Units.inv_val, one_mul]
  obtain ⟨K,kc,_,ke⟩ := orbit_extend ψ φ A.inv hai
  have hinv : H 1 0 * K 1 0 = 1 := by
    refine zero_eq ((hc 1).mul (kc 1)) continuous_const fun t ht => ?_
    simp only [Pi.mul_apply, he _ t ht, ke _ t ht]
    exact orbit_inv φ ψ _ _ (Units.val_inv A) _
  have hinv' : K 1 0 * H 1 0 = 1 := by
    refine zero_eq ((kc 1).mul (hc 1)) continuous_const fun t ht => ?_
    simp only [Pi.mul_apply, he _ t ht, ke _ t ht]
    exact orbit_inv ψ φ _ _ (Units.inv_val A) _
  have hd (s : SL₂) : H 1 0 * act φ s = act ψ s * H 1 0 := by
    rw [← h₀ s]
    conv => rhs; rw [h₀ s]
    refine zero_eq ((hc s).mul continuous_const) (continuous_const.mul (hc 1)) fun t ht => ?_
    simp only [Pi.mul_apply, he _ t ht, one_mul, orbit_mul, mul_assoc, act_cancel, mul_one]
  have hr (w : W) : H 1 0 * (wdWeil ν φ w).val = (wdWeil ν ψ w).val * H 1 0 := by
    refine zero_eq ((hc 1).mul continuous_const) (continuous_const.mul (hc 1)) fun t ht => ?_
    have hi : (diag2 t ht)⁻¹ = diag2 t⁻¹ (inv_ne_zero ht) := by
      apply Subtype.ext
      rw [coe_inv, diag2_coe' ht, diag2_coe' (inv_ne_zero ht), Matrix.adjugate_fin_two]
      simp
    simp only [Pi.mul_apply, he _ t ht, one_mul, orbit, hi]
    rw [mul_assoc, ← graph_commute φ ν, ← mul_assoc, mul_assoc (act ψ _), hw,
      ← mul_assoc, ← graph_commute ψ ν, mul_assoc, mul_assoc, mul_assoc]
  refine ⟨⟨H 1 0, K 1 0, hinv, hinv'⟩, fun t => ?_⟩
  obtain ⟨w,d⟩ := t
  let s := (ν.diagonal w)⁻¹ * d
  have h : (w,d) = (w,ν.diagonal w) * (1,s) := by simp [s]
  rw [h, map_mul, map_mul]
  apply Units.ext
  change H 1 0 * ((wdWeil ν φ w).val * act φ s) = (wdWeil ν ψ w).val * act ψ s * H 1 0
  rw [← mul_assoc, hr, mul_assoc, hd, mul_assoc]

end DeligneExtension

theorem wdClassInjective : WDClassInjectiveStatement.{u,v} := by
  intro W _ _ _ N ν χ V _ _ _ e h x y
  refine Quotient.inductionOn₂ x y ?_
  intro φ ψ he
  change WeilDeligneRepresentation.classOf (wdPair ν φ e χ h) =
    WeilDeligneRepresentation.classOf (wdPair ν ψ e χ h) at he
  obtain ⟨a⟩ := (WeilDeligneRepresentation.classOf_eq_iff _ _).mp he
  let b : V ≃ₗ[ℂ] V := a.representationEquiv.toLinearEquiv
  let g : (Module.End ℂ V)ˣ := ⟨b.toLinearMap, b.symm.toLinearMap, by
    ext v; exact b.apply_symm_apply v, by ext v; exact b.symm_apply_apply v⟩
  let A : ComplexGL N := Units.map e.symm.toMonoidHom g
  have eA : e A.val = b.toLinearMap := e.apply_symm_apply _
  apply Quotient.sound
  apply DeligneExtension.simultaneous φ ψ ν A
  · apply e.injective
    rw [map_mul, map_mul, eA]
    exact a.comm_monodromy
  · intro w
    apply e.injective
    rw [map_mul, map_mul, eA]
    exact a.representationEquiv.isIntertwining' w

theorem localWDClass_injective {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (n : ℕ+) :
    Function.Injective (localWDClass.{u,v} F n) := by
  intro x y h
  apply wdClassInjective (localWeilGroup F) n (localGeometricNorm F)
    (localNormCharacter F).toMonoidHom _ (wdCoordinates.{v} n) (localGeometricNorm_spec F)
  rw [← parameterForget_localWDClass, ← parameterForget_localWDClass, h]

end Langlands.Endoscopy.Parameter
