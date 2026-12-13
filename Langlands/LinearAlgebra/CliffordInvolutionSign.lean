import Langlands.LinearAlgebra.CliffordSpinorNorm

noncomputable section

set_option autoImplicit false

namespace Langlands.QuadraticForm

open CliffordAlgebra QuadraticMap

universe u v

variable {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module F V]
  (Q : QuadraticForm F V)

private theorem reflectionWord_perp (l : List {x : V // Q x ≠ 0}) (v : V)
    (h : ∀ x ∈ l, polar Q v x = 0) : reflectionWord Q l v = v := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change reflectionWord Q l (reflection Q x x.property v) = v
    rw [reflection_apply, h x (List.mem_cons_self ..), zero_div, zero_smul, sub_zero]
    exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)

private theorem reflectionWord_neg (l : List {x : V // Q x ≠ 0})
    (ho : l.Pairwise (fun (x y : {x : V // Q x ≠ 0}) => polar Q (x : V) y = 0))
    (v : {x : V // Q x ≠ 0}) (hv : v ∈ l) : reflectionWord Q l v = -(v : V) := by
  induction l with
  | nil => simp at hv
  | cons x l ih =>
    obtain ⟨h, hl⟩ := List.pairwise_cons.mp ho
    change reflectionWord Q l (reflection Q x x.property v) = _
    rcases List.mem_cons.mp hv with rfl | hv
    · have he : reflection Q v v.property v = -(v : V) := by
        rw [reflection_apply, polar_self, nsmul_eq_mul, Nat.cast_ofNat, mul_div_assoc,
          div_self v.property, mul_one, two_smul]
        abel
      rw [he, map_neg, reflectionWord_perp Q l v h]
    · rw [reflection_apply, polar_comm, h v hv, zero_div, zero_smul, sub_zero]
      exact ih hl hv

private theorem reverse_orthogonal_word (l : List {x : V // Q x ≠ 0})
    (ho : l.Pairwise (fun (x y : {x : V // Q x ≠ 0}) => polar Q (x : V) y = 0)) :
    reverse (cliffordReflectionWord Q l : CliffordAlgebra Q) =
      ((-1 : F) ^ (l.length / 2)) • (cliffordReflectionWord Q l : CliffordAlgebra Q) := by
  induction l with
  | nil => simp [cliffordReflectionWord]
  | cons x l ih =>
    obtain ⟨h, hl⟩ := List.pairwise_cons.mp ho
    let c := cliffordReflectionWord Q l
    have he := cliffordReflectionWord_conj Q l x
    rw [reflectionWord_perp Q l x h] at he
    have hc : (c : CliffordAlgebra Q) * ι Q x = ((-1 : F) ^ l.length) • (ι Q x * c) := by
      simpa only [c, mul_assoc, Units.inv_mul, mul_one, smul_mul_assoc] using
        congrArg (fun z : CliffordAlgebra Q => z * c) he
    change reverse ((c : CliffordAlgebra Q) * (cliffordVectorUnit Q x : CliffordAlgebra Q)) =
      ((-1 : F) ^ ((x :: l).length / 2)) • ((c : CliffordAlgebra Q) * (cliffordVectorUnit Q x : CliffordAlgebra Q))
    rw [cliffordVectorUnit_val, reverse.map_mul, reverse_ι, show reverse (c : CliffordAlgebra Q) =
      ((-1 : F) ^ (l.length / 2)) • (c : CliffordAlgebra Q) from ih hl,
      mul_smul_comm, hc, smul_smul, ← pow_add, List.length_cons]
    have hp : (l.length + 1) / 2 + l.length = l.length / 2 + 2 * ((l.length + 1) / 2) := by omega
    rw [hp, pow_add, pow_mul, neg_sq, one_pow, one_pow, mul_one]

variable [FiniteDimensional F V] [Invertible (2 : F)]

/-- The reversion sign of an even lift of an involution with moving space of
rank `2 * n`. The Clifford vector convention is `v² = Q(v)`. -/
theorem reverse_of_even_involution (hQ : Q.polarBilin.Nondegenerate)
    (ℓ : V →ₗ[F] V) (hp : ∀ v, Q (ℓ v) = Q v) (h2 : ∀ v, ℓ (ℓ v) = v)
    (a : (CliffordAlgebra Q)ˣ) (ha : involute (a : CliffordAlgebra Q) = a)
    (hc : ∀ v, (a : CliffordAlgebra Q) * ι Q v = ι Q (ℓ v) * a)
    (n : ℕ) (hn : Module.finrank F (LinearMap.range (ℓ - LinearMap.id)) = 2 * n) :
    reverse (a : CliffordAlgebra Q) = ((-1 : F) ^ n) • (a : CliffordAlgebra Q) := by
  classical
  let W := LinearMap.range (ℓ - LinearMap.id)
  have hneg (w : V) (hw : w ∈ W) : ℓ w = -w := by
    obtain ⟨v, rfl⟩ := hw
    simp only [LinearMap.sub_apply, LinearMap.id_apply, map_sub, h2]
    abel
  have hperp (u : V) (hu : ℓ u = u) (w : V) (hw : w ∈ W) : polar Q u w = 0 := by
    have he : polar Q (ℓ u) (ℓ w) = polar Q u w := by simp only [polar, ← map_add, hp]
    rw [hu, hneg w hw, polar_neg_right] at he
    exact (mul_eq_zero.mp (show (2 : F) * polar Q u w = 0 from by linear_combination -he)).resolve_left
      (isUnit_of_invertible (2 : F)).ne_zero
  have hdecomp (v : V) : ∃ u, ℓ u = u ∧ ∃ w ∈ W, v = u + w := by
    refine ⟨(⅟2 : F) • (v + ℓ v), ?_, -(⅟2 : F) • (ℓ v - v), W.smul_mem _ ⟨v, rfl⟩, ?_⟩
    · rw [map_smul, map_add, h2, add_comm]
    · have h22 : (⅟2 : F) + ⅟2 = 1 := by rw [← two_mul, mul_invOf_self]
      calc v = ((⅟2 : F) + ⅟2) • v := by rw [h22, one_smul]
           _ = _ := by module
  let B : LinearMap.BilinForm F W := LinearMap.BilinForm.restrict Q.polarBilin W
  have hs : LinearMap.IsSymm B := ⟨fun x y => polar_comm Q (x : V) (y : V)⟩
  have hnd (w : W) (hw : ∀ z : W, B w z = 0) : w = 0 := by
    refine Subtype.ext (hQ.1 w (fun v => ?_))
    obtain ⟨u, hu, z, hz, rfl⟩ := hdecomp v
    rw [polarBilin_apply_apply, polar_add_right, polar_comm Q (w : V) u, hperp u hu w w.2, zero_add]
    exact hw ⟨z, hz⟩
  have hB : B.Nondegenerate := ⟨hnd, fun z hz => hnd z (fun w => (polar_comm Q (z : V) w).trans (hz w))⟩
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis hs
  let I := Fin (Module.finrank F W)
  have hne (i : I) : Q (b i : V) ≠ 0 := by
    intro hz
    apply LinearMap.BilinForm.iIsOrtho.not_isOrtho_basis_self_of_nondegenerate
      (B := B) (v := b) hb hB i
    change polar Q (b i : V) (b i : V) = 0
    rw [polar_self, hz, smul_zero]
  let f : I → {x : V // Q x ≠ 0} := fun i => ⟨b i, hne i⟩
  let l := (List.finRange (Module.finrank F W)).map f
  have hl : l.length = 2 * n := by unfold l; rw [List.length_map, List.length_finRange]; exact hn
  have he : Even l.length := by rw [hl]; exact even_two_mul n
  have ho : l.Pairwise (fun (x y : {x : V // Q x ≠ 0}) => polar Q (x : V) y = 0) := by
    apply List.pairwise_map.mpr
    exact (List.nodup_finRange _).pairwise_of_forall_ne (fun i _ j _ hij => hb hij)
  have hrw (v : V) : reflectionWord Q l v = ℓ v := by
    obtain ⟨u, hu, w, hw, rfl⟩ := hdecomp v
    have hu' : reflectionWord Q l u = u := by
      apply reflectionWord_perp
      intro x hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      exact hperp u hu _ (b i).2
    have hw' : reflectionWord Q l w = -w := by
      have heq : (reflectionWord Q l).toLinearEquiv.toLinearMap.comp W.subtype = -W.subtype := by
        apply b.ext
        intro i
        exact reflectionWord_neg Q l ho (f i) (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
      exact LinearMap.congr_fun heq ⟨w, hw⟩
    rw [map_add, hu', hw', map_add, hu, hneg w hw]
  have hconj (v : V) : (a : CliffordAlgebra Q) * ι Q v * ↑a⁻¹ =
      (cliffordReflectionWord Q l : CliffordAlgebra Q) * ι Q v * ↑((cliffordReflectionWord Q l)⁻¹) := by
    rw [hc, mul_assoc, Units.mul_inv, mul_one, cliffordReflectionWord_conj_of_even Q l he, hrw]
  obtain ⟨t, -, ht⟩ := exists_smul_of_even_clifford_conj_eq Q hQ a _ ha
    (involute_cliffordReflectionWord_of_even Q l he) hconj
  rw [ht, map_smul, reverse_orthogonal_word Q l ho, hl, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
    smul_comm]

end Langlands.QuadraticForm
