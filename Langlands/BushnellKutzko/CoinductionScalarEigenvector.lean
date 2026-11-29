import Langlands.BushnellKutzko.CoinductionIntertwining

/-!
# Eigenvectors of a second character in a coinduced scalar extension
-/

noncomputable section

namespace Langlands.BushnellKutzko

open Representation Langlands.Clifford Langlands.FiniteRepresentation.Induction

universe uG uW

variable {G : Type uG} [Group G] {K U : Subgroup G} (hKU : K ≤ U)
variable {W : Type uW} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ K W)

section Transfer

variable {hKU ρ}

/-- A sum over right coset representatives of a finite-index subgroup `D ≤ K` of a function which
is invariant under `D` on the left and transforms under `K` on the right defines an element of
the representation coinduced from `ρ`. -/
theorem sum_out_mem_coindV {D : Subgroup K} [Fintype (Cosets D)] (T : K → U → W)
    (hleft : ∀ (d : D) (s : K) (x : U), T (d * s) x = T s x)
    (hmul : ∀ (s k : K) (x : U), T s (⟨k, hKU k.2⟩ * x) = ρ k (T (s * k) x)) :
    (fun x => ∑ q : Cosets D, T q.out x) ∈ coindV (K.subgroupOf U).subtype (subgroupOfRep hKU ρ) := by
  have hout (s : K) (x : U) : T (coset D s).out x = T s x := by
    conv_rhs => rw [← factor_mul_out D s]
    rw [hleft]
  intro k x
  set k' : K := Subgroup.subgroupOfEquivOfLe hKU k
  have hk : (K.subgroupOf U).subtype k = (⟨k', hKU k'.2⟩ : U) := rfl
  change ∑ q : Cosets D, T q.out ((K.subgroupOf U).subtype k * x) =
    ρ k' (∑ q : Cosets D, T q.out x)
  rw [hk, map_sum]
  simp only [hmul]
  calc ∑ q : Cosets D, ρ k' (T (q.out * k') x)
      = ∑ q : Cosets D, ρ k' (T (cosetRightMul D k' q).out x) :=
        Finset.sum_congr rfl fun q _ => by rw [cosetRightMul_apply, hout]
    _ = ∑ q : Cosets D, ρ k' (T q.out x) :=
        Equiv.sum_comp (cosetRightMul D k') (fun q => ρ k' (T q.out x))

end Transfer

section Eigenvector

variable {H₂ H₁ : Subgroup G} (hH₂K : H₂ ≤ K) (hH₁U : H₁ ≤ U)

/-- **An eigenvector of a second character.** Let `ρ` be a representation of `K ≤ U` on a nonzero
finite-dimensional space, acting through scalars `θ₂` on a finite-index subgroup `H₂ ≤ K`, with trace zero off
`H₂`. Let `θ₁` be a character of a subgroup `H₁ ≤ U` agreeing with `θ₂` on `H₁ ∩ H₂`. Then the
representation of `U` coinduced from `ρ` has a nonzero vector on which `H₁` acts through `θ₁`. -/
theorem exists_eigenvector_coindOfLe_of_scalar [FiniteDimensional ℂ W] [Nontrivial W]
    [(H₂.subgroupOf K).FiniteIndex] (θ₂ : H₂ →* ℂˣ)
    (hscalar : ∀ h : H₂, ρ (Subgroup.inclusion hH₂K h) = ((θ₂ h : ℂˣ) : ℂ) • LinearMap.id)
    (htrace : ∀ k : K, (k : G) ∉ H₂ → ρ.character k = 0) (θ₁ : H₁ →* ℂˣ)
    (hagree : ∀ (a : H₂) (b : H₁), (a : G) = b → θ₂ a = θ₁ b) :
    ∃ v : coindV (K.subgroupOf U).subtype (subgroupOfRep hKU ρ), v ≠ 0 ∧
      ∀ h : H₁, coindOfLe hKU ρ ⟨h, hH₁U h.2⟩ v = ((θ₁ h : ℂˣ) : ℂ) • v := by
  classical
  set D := H₂.subgroupOf K
  have : Finite (Cosets D) :=
    Finite.of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel D).symm
  let : Fintype (Cosets D) := Fintype.ofFinite _
  -- the function `f (h₂ h₁) = θ₂ h₂ θ₁ h₁` on `H₂ H₁`, zero elsewhere
  let P : U → Prop := fun y => ∃ a : H₂, ∃ b : H₁, (y : G) = a * b
  let f : U → ℂ := fun y => if hy : P y then
    ((θ₂ hy.choose : ℂˣ) : ℂ) * ((θ₁ hy.choose_spec.choose : ℂˣ) : ℂ) else 0
  have hwd (a a' : H₂) (b b' : H₁) (h : (a : G) * b = a' * b') :
      ((θ₂ a : ℂˣ) : ℂ) * ((θ₁ b : ℂˣ) : ℂ) = ((θ₂ a' : ℂˣ) : ℂ) * ((θ₁ b' : ℂˣ) : ℂ) := by
    have hab : ((a'⁻¹ * a : H₂) : G) = ((b' * b⁻¹ : H₁) : G) := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h, mul_inv_cancel_right]
    have h1 := hagree _ _ hab
    rw [map_mul, map_mul, map_inv, map_inv] at h1
    have h2 : θ₂ a * θ₁ b = θ₂ a' * θ₁ b' := by
      calc θ₂ a * θ₁ b = θ₂ a' * ((θ₂ a')⁻¹ * θ₂ a) * θ₁ b := by group
        _ = θ₂ a' * (θ₁ b' * (θ₁ b)⁻¹) * θ₁ b := by rw [h1]
        _ = θ₂ a' * θ₁ b' := by group
    have := congrArg (fun u : ℂˣ => (u : ℂ)) h2
    simpa only [Units.val_mul] using this
  have hf (y : U) (a : H₂) (b : H₁) (h : (y : G) = a * b) :
      f y = ((θ₂ a : ℂˣ) : ℂ) * ((θ₁ b : ℂˣ) : ℂ) := by
    have hy : P y := ⟨a, b, h⟩
    simp only [f, hy, ↓reduceDIte]
    exact hwd _ _ _ _ (hy.choose_spec.choose_spec.symm.trans h)
  have hf0 (y : U) (hy : ¬ P y) : f y = 0 := by simp only [f, hy, ↓reduceDIte]
  have hfleft (a : H₂) (y : U) :
      f (⟨a, hKU (hH₂K a.2)⟩ * y) = ((θ₂ a : ℂˣ) : ℂ) * f y := by
    by_cases hy : P y
    · obtain ⟨a', b', h⟩ := hy
      rw [hf y a' b' h, hf _ (a * a') b' (by simp [h, mul_assoc]), map_mul, Units.val_mul,
        mul_assoc]
    · have hy' : ¬ P (⟨a, hKU (hH₂K a.2)⟩ * y) := by
        rintro ⟨a', b', h⟩
        apply hy
        refine ⟨a⁻¹ * a', b', ?_⟩
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, ← h]
        simp
      rw [hf0 _ hy', hf0 _ hy, mul_zero]
  have hfright (y : U) (b : H₁) :
      f (y * ⟨b, hH₁U b.2⟩) = ((θ₁ b : ℂˣ) : ℂ) * f y := by
    by_cases hy : P y
    · obtain ⟨a', b', h⟩ := hy
      rw [hf y a' b' h, hf _ a' (b' * b) (by simp [h, mul_assoc]), map_mul, Units.val_mul]
      ring
    · have hy' : ¬ P (y * ⟨b, hH₁U b.2⟩) := by
        rintro ⟨a', b', h⟩
        apply hy
        refine ⟨a', b' * b⁻¹, ?_⟩
        have : (y : G) = (y * ⟨b, hH₁U b.2⟩ : U) * (b : G)⁻¹ := by simp
        rw [this, h]
        simp [mul_assoc]
      rw [hf0 _ hy', hf0 _ hy, mul_zero]
  have hf1 : f 1 = 1 := by
    rw [hf 1 1 1 (by simp), map_one, map_one, Units.val_one, one_mul]
  -- the operator `A = ∑ f(c) ρ(c)⁻¹` has trace `dim W`, so it is nonzero
  let A : Module.End ℂ W := ∑ q : Cosets D, f ⟨q.out, hKU q.out.2⟩ • ρ (q.out)⁻¹
  have hA : A ≠ 0 := by
    intro hA0
    have htr := congrArg (LinearMap.trace ℂ W) hA0
    rw [map_zero, map_sum, Finset.sum_eq_single (coset D 1)] at htr
    · have hq₀ : ((coset D 1).out : G) ∈ H₂ := by
        have h := factor_mul_out D 1
        have hm : (coset D 1).out = (factor D 1 : K)⁻¹ := eq_inv_of_mul_eq_one_right h
        rw [hm]
        exact D.inv_mem (factor D 1).2
      set a : H₂ := ⟨_, hq₀⟩
      have hfa : f ⟨((coset D 1).out : G), hKU (coset D 1).out.2⟩ = ((θ₂ a : ℂˣ) : ℂ) := by
        have : (⟨((coset D 1).out : G), hKU (coset D 1).out.2⟩ : U) =
            ⟨a, hKU (hH₂K a.2)⟩ * 1 := by
          rw [mul_one]
        rw [this, hfleft, hf1, mul_one]
      have hρa : ρ (coset D 1).out⁻¹ = ((θ₂ a⁻¹ : ℂˣ) : ℂ) • LinearMap.id := by
        rw [← hscalar]
        rfl
      rw [hfa, hρa, map_smul, map_smul, LinearMap.trace_id, map_inv, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul] at htr
      exact (Module.finrank_pos (R := ℂ) (M := W)).ne' (by exact_mod_cast htr)
    · intro q _ hq
      rw [map_smul]
      have hq' : ((q.out⁻¹ : K) : G) ∉ H₂ := by
        intro hmem
        apply hq
        rw [← coset_out D q]
        apply Quotient.sound
        apply QuotientGroup.rightRel_apply.mpr
        rw [one_mul]
        exact hmem
      rw [show LinearMap.trace ℂ W (ρ (q.out)⁻¹) = ρ.character (q.out)⁻¹ from rfl,
        htrace _ hq', smul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  obtain ⟨w₀, hw₀⟩ : ∃ w₀, A w₀ ≠ 0 := by
    by_contra! h
    exact hA (LinearMap.ext h)
  let T : K → U → W := fun s x => f (⟨s, hKU s.2⟩ * x) • ρ s⁻¹ w₀
  have hleft (d : D) (s : K) (x : U) : T (d * s) x = T s x := by
    set a : H₂ := ⟨((d : K) : G), d.2⟩
    have h1 : (⟨((d * s : K) : G), hKU (d * s : K).2⟩ : U) * x =
        ⟨a, hKU (hH₂K a.2)⟩ * (⟨s, hKU s.2⟩ * x) := by
      apply Subtype.ext
      simp only [Subgroup.coe_mul, mul_assoc]
      rfl
    have h2 : ρ (d * s)⁻¹ = ρ s⁻¹ * ((θ₂ a⁻¹ : ℂˣ) : ℂ) • LinearMap.id := by
      rw [← hscalar, mul_inv_rev, map_mul]
      rfl
    simp only [T]
    rw [h1, hfleft, h2, Module.End.mul_apply, LinearMap.smul_apply, LinearMap.id_apply, map_smul,
      smul_smul, map_inv]
    congr 1
    rw [mul_comm, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  have hmul (s k : K) (x : U) : T s (⟨k, hKU k.2⟩ * x) = ρ k (T (s * k) x) := by
    have h1 : (⟨(s : G), hKU s.2⟩ : U) * (⟨k, hKU k.2⟩ * x) =
        ⟨((s * k : K) : G), hKU (s * k : K).2⟩ * x := by
      apply Subtype.ext
      simp only [Subgroup.coe_mul, mul_assoc]
    simp only [T]
    rw [h1, map_smul, ← Module.End.mul_apply, ← map_mul, mul_inv_rev, mul_inv_cancel_left]
  refine ⟨⟨fun x => ∑ q : Cosets D, T q.out x, sum_out_mem_coindV T hleft hmul⟩, ?_, ?_⟩
  · intro h0
    apply hw₀
    have h1 := congrArg (fun v : coindV (K.subgroupOf U).subtype (subgroupOfRep hKU ρ) => v.1 1) h0
    simp only [ZeroMemClass.coe_zero, Pi.zero_apply] at h1
    rw [← h1]
    simp only [A, T, mul_one]
    rw [LinearMap.sum_apply]
    rfl
  · intro h
    apply Subtype.ext
    funext x
    change ∑ q : Cosets D, T q.out (x * ⟨h, hH₁U h.2⟩) =
      ((θ₁ h : ℂˣ) : ℂ) • ∑ q : Cosets D, T q.out x
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [T]
    rw [← mul_assoc, hfright, smul_smul]

end Eigenvector

end Langlands.BushnellKutzko
