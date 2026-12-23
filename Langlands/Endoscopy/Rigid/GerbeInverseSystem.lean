import Langlands.Endoscopy.Rigid.LevelCocycles
import Langlands.Endoscopy.Rigid.LevelTopology

/-! # The inverse system of the finite levels `u_{E/F,n}`

Properties of the finite levels of Kaletha's profinite group `u` (Kaletha, *Rigid inner forms of
real and p-adic groups*, Ann. of Math. 184 (2016), §3.1): the levels form a directed system, the
transition maps (3.2) satisfy the identity and composition laws and are surjective when `K` is
separably closed of characteristic zero, every level is finite, `u(K)` is compact and every
projection `u(K) → u_{E/F,n}(K)` is surjective.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

namespace Level

/-- The common refinement `(E E'/F, n m)` of two levels. -/
def sup' (i j : Level F K) : Level F K where
  subgroup := i.subgroup ⊓ j.subgroup
  order := i.order * j.order

theorem le_sup'_left (i j : Level F K) : i ≤ sup' i j :=
  ⟨fun _ hx => hx.1, ⟨j.order, by simp [sup']⟩⟩

theorem le_sup'_right (i j : Level F K) : j ≤ sup' i j :=
  ⟨fun _ hx => hx.2, ⟨i.order, by simp [sup', mul_comm]⟩⟩

/-- The level `(F/F, 1)`. -/
def bot : Level F K where
  subgroup := ⟨⊤, ⟨fun _ _ _ => trivial⟩⟩
  order := 1

instance : Nonempty (Level F K) := ⟨bot⟩

end Level

section Transition

variable [IsGalois F K]

variable {i j k : Level F K}

omit [IsGalois F K] in
theorem quotMap_mk (h : i ≤ j) (σ : K ≃ₐ[F] K) :
    quotMap h (QuotientGroup.mk σ : j.Quot) = (QuotientGroup.mk σ : i.Quot) := rfl

omit [IsGalois F K] in
theorem quotMap_self (h : i ≤ i) (a : i.Quot) : quotMap h a = a := by
  induction a using QuotientGroup.induction_on with
  | H σ => rfl

omit [IsGalois F K] in
theorem quotMap_comp_of_le (h₁ : i ≤ j) (h₂ : j ≤ k) (h₃ : i ≤ k) (a : k.Quot) :
    quotMap h₁ (quotMap h₂ a) = quotMap h₃ a := by
  induction a using QuotientGroup.induction_on with
  | H σ => rfl

theorem transitionMaps_self (h : i ≤ i) (f : LevelMaps i) : transitionMaps h f = f := by
  funext a
  rw [transitionMaps_apply, Finset.prod_eq_single a, Nat.div_self i.order.pos, pow_one]
  · intro b hb hba
    rw [mem_fibre, quotMap_self] at hb
    exact absurd hb hba
  · intro ha
    exact absurd ((mem_fibre h a a).2 (quotMap_self h a)) ha

theorem transitionMaps_comp_of_le (h₁ : i ≤ j) (h₂ : j ≤ k) (h₃ : i ≤ k) (f : LevelMaps k) :
    transitionMaps h₁ (transitionMaps h₂ f) = transitionMaps h₃ f := by
  classical
  funext a
  simp only [transitionMaps_apply]
  have hmaps : ∀ c ∈ fibre h₃ a, quotMap h₂ c ∈ fibre h₁ a := by
    intro c hc
    rw [mem_fibre] at hc ⊢
    rw [quotMap_comp_of_le h₁ h₂ h₃, hc]
  rw [← Finset.prod_fiberwise_of_maps_to hmaps]
  refine Finset.prod_congr rfl fun b hb => ?_
  have hset : (fibre h₃ a).filter (fun c => quotMap h₂ c = b) = fibre h₂ b := by
    ext c
    rw [Finset.mem_filter, mem_fibre, mem_fibre]
    constructor
    · exact fun hc => hc.2
    · intro hc
      refine ⟨?_, hc⟩
      rw [← quotMap_comp_of_le h₁ h₂ h₃, hc]
      exact (mem_fibre h₁ a b).1 hb
  rw [hset, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [← pow_mul]
  congr 1
  obtain ⟨x, hx⟩ := h₂.2
  obtain ⟨y, hy⟩ := h₁.2
  rw [hx, Nat.mul_div_cancel_left _ j.order.pos, hy, Nat.mul_div_cancel_left _ i.order.pos,
    mul_assoc, Nat.mul_div_cancel_left _ i.order.pos, mul_comm]

theorem transitionU_of_le_self (h : i ≤ i) (x : LevelU i) : transitionU h x = x := by
  induction x using QuotientGroup.induction_on with
  | H f => exact congrArg QuotientGroup.mk (Subtype.ext (transitionMaps_self h f.val))

theorem transitionU_comp_of_le (h₁ : i ≤ j) (h₂ : j ≤ k) (h₃ : i ≤ k) (x : LevelU k) :
    transitionU h₁ (transitionU h₂ x) = transitionU h₃ x := by
  induction x using QuotientGroup.induction_on with
  | H f =>
    exact congrArg QuotientGroup.mk
      (Subtype.ext (transitionMaps_comp_of_le h₁ h₂ h₃ f.val))

/-- Every unit of a separably closed field of characteristic zero has a `d`-th root. -/
theorem exists_units_pow_eq [IsSepClosed K] [CharZero K] (t : Kˣ) {d : ℕ} (hd : 0 < d) :
    ∃ r : Kˣ, r ^ d = t := by
  have : NeZero (d : K) := ⟨Nat.cast_ne_zero.mpr hd.ne'⟩
  obtain ⟨z, hz⟩ := IsSepClosed.exists_pow_nat_eq (t : K) d
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hd.ne'] at hz
    exact t.ne_zero hz.symm
  exact ⟨Units.mk0 z hz0, Units.ext (by simpa using hz)⟩

/-- The transition maps on `R_{E/F}[n](K)` are surjective when `K` is separably closed of
characteristic zero: over each `a ∈ Γ_{E/F}` put an `(m/n)`-th root of the value at one point
of the fibre and `1` elsewhere. -/
theorem transitionR_surjective_of_charZero [IsSepClosed K] [CharZero K] (h : i ≤ j) :
    Function.Surjective (transitionR h) := by
  classical
  intro g
  have hd : 0 < (j.order : ℕ) / (i.order : ℕ) :=
    Nat.div_pos (Nat.le_of_dvd j.order.pos h.2) i.order.pos
  choose root hroot using fun t : Kˣ => exists_units_pow_eq t hd
  let sec : i.Quot → j.Quot := fun a => QuotientGroup.mk (Quotient.out a)
  have hsec : ∀ a, quotMap h (sec a) = a := fun a => by
    rw [quotMap_mk]
    exact QuotientGroup.out_eq' a
  let f : LevelMaps j := fun b =>
    if b = sec (quotMap h b) then root (g.val (quotMap h b)) else 1
  have hf : f ∈ levelR j := by
    intro b
    change (if b = sec (quotMap h b) then root (g.val (quotMap h b)) else 1) ^ (j.order : ℕ) = 1
    split_ifs
    · have hx' : (j.order : ℕ) = (j.order : ℕ) / (i.order : ℕ) * i.order := by
        rw [Nat.div_mul_cancel h.2]
      rw [hx', pow_mul, hroot]
      exact g.property _
    · exact one_pow _
  refine ⟨⟨f, hf⟩, Subtype.ext ?_⟩
  funext a
  change ∏ b ∈ fibre h a, f b ^ ((j.order : ℕ) / (i.order : ℕ)) = g.val a
  rw [Finset.prod_eq_single (sec a)]
  · change (if sec a = sec (quotMap h (sec a)) then root (g.val (quotMap h (sec a))) else 1) ^ _ = _
    rw [hsec, ite_eq_left rfl, hroot]
  · intro b hb hba
    rw [mem_fibre] at hb
    change (if b = sec (quotMap h b) then root (g.val (quotMap h b)) else 1) ^ _ = 1
    rw [hb, ite_eq_right hba, one_pow]
  · intro ha
    exact absurd ((mem_fibre h a (sec a)).2 (hsec a)) ha

theorem transitionU_surjective_of_charZero [IsSepClosed K] [CharZero K] (h : i ≤ j) :
    Function.Surjective (transitionU h) := by
  intro y
  induction y using QuotientGroup.induction_on with
  | H g =>
    obtain ⟨f, hf⟩ := transitionR_surjective_of_charZero h g
    exact ⟨QuotientGroup.mk f, by rw [← hf]; rfl⟩

end Transition

section Compact

variable [IsGalois F K]

theorem levelProj_apply (i : Level F K) (x : U F K) : levelProj i x = x.val i := rfl

/-- Two points of `u(K)` with the same projections to all levels are equal. -/
theorem U.ext_levelProj {x y : U F K} (h : ∀ i, levelProj i x = levelProj i y) : x = y :=
  Subtype.ext (funext h)

/-- A map into `u(K)` is continuous when all its projections to the finite levels are. -/
theorem continuous_of_levelProj {X : Type*} [TopologicalSpace X] {f : X → U F K}
    (hf : ∀ i, Continuous fun x => levelProj i (f x)) : Continuous f :=
  continuous_induced_rng.2 (continuous_pi hf)

/-- Every projection `u(K) → u_{E/F,n}(K)` is surjective when `K` is separably closed of
characteristic zero: the families compatible below a level `j ≥ k` with prescribed value at `k`
form a directed family of nonempty closed subsets of the compact product of the levels. -/
theorem levelProj_surjective_of_charZero [IsSepClosed K] [CharZero K] (k : Level F K) :
    Function.Surjective (levelProj k : U F K → LevelU k) := by
  classical
  intro y
  let B : {j : Level F K // k ≤ j} → Set (∀ i : Level F K, LevelU i) := fun j =>
    {x | x k = y ∧ ∀ (i i' : Level F K) (h : i ≤ i'), i' ≤ j.1 → transitionU h (x i') = x i}
  have hclosed : ∀ j, IsClosed (B j) := fun j => by
    have : B j = {x | x k = y} ∩ ⋂ (i : Level F K) (i' : Level F K) (h : i ≤ i')
          (_ : i' ≤ j.1), {x | transitionU h (x i') = x i} := by
      ext x
      simp only [B, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [this]
    exact (isClosed_eq (continuous_apply k) continuous_const).inter
      (isClosed_iInter fun i => isClosed_iInter fun i' => isClosed_iInter fun h =>
        isClosed_iInter fun _ => isClosed_eq
          (continuous_of_discreteTopology.comp (continuous_apply i')) (continuous_apply i))
  have hne : ∀ j, (B j).Nonempty := fun j => by
    obtain ⟨z, hz⟩ := transitionU_surjective_of_charZero j.2 y
    refine ⟨fun i => if h : i ≤ j.1 then transitionU h z else 1, ?_, ?_⟩
    · change (if h : k ≤ j.1 then transitionU h z else 1) = y
      rw [dite_eq_left j.2]
      exact hz
    · intro i i' h hi'
      change transitionU h (if h' : i' ≤ j.1 then transitionU h' z else 1) =
        (if h' : i ≤ j.1 then transitionU h' z else 1)
      rw [dite_eq_left hi', dite_eq_left (Level.refinement_trans h hi')]
      exact transitionU_comp_of_le h hi' _ z
  have hdir : Directed (· ⊇ ·) B := fun j₁ j₂ => by
    refine ⟨⟨Level.sup' j₁.1 j₂.1, Level.refinement_trans j₁.2 (Level.le_sup'_left _ _)⟩, ?_, ?_⟩
    · rintro x ⟨hxk, hx⟩
      exact ⟨hxk, fun i i' h hi' => hx i i' h (Level.refinement_trans hi' (Level.le_sup'_left _ _))⟩
    · rintro x ⟨hxk, hx⟩
      exact ⟨hxk, fun i i' h hi' => hx i i' h (Level.refinement_trans hi' (Level.le_sup'_right _ _))⟩
  have : Nonempty {j : Level F K // k ≤ j} := ⟨⟨k, Level.le_refl k⟩⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed B hdir hne
    (fun j => (hclosed j).isCompact) hclosed
  rw [Set.mem_iInter] at hx
  refine ⟨⟨x, fun i i' h => ?_⟩, (hx ⟨k, Level.le_refl k⟩).1⟩
  exact (hx ⟨Level.sup' k i', Level.le_sup'_left _ _⟩).2 i i' h (Level.le_sup'_right _ _)

end Compact

end Langlands.Endoscopy.Rigid
