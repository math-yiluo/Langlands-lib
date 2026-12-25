import Langlands.Endoscopy.GenericIntertwining.UnramifiedFlatStatement

/-! # Proof of the compact picture for unramified twists

For `G = Q.P K` with `H` trivial on the Levi components of `Q.P ∩ K`, the function
`h(pk) = H(m_p)` on `G` is well defined, multiplicative on the left under `Q.P`, invariant
on the right under `K` and trivial on `K` (`LeviParabolic.exists_unramifiedHeight`). A section
`f` of `I_Q(π_{s₀})` extends to the family `F_s(g) = q^{-⟨s - s₀, h(g)⟩} f(g)`, which is flat
for `K` because `h = 1` on `K`. Conversely every flat family satisfies
`f_s(pk) = q^{-⟨s - s₀, H(m_p)⟩} f_{s₀}(pk)` (`LeviParabolic.Flat.eval_mul_unramified`).
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

universe u v w

section Character

variable {M : Type u} [Group M] {ι : Type w} [Fintype ι]

/-- The unramified characters are multiplicative in the parameter. -/
theorem unramifiedCharacter_add (H : M →* Multiplicative (ι → ℤ)) (q : ℝ) (s t : ι → ℂ)
    (m : M) :
    unramifiedCharacter H q (s + t) m =
      unramifiedCharacter H q s m * unramifiedCharacter H q t m := by
  ext
  simp only [unramifiedCharacter, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0, Units.val_mul,
    Pi.add_apply, add_mul, Finset.sum_add_distrib, neg_add, Complex.exp_add]

/-- The unramified character at the parameter `0` is trivial. -/
theorem unramifiedCharacter_zero (H : M →* Multiplicative (ι → ℤ)) (q : ℝ) (m : M) :
    unramifiedCharacter H q 0 m = 1 := by
  ext
  simp [unramifiedCharacter]

/-- The value of an unramified character at `m` depends only on `H(m)`. -/
theorem unramifiedCharacter_congr {M' : Type*} [Group M'] (H : M →* Multiplicative (ι → ℤ))
    (H' : M' →* Multiplicative (ι → ℤ)) (q : ℝ) (s : ι → ℂ) {m : M} {m' : M'}
    (h : H m = H' m') : unramifiedCharacter H q s m = unramifiedCharacter H' q s m' := by
  ext
  simp only [unramifiedCharacter, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0, h]

/-- `q^{-⟨s, H(m)⟩} = q^{-⟨s - s₀, H(m)⟩} q^{-⟨s₀, H(m)⟩}`. -/
theorem unramifiedCharacter_val_eq_mul (H : M →* Multiplicative (ι → ℤ)) (q : ℝ)
    (s s₀ : ι → ℂ) (m : M) :
    ((unramifiedCharacter H q s m : ℂˣ) : ℂ) =
      (unramifiedCharacter H q (s - s₀) m : ℂ) * (unramifiedCharacter H q s₀ m : ℂ) := by
  rw [← Units.val_mul, ← unramifiedCharacter_add, sub_add_cancel]

end Character

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {V : Type v} [AddCommGroup V] [Module ℂ V]

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
/-- If `G = Q.P K` and `H` is trivial on the Levi components of `Q.P ∩ K`, the function
`h(pk) = H(m_p)` on `G` is well defined: it satisfies `h(pg) = H(m_p) h(g)` for `p ∈ Q.P`,
`h(gk) = h(g)` for `k ∈ K`, and `h = 1` on `K`. -/
theorem LeviParabolic.exists_unramifiedHeight {M : Subgroup G} (Q : LeviParabolic M)
    {K : Subgroup G} {ι : Type w} (H : M →* Multiplicative (ι → ℤ))
    (hG : ∀ g : G, ∃ p ∈ Q.P, ∃ k ∈ K, g = p * k)
    (hH : ∀ p : Q.P, (p : G) ∈ K → H (Q.toParabolic.split.projection p) = 1) :
    ∃ h : G → Multiplicative (ι → ℤ),
      (∀ (p : Q.P) (g : G), h ((p : G) * g) = H (Q.toParabolic.split.projection p) * h g) ∧
      (∀ (g k : G), k ∈ K → h (g * k) = h g) ∧ (∀ k ∈ K, h k = 1) := by
  have wd : ∀ (a a' : Q.P) (k k' : G), k ∈ K → k' ∈ K → (a : G) * k = a' * k' →
      H (Q.toParabolic.split.projection a) = H (Q.toParabolic.split.projection a') := by
    intro a a' k k' hk hk' e
    have hmem : ((a'⁻¹ * a : Q.P) : G) ∈ K := by
      have : ((a'⁻¹ * a : Q.P) : G) = k' * k⁻¹ := by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv]
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq]
        exact e
      rw [this]
      exact K.mul_mem hk' (K.inv_mem hk)
    have h1 := hH _ hmem
    rw [map_mul, map_mul, map_inv, map_inv, inv_mul_eq_one] at h1
    exact h1.symm
  choose pf hpf kf hkf hdec using hG
  refine ⟨fun g => H (Q.toParabolic.split.projection ⟨pf g, hpf g⟩), ?_, ?_, ?_⟩
  · intro p g
    have e : ((⟨pf ((p : G) * g), hpf _⟩ : Q.P) : G) * kf ((p : G) * g) =
        ((p * ⟨pf g, hpf g⟩ : Q.P) : G) * kf g := by
      rw [← hdec, Subgroup.coe_mul, mul_assoc, ← hdec]
    simp only
    rw [wd _ _ _ _ (hkf _) (hkf _) e, map_mul, map_mul]
  · intro g k hk
    have e : ((⟨pf (g * k), hpf _⟩ : Q.P) : G) * kf (g * k) =
        ((⟨pf g, hpf g⟩ : Q.P) : G) * (kf g * k) := by
      rw [← hdec, ← mul_assoc, ← hdec]
    exact wd _ _ _ _ (hkf _) (K.mul_mem (hkf _) hk) e
  · intro k hk
    have e : ((⟨pf k, hpf _⟩ : Q.P) : G) * kf k = ((1 : Q.P) : G) * k := by
      rw [← hdec, OneMemClass.coe_one, one_mul]
    simp only
    rw [wd _ _ _ _ (hkf _) hk e, map_one, map_one]

/-- Evaluation of a section of `I_Q(π_s)` at `p * x`, for `p ∈ Q.P`, in terms of the value
at `x`. -/
theorem LeviParabolic.eval_unramifiedTwist_mul {M : Subgroup G} (Q : LeviParabolic M)
    {ι : Type w} [Fintype ι] (π : Representation ℂ M V) (H : M →* Multiplicative (ι → ℤ))
    (q : ℝ) (s : ι → ℂ) (f : Q.toParabolic.sections (unramifiedTwist π H q s)) (p : Q.P)
    (x : G) :
    Q.toParabolic.eval _ f ((p : G) * x) =
      ((Q.toParabolic.half.toMonoidHom p : ℂˣ) : ℂ) •
        (unramifiedCharacter H q s (Q.toParabolic.split.projection p) : ℂ) •
          π (Q.toParabolic.split.projection p) (Q.toParabolic.eval _ f x) :=
  f.1.property p x

/-- A family of sections of `I_Q(π_s)` that is flat for `K` satisfies
`f_s(pk) = q^{-⟨s - s₀, H(m_p)⟩} f_{s₀}(pk)` for `p ∈ Q.P` and `k ∈ K`. -/
theorem LeviParabolic.Flat.eval_mul_unramified {M : Subgroup G} {Q : LeviParabolic M}
    {K : Subgroup G} {ι : Type w} [Fintype ι] {π : Representation ℂ M V}
    {H : M →* Multiplicative (ι → ℤ)} {q : ℝ}
    {f : ∀ s, Q.toParabolic.sections (unramifiedTwist π H q s)}
    (hf : Q.Flat K (unramifiedTwist π H q) f) (s s₀ : ι → ℂ) (p : Q.P) {k : G} (hk : k ∈ K) :
    Q.toParabolic.eval _ (f s) ((p : G) * k) =
      (unramifiedCharacter H q (s - s₀) (Q.toParabolic.split.projection p) : ℂ) •
        Q.toParabolic.eval _ (f s₀) ((p : G) * k) := by
  rw [Q.eval_unramifiedTwist_mul, Q.eval_unramifiedTwist_mul, hf s s₀ k hk]
  simp only [smul_smul]
  congr 1
  rw [unramifiedCharacter_val_eq_mul H q s s₀]
  ring

/-- **Flat extensions for unramified twists.** -/
theorem unramifiedFlat : UnramifiedFlatStatement.{u, v, w} := by
  intro G _ _ _ _ V _ _ ι _ M Q K π H q hKo hG hH s₀ f
  obtain ⟨h, hmul, hright, hone⟩ := Q.exists_unramifiedHeight H hG hH
  obtain ⟨Kf, hKf⟩ := f.property
  have hfK : ∀ (k : Kf) (x : G), f.1.1 (x * k) = f.1.1 x := fun k x =>
    congrFun (congrArg Subtype.val (hKf k)) x
  let c : (ι → ℂ) → G → ℂ := fun s g =>
    (unramifiedCharacter (MonoidHom.id (Multiplicative (ι → ℤ))) q (s - s₀) (h g) : ℂ)
  have hcov : ∀ s (p : Q.P) (x : G), c s ((p : G) * x) • f.1.1 ((p : G) * x) =
      twist Q.toParabolic.half.toMonoidHom
        ((unramifiedTwist π H q s).comp Q.toParabolic.split.projection) p (c s x • f.1.1 x) := by
    intro s p x
    have e := Q.eval_unramifiedTwist_mul π H q s₀ f p x
    change f.1.1 ((p : G) * x) = _ at e
    change _ = ((Q.toParabolic.half.toMonoidHom p : ℂˣ) : ℂ) •
        (unramifiedCharacter H q s (Q.toParabolic.split.projection p) : ℂ) •
          π (Q.toParabolic.split.projection p) (c s x • f.1.1 x)
    have hc : c s ((p : G) * x) =
        (unramifiedCharacter H q (s - s₀) (Q.toParabolic.split.projection p) : ℂ) * c s x := by
      simp only [c, hmul, map_mul, Units.val_mul]
      rfl
    rw [e, hc, map_smul]
    simp only [smul_smul]
    congr 1
    rw [unramifiedCharacter_val_eq_mul H q s s₀]
    ring
  have hinv : ∀ s (k : (Kf ⊓ ⟨K, hKo⟩ : OpenSubgroup G)) (x : G),
      c s (x * k) • f.1.1 (x * k) = c s x • f.1.1 x := by
    intro s k x
    have hk : (k : G) ∈ Kf ⊓ (⟨K, hKo⟩ : OpenSubgroup G) := k.2
    rw [OpenSubgroup.mem_inf] at hk
    simp only [c, hright x k hk.2]
    rw [hfK ⟨k, hk.1⟩ x]
  refine ⟨fun s => Induction.smoothFunctionOf Q.P _ (fun g => c s g • f.1.1 g) (hcov s)
    (Kf ⊓ ⟨K, hKo⟩) (hinv s), ?_, ?_⟩
  · intro s s' k hk
    change c s k • f.1.1 k = c s' k • f.1.1 k
    simp only [c, hone k hk, map_one, Units.val_one]
  · apply Subtype.ext
    apply Subtype.ext
    funext g
    change c s₀ g • f.1.1 g = f.1.1 g
    simp only [c, sub_self, unramifiedCharacter_zero, Units.val_one, one_smul]

end Langlands.Endoscopy.GenericIntertwining
