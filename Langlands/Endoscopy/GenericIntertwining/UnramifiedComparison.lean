import Langlands.Endoscopy.GenericIntertwining.TwistedIntegralIdentity
import Langlands.Endoscopy.GenericIntertwining.UnramifiedFlatProof
import Langlands.Endoscopy.GenericIntertwining.NormalizedValueUniqueProof
import Langlands.Endoscopy.GenericIntertwining.SameLeviContinuation
import Langlands.Endoscopy.Tempered.FiniteLocalTools

/-! # Comparison of two realizations of the same-Levi integrals for unramified twists

Let `K` be open with `G = Q.P K = Q'.P K`, and assume that every open subgroup of `M`
contains a compact open subgroup. For a smooth representation `π` of `M`, consider the
twists `π_s = π ⊗ q^{-⟨s, H(·)⟩}` with `H` trivial on the Levi projection of `Q.P ∩ K`.
Equip the integration quotient with a σ-algebra containing its open sets. Suppose two
meromorphic families `J₁`, `J₂` in the compact picture of `K` realize the same-Levi integral
for one measure on possibly disjoint nonempty open sets of parameters. Then they agree
wherever both denominators are nonzero (`LeviParabolic.eq_of_realizes_of_meromorphic`).
Tested at `k ∈ K` against a smooth functional, the integrand on a flat family is
`g(x) e^{⟨c(x), s⟩}` with
`c` the locally constant height `-(log q) h(y k)`, so the identity theorem for twisted
integrals applies.
-/

noncomputable section

open Set Filter Topology MeasureTheory

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.Analysis.Meromorphic (pairingCLM pairingCLM_apply)

universe u v w

section Character

variable {M : Type u} [Group M] {ι : Type w} [Fintype ι]

/-- The unramified character is trivial where `H` is. -/
theorem unramifiedCharacter_eq_one_of_eq_one {H : M →* Multiplicative (ι → ℤ)} {q : ℝ}
    {s : ι → ℂ} {m : M} (hm : H m = 1) : unramifiedCharacter H q s m = 1 := by
  ext
  simp [unramifiedCharacter, hm]

/-- The unramified twist agrees with `π` where `H` is trivial. -/
theorem unramifiedTwist_apply_of_eq_one {V : Type v} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ M V) {H : M →* Multiplicative (ι → ℤ)} (q : ℝ) (s : ι → ℂ)
    {m : M} (hm : H m = 1) : unramifiedTwist π H q s m = π m := by
  change ((unramifiedCharacter H q s m : ℂˣ) : ℂ) • π m = π m
  rw [unramifiedCharacter_eq_one_of_eq_one hm, Units.val_one, one_smul]

variable [TopologicalSpace M] {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- If `H` is trivial on an open subgroup `M₀`, a functional smooth for the contragredient of
one unramified twist is smooth for the contragredient of every other one. -/
theorem isSmoothVector_dual_unramifiedTwist {π : Representation ℂ M V}
    {H : M →* Multiplicative (ι → ℤ)} {q : ℝ} (M₀ : OpenSubgroup M) (hM₀ : ∀ m ∈ M₀, H m = 1)
    {s t : ι → ℂ} {ℓ : Module.Dual ℂ V}
    (hℓ : IsSmoothVector (unramifiedTwist π H q s).dual ℓ) :
    IsSmoothVector (unramifiedTwist π H q t).dual ℓ := by
  obtain ⟨L, hL⟩ := hℓ
  refine ⟨L ⊓ M₀, ?_⟩
  rw [fixedVectors, Representation.mem_invariants] at hL ⊢
  intro m
  have hmL : (m : M) ∈ L := (m.2 : (m : M) ∈ L ⊓ M₀).1
  have hm₀ : (m : M)⁻¹ ∈ M₀ := inv_mem (m.2 : (m : M) ∈ L ⊓ M₀).2
  have e : unramifiedTwist π H q t (m : M)⁻¹ = unramifiedTwist π H q s (m : M)⁻¹ := by
    rw [unramifiedTwist_apply_of_eq_one π q t (hM₀ _ hm₀),
      unramifiedTwist_apply_of_eq_one π q s (hM₀ _ hm₀)]
  have hLm := hL ⟨m, hmL⟩
  change (unramifiedTwist π H q t).dual (m : M) ℓ = ℓ
  change (unramifiedTwist π H q s).dual (m : M) ℓ = ℓ at hLm
  rw [Representation.dual_apply, e, ← Representation.dual_apply]
  exact hLm

/-- If `H` is trivial on an open subgroup, every unramified twist of a smooth representation
is smooth. -/
theorem isSmooth_unramifiedTwist {π : Representation ℂ M V} (hπ : IsSmooth π)
    {H : M →* Multiplicative (ι → ℤ)} (q : ℝ) (M₀ : OpenSubgroup M) (hM₀ : ∀ m ∈ M₀, H m = 1)
    (s : ι → ℂ) : IsSmooth (unramifiedTwist π H q s) := by
  intro v
  obtain ⟨L, hL⟩ := hπ v
  refine ⟨L ⊓ M₀, ?_⟩
  rw [fixedVectors, Representation.mem_invariants] at hL ⊢
  intro m
  have hmL : (m : M) ∈ L := (m.2 : (m : M) ∈ L ⊓ M₀).1
  have hm₀ : (m : M) ∈ M₀ := (m.2 : (m : M) ∈ L ⊓ M₀).2
  change unramifiedTwist π H q s (m : M) v = v
  rw [unramifiedTwist_apply_of_eq_one π q s (hM₀ _ hm₀)]
  exact hL ⟨m, hmL⟩

end Character

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- **The integrand on a flat family of unramified twists.** If `G = Q.P K`, `K` is open and
`H` is trivial on the Levi components of `Q.P ∩ K`, then for a family `F` of sections of
`I_Q(π_s)` flat for `K`, a point `k` and a functional `ℓ`, there are a continuous function
`c` and a function `g` on `(N_Q ∩ N') \ N'` with
`ℓ(F_s(y k)) = g(x) e^{⟨c(x), s⟩}` at the coset `x` of `y`, for every `s`. -/
theorem LeviParabolic.exists_twistedIntegrand {M : Subgroup G} (Q : LeviParabolic M)
    {K : Subgroup G} {n : ℕ} {π : Representation ℂ M V} {H : M →* Multiplicative (Fin n → ℤ)}
    {q : ℝ} (hKo : IsOpen (K : Set G)) (hG : ∀ g : G, ∃ p ∈ Q.P, ∃ k ∈ K, g = p * k)
    (hH : ∀ p : Q.P, (p : G) ∈ K → H (Q.toParabolic.split.projection p) = 1)
    {F : ∀ s, Q.toParabolic.sections (unramifiedTwist π H q s)}
    (hF : Q.Flat K (unramifiedTwist π H q) F) (N' : Subgroup G) (k : G)
    (ℓ : Module.Dual ℂ V) (s₀ : Fin n → ℂ) :
    ∃ (c : WeylQuotient Q.N N' 1 → Fin n → ℂ) (g : WeylQuotient Q.N N' 1 → ℂ), Continuous c ∧
      ∀ (s : Fin n → ℂ) (Φ : WeylQuotient Q.N N' 1 → V),
        (∀ y : N', Φ (Quotient.mk _ y) =
          Q.toParabolic.eval (unramifiedTwist π H q s) (F s) (1⁻¹ * (y : G) * k)) →
        ∀ x, ℓ (Φ x) = g x * Complex.exp (pairingCLM n (c x) s) := by
  obtain ⟨ht, hmul, hright, hK1⟩ := Q.exists_unramifiedHeight H hG hH
  let φ : Multiplicative (Fin n → ℤ) → Fin n → ℂ := fun m i =>
    -(Real.log q : ℂ) * ((Multiplicative.toAdd m i : ℤ) : ℂ)
  let c' : N' → Fin n → ℂ := fun y => φ (ht (1⁻¹ * (y : G) * k))
  have hinv : ∀ (u : (movedRadical Q.N 1).subgroupOf N') (y : N'), c' (u.val * y) = c' y := by
    intro u y
    have hu : ((u.val : N') : G) ∈ Q.N := by
      have hu' : ((u.val : N') : G) ∈ movedRadical Q.N 1 := Subgroup.mem_subgroupOf.mp u.2
      have hu'' : (MulAut.conj (1 : G)⁻¹).toMonoidHom ((u.val : N') : G) ∈ Q.N := hu'
      simpa using hu''
    have e : ht (1⁻¹ * ((u.val * y : N') : G) * k) = ht (1⁻¹ * (y : G) * k) := by
      rw [show 1⁻¹ * ((u.val * y : N') : G) * k =
          ((⟨_, Q.split.unipotent_le hu⟩ : Q.P) : G) * (1⁻¹ * (y : G) * k) by
          rw [Subgroup.coe_mul]; group,
        hmul ⟨_, Q.split.unipotent_le hu⟩,
        show Q.toParabolic.split.projection ⟨_, Q.split.unipotent_le hu⟩ = 1 from
          Q.split.projection_unipotent ⟨_, hu⟩, map_one, one_mul]
    change φ (ht _) = φ (ht _)
    rw [e]
  let c : WeylQuotient Q.N N' 1 → Fin n → ℂ :=
    QuotientIntegration.descend ((movedRadical Q.N 1).subgroupOf N') c' hinv
  have hlc : IsLocallyConstant fun y : N' => ht (1⁻¹ * (y : G) * k) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro y₀
    have hcont : Continuous fun y : N' => k⁻¹ * ((y₀ : G)⁻¹ * (y : G)) * k :=
      (continuous_const.mul (continuous_const.mul continuous_subtype_val)).mul continuous_const
    have hmem : (fun y : N' => k⁻¹ * ((y₀ : G)⁻¹ * (y : G)) * k) ⁻¹' (K : Set G) ∈ 𝓝 y₀ := by
      apply (hKo.preimage hcont).mem_nhds
      change k⁻¹ * ((y₀ : G)⁻¹ * (y₀ : G)) * k ∈ K
      rw [inv_mul_cancel, mul_one, inv_mul_cancel]
      exact K.one_mem
    filter_upwards [hmem] with y hy
    have e : 1⁻¹ * (y : G) * k = (1⁻¹ * (y₀ : G) * k) * (k⁻¹ * ((y₀ : G)⁻¹ * (y : G)) * k) := by
      group
    rw [e, hright _ _ hy]
  have hc' : Continuous c' := (hlc.comp φ).continuous
  have hc : Continuous c := by
    change Continuous (QuotientIntegration.descend _ c' hinv)
    unfold QuotientIntegration.descend
    exact hc'.quotient_lift _
  refine ⟨c, fun x => ℓ (Q.toParabolic.eval (unramifiedTwist π H q s₀) (F s₀)
      (1⁻¹ * (x.out : G) * k)) * Complex.exp (-(pairingCLM n (c x) s₀)), hc, ?_⟩
  intro s Φ hΦ x
  have hcx : c x = φ (ht (1⁻¹ * (x.out : G) * k)) := by
    conv_lhs => rw [← Quotient.out_eq x]
    rfl
  have hΦx : Φ x = Q.toParabolic.eval (unramifiedTwist π H q s) (F s)
      (1⁻¹ * (x.out : G) * k) := by
    rw [← hΦ x.out, Quotient.out_eq]
  obtain ⟨p, hp, k', hk', hz⟩ := hG (1⁻¹ * (x.out : G) * k)
  have hhz : ht (1⁻¹ * (x.out : G) * k) = H (Q.toParabolic.split.projection ⟨p, hp⟩) := by
    rw [hz, show p * k' = ((⟨p, hp⟩ : Q.P) : G) * k' from rfl, hmul, hK1 k' hk', mul_one]
  have hχ : ∀ t : Fin n → ℂ,
      ((unramifiedCharacter H q t (Q.toParabolic.split.projection ⟨p, hp⟩) : ℂˣ) : ℂ) =
        Complex.exp (pairingCLM n (c x) t) := by
    intro t
    simp only [unramifiedCharacter, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0]
    congr 1
    rw [pairingCLM_apply, hcx]
    simp only [φ]
    rw [hhz]
    rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hdiff : ((unramifiedCharacter H q (s - s₀)
      (Q.toParabolic.split.projection ⟨p, hp⟩) : ℂˣ) : ℂ) =
        Complex.exp (pairingCLM n (c x) s) * Complex.exp (-(pairingCLM n (c x) s₀)) := by
    have e := unramifiedCharacter_val_eq_mul H q s s₀ (Q.toParabolic.split.projection ⟨p, hp⟩)
    rw [hχ s, hχ s₀] at e
    rw [e, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  have hev := hF.eval_mul_unramified s s₀ ⟨p, hp⟩ hk'
  rw [hΦx, hz]
  dsimp only
  rw [hz]
  change ℓ (Q.toParabolic.eval _ (F s) (((⟨p, hp⟩ : Q.P) : G) * k')) = _
  rw [hev, map_smul, smul_eq_mul, hdiff]
  ring

/-- **Two realizations of the same-Levi integral agree.** Let `K` be open with `G = Q.P K` and
`G = Q'.P K`, `H` trivial on the Levi components of `Q.P ∩ K`, `π` smooth, and compact open
subgroups cofinal in `M`. If `J₁` and `J₂` are meromorphic for `Q, Q'` in the compact picture
of `K`, with denominators `D₁` and `D₂`, and are given by the same-Levi integral for `μ` on
nonempty open sets `C₁` and `C₂` of parameters, then `J₁(s) = J₂(s)` wherever `D₁(s) ≠ 0` and
`D₂(s) ≠ 0`. -/
theorem LeviParabolic.eq_of_realizes_of_meromorphic {M : Subgroup G} {Q Q' : LeviParabolic M}
    {K : Subgroup G} {n : ℕ} {π : Representation ℂ M V} {H : M →* Multiplicative (Fin n → ℤ)}
    {q : ℝ} (hKo : IsOpen (K : Set G)) (hG : ∀ g : G, ∃ p ∈ Q.P, ∃ k ∈ K, g = p * k)
    (hH : ∀ p : Q.P, (p : G) ∈ K → H (Q.toParabolic.split.projection p) = 1)
    (hG' : ∀ g : G, ∃ p ∈ Q'.P, ∃ k ∈ K, g = p * k) (hπ : IsSmooth π)
    (hcofinal : ∀ L : OpenSubgroup M, ∃ L' : OpenSubgroup M, IsCompact (L' : Set M) ∧ L' ≤ L)
    [MeasurableSpace (WeylQuotient Q.N Q'.N 1)] [OpensMeasurableSpace (WeylQuotient Q.N Q'.N 1)]
    (μ : Measure (WeylQuotient Q.N Q'.N 1))
    {J₁ J₂ : ∀ s, (Q.toParabolic.ind (unramifiedTwist π H q s)).IntertwiningMap
      (Q'.toParabolic.ind (unramifiedTwist π H q s))}
    {D₁ D₂ : (Fin n → ℂ) → ℂ} (hD₁ : AnalyticOnNhd ℂ D₁ univ) (hD₁0 : ∃ s, D₁ s ≠ 0)
    (hD₂ : AnalyticOnNhd ℂ D₂ univ) (hD₂0 : ∃ s, D₂ s ≠ 0)
    (hJ₁ : ∀ f : ∀ s, Q.toParabolic.sections (unramifiedTwist π H q s),
      Q.Flat K (unramifiedTwist π H q) f →
      ∃ (m : ℕ) (a : Fin m → (Fin n → ℂ) → ℂ)
        (b : Fin m → ∀ s, Q'.toParabolic.sections (unramifiedTwist π H q s)),
        (∀ i, AnalyticOnNhd ℂ (a i) univ) ∧ (∀ i, Q'.Flat K (unramifiedTwist π H q) (b i)) ∧
        ∀ s, D₁ s ≠ 0 → D₁ s • J₁ s (f s) = ∑ i, a i s • b i s)
    (hJ₂ : ∀ f : ∀ s, Q.toParabolic.sections (unramifiedTwist π H q s),
      Q.Flat K (unramifiedTwist π H q) f →
      ∃ (m : ℕ) (a : Fin m → (Fin n → ℂ) → ℂ)
        (b : Fin m → ∀ s, Q'.toParabolic.sections (unramifiedTwist π H q s)),
        (∀ i, AnalyticOnNhd ℂ (a i) univ) ∧ (∀ i, Q'.Flat K (unramifiedTwist π H q) (b i)) ∧
        ∀ s, D₂ s ≠ 0 → D₂ s • J₂ s (f s) = ∑ i, a i s • b i s)
    {C₁ C₂ : Set (Fin n → ℂ)} (hC₁ : IsOpen C₁) (hC₁ne : C₁.Nonempty) (hC₂ : IsOpen C₂)
    (hC₂ne : C₂.Nonempty) (hR₁ : ∀ s ∈ C₁, Q.Realizes Q' (unramifiedTwist π H q s) μ (J₁ s))
    (hR₂ : ∀ s ∈ C₂, Q.Realizes Q' (unramifiedTwist π H q s) μ (J₂ s)) :
    ∀ s, D₁ s ≠ 0 → D₂ s ≠ 0 → J₁ s = J₂ s := by
  intro s₀ hs₁ hs₂
  let M₀ : OpenSubgroup M :=
    { toSubgroup := K.subgroupOf M, isOpen' := hKo.preimage continuous_subtype_val }
  have hM₀ : ∀ m ∈ M₀, H m = 1 := by
    intro m hm
    have h1 := hH ⟨m, Q.split.levi_le m.2⟩ hm
    rwa [show Q.toParabolic.split.projection ⟨m, Q.split.levi_le m.2⟩ = m from
      Q.split.projection_levi m] at h1
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  obtain ⟨F, hF, rfl⟩ := unramifiedFlat Q K π H q hKo hG hH s₀ f
  obtain ⟨m₁, a₁, b₁, ha₁, hb₁, he₁⟩ := hJ₁ F hF
  obtain ⟨m₂, a₂, b₂, ha₂, hb₂, he₂⟩ := hJ₂ F hF
  apply LeviParabolic.sections_ext_of_eval_eq Q' hG'
  intro k hk
  apply Langlands.Endoscopy.Tempered.FiniteLocal.separate hcofinal (isSmooth_unramifiedTwist hπ q M₀ hM₀ s₀)
  intro ℓ
  have hℓ : ∀ s, IsSmoothVector (unramifiedTwist π H q s).dual ℓ.val := fun s =>
    isSmoothVector_dual_unramifiedTwist M₀ hM₀ ℓ.property
  obtain ⟨c, g, hc, hΦ⟩ := Q.exists_twistedIntegrand hKo hG hH hF Q'.N k ℓ.val s₀
  have key : ∀ (J : ∀ s, (Q.toParabolic.ind (unramifiedTwist π H q s)).IntertwiningMap
      (Q'.toParabolic.ind (unramifiedTwist π H q s))) (C : Set (Fin n → ℂ)),
      (∀ s ∈ C, Q.Realizes Q' (unramifiedTwist π H q s) μ (J s)) → ∀ s ∈ C,
      Integrable (fun x => g x * Complex.exp (pairingCLM n (c x) s)) μ ∧
        ∫ x, g x * Complex.exp (pairingCLM n (c x) s) ∂μ =
          ℓ.val (Q'.toParabolic.eval _ (J s (F s)) k) := by
    intro J C hR s hs
    obtain ⟨Φ, hΦmk, hint⟩ := hR s hs (F s) k
    have hfun : (fun x => ℓ.val (Φ x)) = fun x => g x * Complex.exp (pairingCLM n (c x) s) :=
      funext (hΦ s Φ hΦmk)
    have hi := (hint ⟨ℓ.val, hℓ s⟩).1
    have he := (hint ⟨ℓ.val, hℓ s⟩).2
    change Integrable (fun x => ℓ.val (Φ x)) μ at hi
    change ∫ x, ℓ.val (Φ x) ∂μ = ℓ.val (Q'.toParabolic.eval _ (J s (F s)) k) at he
    rw [hfun] at hi he
    exact ⟨hi, he⟩
  have hψ : ∀ (m : ℕ) (a : Fin m → (Fin n → ℂ) → ℂ)
      (b : Fin m → ∀ s, Q'.toParabolic.sections (unramifiedTwist π H q s)),
      (∀ i, Q'.Flat K (unramifiedTwist π H q) (b i)) → ∀ s,
      ℓ.val (Q'.toParabolic.eval _ (∑ i, a i s • b i s) k) =
        ∑ i, a i s * ℓ.val (Q'.toParabolic.eval _ (b i s₀) k) := by
    intro m a b hb s
    rw [Parabolic.eval_sum_smul, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, hb i s s₀ k hk]
  have hrel : ∀ (J : ∀ s, (Q.toParabolic.ind (unramifiedTwist π H q s)).IntertwiningMap
      (Q'.toParabolic.ind (unramifiedTwist π H q s))) (D : (Fin n → ℂ) → ℂ) (m : ℕ)
      (a : Fin m → (Fin n → ℂ) → ℂ)
      (b : Fin m → ∀ s, Q'.toParabolic.sections (unramifiedTwist π H q s)),
      (∀ i, Q'.Flat K (unramifiedTwist π H q) (b i)) →
      (∀ s, D s ≠ 0 → D s • J s (F s) = ∑ i, a i s • b i s) → ∀ s, D s ≠ 0 →
      D s * ℓ.val (Q'.toParabolic.eval _ (J s (F s)) k) =
        ∑ i, a i s * ℓ.val (Q'.toParabolic.eval _ (b i s₀) k) := by
    intro J D m a b hb he s hDs
    rw [← hψ m a b hb s, ← he s hDs, ← smul_eq_mul, ← map_smul]
    rfl
  have han : ∀ (m : ℕ) (a : Fin m → (Fin n → ℂ) → ℂ),
      (∀ i, AnalyticOnNhd ℂ (a i) univ) → ∀ (w : Fin m → ℂ),
      AnalyticOnNhd ℂ (fun s => ∑ i, a i s * w i) univ := by
    intro m a ha w s _
    exact Finset.analyticAt_fun_sum _ fun i _ => (ha i s (mem_univ _)).mul analyticAt_const
  have hint : ∀ s ∈ C₁ ∪ C₂,
      Integrable (fun x => g x * Complex.exp (pairingCLM n (c x) s)) μ := by
    rintro s (hs | hs)
    exacts [(key J₁ C₁ hR₁ s hs).1, (key J₂ C₂ hR₂ s hs).1]
  have hid := mul_eq_mul_of_twistedIntegral g c hc.aestronglyMeasurable hC₁ hC₂ hC₁ne hC₂ne
    hint hD₁ hD₁0 (han m₁ a₁ ha₁ _) hD₂ hD₂0 (han m₂ a₂ ha₂ _)
    (fun s hs hDs => by rw [(key J₁ C₁ hR₁ s hs).2]; exact hrel J₁ D₁ m₁ a₁ b₁ hb₁ he₁ s hDs)
    (fun s hs hDs => by rw [(key J₂ C₂ hR₂ s hs).2]; exact hrel J₂ D₂ m₂ a₂ b₂ hb₂ he₂ s hDs)
    s₀
  rw [← hrel J₁ D₁ m₁ a₁ b₁ hb₁ he₁ s₀ hs₁, ← hrel J₂ D₂ m₂ a₂ b₂ hb₂ he₂ s₀ hs₂] at hid
  have hne : D₂ s₀ * D₁ s₀ ≠ 0 := mul_ne_zero hs₂ hs₁
  apply mul_left_cancel₀ hne
  calc D₂ s₀ * D₁ s₀ * ℓ.val (Q'.toParabolic.eval _ (J₁ s₀ (F s₀)) k)
      = D₂ s₀ * (D₁ s₀ * ℓ.val (Q'.toParabolic.eval _ (J₁ s₀ (F s₀)) k)) := mul_assoc _ _ _
    _ = D₁ s₀ * (D₂ s₀ * ℓ.val (Q'.toParabolic.eval _ (J₂ s₀ (F s₀)) k)) := hid
    _ = D₂ s₀ * D₁ s₀ * ℓ.val (Q'.toParabolic.eval _ (J₂ s₀ (F s₀)) k) := by ring

/-- Where two analytic functions on a complex normed space, neither identically zero, are both
nonzero is an open dense set. -/
theorem isOpen_dense_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D₁ D₂ : E → ℂ} (hD₁ : AnalyticOnNhd ℂ D₁ univ) (hD₁0 : ∃ s, D₁ s ≠ 0)
    (hD₂ : AnalyticOnNhd ℂ D₂ univ) (hD₂0 : ∃ s, D₂ s ≠ 0) :
    IsOpen {s | D₁ s ≠ 0 ∧ D₂ s ≠ 0} ∧ Dense {s | D₁ s ≠ 0 ∧ D₂ s ≠ 0} := by
  have ho₁ : IsOpen {s | D₁ s ≠ 0} :=
    isOpen_ne_fun (continuousOn_univ.mp hD₁.continuousOn) continuous_const
  have ho₂ : IsOpen {s | D₂ s ≠ 0} :=
    isOpen_ne_fun (continuousOn_univ.mp hD₂.continuousOn) continuous_const
  refine ⟨ho₁.inter ho₂, ?_⟩
  rw [dense_iff_inter_open]
  intro U hU hUne
  obtain ⟨s, hsU, hs⟩ := exists_mem_ne_zero_of_analyticOnNhd_univ hD₁ hD₁0 hU hUne
  obtain ⟨t, ⟨htU, ht₁⟩, ht₂⟩ :=
    exists_mem_ne_zero_of_analyticOnNhd_univ hD₂ hD₂0 (hU.inter ho₁) ⟨s, hsU, hs⟩
  exact ⟨t, htU, ht₁, ht₂⟩

section Dense

variable {Λ : Type w} [NormedAddCommGroup Λ] [NormedSpace ℂ Λ]

/-- A normalized value of `J₁` is one of `J₂` if `J₁` and `J₂` agree on `S` on an open dense
set of parameters. -/
theorem SameLeviFamily.IsNormalizedValue.of_eqOn_dense {M : Subgroup G} {K : Subgroup G}
    {S : Set (LeviParabolic M)} {π : Λ → Representation ℂ M V}
    {J₁ J₂ : ∀ s, SameLeviFamily M (π s)} {r : Λ → LeviParabolic M → LeviParabolic M → ℂ}
    {s₀ : Λ} {R : SameLeviFamily M (π s₀)} {W : Set Λ} (hWo : IsOpen W) (hWd : Dense W)
    (hJ : ∀ s ∈ W, ∀ Q ∈ S, ∀ Q' ∈ S, J₁ s Q Q' = J₂ s Q Q')
    (h : SameLeviFamily.IsNormalizedValue K S π J₁ r s₀ R) :
    SameLeviFamily.IsNormalizedValue K S π J₂ r s₀ R := by
  obtain ⟨R', hhol, hval, U, hU, O, hO, hOU, hUO, hJO⟩ := h
  refine ⟨R', hhol, hval, U, hU, O ∩ W, hO.inter hWo, inter_subset_left.trans hOU, ?_, ?_⟩
  · exact hUO.trans (closure_minimal (hWd.open_subset_closure_inter hO) isClosed_closure)
  · intro s hs Q hQ Q' hQ'
    rw [hJO s hs.1 Q hQ Q' hQ', hJ s hs.2 Q hQ Q' hQ']

/-- Families that agree on `S` on an open dense set of parameters have the same normalized
values. -/
theorem SameLeviFamily.normalizedValue_eq_of_eqOn_dense {M : Subgroup G} {K : Subgroup G}
    {S : Set (LeviParabolic M)} {π : Λ → Representation ℂ M V}
    {J₁ J₂ : ∀ s, SameLeviFamily M (π s)} {r : Λ → LeviParabolic M → LeviParabolic M → ℂ}
    {s₀ : Λ} {W : Set Λ} (hWo : IsOpen W) (hWd : Dense W)
    (hJ : ∀ s ∈ W, ∀ Q ∈ S, ∀ Q' ∈ S, J₁ s Q Q' = J₂ s Q Q') :
    SameLeviFamily.normalizedValue K S π J₁ r s₀ =
      SameLeviFamily.normalizedValue K S π J₂ r s₀ := by
  have hP : SameLeviFamily.IsNormalizedValue K S π J₁ r s₀ =
      SameLeviFamily.IsNormalizedValue K S π J₂ r s₀ := by
    funext R
    exact propext ⟨fun h => h.of_eqOn_dense hWo hWd hJ, fun h => h.of_eqOn_dense hWo hWd
      fun s hs Q hQ Q' hQ' => (hJ s hs Q hQ Q' hQ').symm⟩
  unfold SameLeviFamily.normalizedValue
  rw [hP]

end Dense

/-- **Two realizations of the same-Levi integrals have the same normalized values.** Let `S` be
a finite set of parabolic decompositions with Levi factor `M`, `K` open with `G = Q.P K` and `H`
trivial on the Levi components of `Q.P ∩ K` for `Q ∈ S`, `π` smooth, and compact open subgroups
cofinal in `M`. If `J₁` and `J₂` are both meromorphic on `S` in the compact picture of `K` and
both realize the same-Levi integrals for `μ` on `S`, then for all normalizing factors `r` and
every `s₀` their normalized values at `s₀` coincide. -/
theorem SameLeviFamily.normalizedValue_eq_of_realizesOn {M : Subgroup G} {K : Subgroup G}
    {S : Set (LeviParabolic M)} (hS : S.Finite) {n : ℕ} {π : Representation ℂ M V}
    {H : M →* _root_.Multiplicative (Fin n → ℤ)} {q : ℝ} (hKo : IsOpen (K : Set G))
    (hG : ∀ Q ∈ S, ∀ g : G, ∃ p ∈ Q.P, ∃ k ∈ K, g = p * k)
    (hH : ∀ Q ∈ S, ∀ p : Q.P, (p : G) ∈ K → H (Q.toParabolic.split.projection p) = 1)
    (hπ : IsSmooth π)
    (hcofinal : ∀ L : OpenSubgroup M, ∃ L' : OpenSubgroup M, IsCompact (L' : Set M) ∧ L' ≤ L)
    [∀ Q Q' : LeviParabolic M, MeasurableSpace (WeylQuotient Q.N Q'.N 1)]
    [∀ Q Q' : LeviParabolic M, OpensMeasurableSpace (WeylQuotient Q.N Q'.N 1)]
    (μ : ∀ Q Q' : LeviParabolic M, Measure (WeylQuotient Q.N Q'.N 1))
    {J₁ J₂ : ∀ s, SameLeviFamily M (unramifiedTwist π H q s)}
    (hm₁ : SameLeviFamily.MeromorphicOn K S (unramifiedTwist π H q) J₁)
    (hr₁ : SameLeviFamily.RealizesOn S (unramifiedTwist π H q) μ J₁)
    (hm₂ : SameLeviFamily.MeromorphicOn K S (unramifiedTwist π H q) J₂)
    (hr₂ : SameLeviFamily.RealizesOn S (unramifiedTwist π H q) μ J₂)
    (r : (Fin n → ℂ) → LeviParabolic M → LeviParabolic M → ℂ) (s₀ : Fin n → ℂ) :
    SameLeviFamily.normalizedValue K S (unramifiedTwist π H q) J₁ r s₀ =
      SameLeviFamily.normalizedValue K S (unramifiedTwist π H q) J₂ r s₀ := by
  have hpair : ∀ Q ∈ S, ∀ Q' ∈ S, ∃ W : Set (Fin n → ℂ), IsOpen W ∧ Dense W ∧
      ∀ s ∈ W, J₁ s Q Q' = J₂ s Q Q' := by
    intro Q hQ Q' hQ'
    obtain ⟨D₁, hD₁, hD₁0, hJ₁⟩ := hm₁ Q hQ Q' hQ'
    obtain ⟨D₂, hD₂, hD₂0, hJ₂⟩ := hm₂ Q hQ Q' hQ'
    obtain ⟨C₁, hC₁, hC₁ne, hR₁⟩ := hr₁ Q hQ Q' hQ'
    obtain ⟨C₂, hC₂, hC₂ne, hR₂⟩ := hr₂ Q hQ Q' hQ'
    obtain ⟨hWo, hWd⟩ := isOpen_dense_ne_zero hD₁ hD₁0 hD₂ hD₂0
    exact ⟨_, hWo, hWd, fun s hs =>
      LeviParabolic.eq_of_realizes_of_meromorphic (J₁ := fun s => J₁ s Q Q')
        (J₂ := fun s => J₂ s Q Q') hKo (hG Q hQ) (hH Q hQ) (hG Q' hQ') hπ hcofinal (μ Q Q')
        hD₁ hD₁0 hD₂ hD₂0 hJ₁ hJ₂ hC₁ hC₁ne hC₂ hC₂ne hR₁ hR₂ s hs.1 hs.2⟩
  choose! W hWo hWd hWJ using hpair
  have hW'o : IsOpen (⋂ p ∈ S ×ˢ S, W p.1 p.2) :=
    (hS.prod hS).isOpen_biInter fun p hp => hWo p.1 hp.1 p.2 hp.2
  have hW'd : Dense (⋂ p ∈ S ×ˢ S, W p.1 p.2) :=
    dense_biInter_of_isOpen (fun p hp => hWo p.1 hp.1 p.2 hp.2) (hS.prod hS).countable
      (fun p hp => hWd p.1 hp.1 p.2 hp.2)
  refine SameLeviFamily.normalizedValue_eq_of_eqOn_dense hW'o hW'd ?_
  intro s hs Q hQ Q' hQ'
  exact hWJ Q hQ Q' hQ' s (mem_iInter₂.mp hs (Q, Q') ⟨hQ, hQ'⟩)

end Langlands.Endoscopy.GenericIntertwining
