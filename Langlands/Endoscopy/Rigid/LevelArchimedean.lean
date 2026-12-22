import Langlands.Endoscopy.Rigid.LevelCocycles
import Langlands.Endoscopy.Rigid.ClassMap.Characters
import Langlands.Endoscopy.Rigid.ArchimedeanGalois
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# `H²(Γ, u_{E/F,n})` for archimedean `F`

For `F ≅ ℝ` or `F ≅ ℂ` and `K` a separable closure of `F`, the group `Γ = Gal(K/F)` has order at
most two. For a group `{1, s}` of order two, a `2`-cocycle `c` is a coboundary exactly when
`c(s, s) c(1, 1)` is a norm `s(b) b` (`isTwoCoboundary_iff_orderTwoValue`). With this the
archimedean case of Kaletha's computation of `H²(Γ, u_{E/F,n})` (Kaletha, *Rigid inner forms of
real and p-adic groups*, Ann. of Math. 184 (2016), proof of Theorem 3.1) is elementary:

* a `2`-cocycle with values in a finite `Γ`-module `A` is a coboundary exactly when its
  push-forward along every Galois-equivariant character `A → Kˣ` has invariant `0`
  (`isTwoCoboundary_iff_forall_hasInvariant_of_archimedean`);
* `Γ` acts trivially on `u_{E/F,n}(K)` for `F ≅ ℝ` (`smul_levelU_eq_self_of_real`), and the
  `2`-cocycle supported at `(c, c)` with value the class of a primitive `n`-th root of unity
  placed at one point of `Γ_{E/F}` has invariant `1/2` under `(n/2) · N_{E/F}` for even `n`;
* `levelSecondCohomology_archimedean` is the archimedean case of
  `Langlands.Endoscopy.Rigid.LevelSecondCohomologyStatement`.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open CategoryTheory ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local ArchimedeanGalois

universe u

section OrderTwo

variable {G A : Type*} [Group G] [TopologicalSpace G] [CommGroup A] [MulDistribMulAction G A]

/-- The value `c(1, h)` of a `2`-cocycle does not depend on `h`. -/
theorem IsTwoCocycle.apply_one_left {c : G → G → A} (hc : IsTwoCocycle c) (h : G) :
    c 1 h = c 1 1 := by
  have := hc.2 1 1 h
  simp only [one_smul, one_mul] at this
  exact mul_right_cancel this

/-- The value `c(g, 1)` of a `2`-cocycle is `g c(1, 1)`. -/
theorem IsTwoCocycle.apply_one_right {c : G → G → A} (hc : IsTwoCocycle c) (g : G) :
    c g 1 = g • c 1 1 := by
  have := hc.2 g 1 1
  simp only [mul_one] at this
  exact (mul_right_cancel this).symm

/-- The element `c(s, s) c(1, 1)` of a `2`-cochain `c`; for a group `{1, s}` of order two it
represents the class of a `2`-cocycle `c` in `A^s / (1 + s)A`. -/
def orderTwoValue (s : G) (c : G → G → A) : A :=
  c s s * c 1 1

/-- For `s² = 1`, the element `c(s, s) c(1, 1)` of a `2`-cocycle is fixed by `s`. -/
theorem IsTwoCocycle.smul_orderTwoValue {c : G → G → A} (hc : IsTwoCocycle c) {s : G}
    (hs : s * s = 1) : s • orderTwoValue s c = orderTwoValue s c := by
  have := hc.2 s s s
  rw [hs, hc.apply_one_right s, hc.apply_one_left s] at this
  rw [orderTwoValue, smul_mul', this]

/-- For a discrete group `{1, s}` of order two, a `2`-cocycle `c` is a coboundary exactly when
`c(s, s) c(1, 1)` is a norm `s(b) b`. -/
theorem isTwoCoboundary_iff_orderTwoValue [DiscreteTopology G] {s : G}
    (hG : ∀ g : G, g = 1 ∨ g = s) (hs1 : s ≠ 1) (hs : s * s = 1) {c : G → G → A}
    (hc : IsTwoCocycle c) : IsTwoCoboundary c ↔ ∃ b : A, orderTwoValue s c = s • b * b := by
  constructor
  · rintro ⟨b, -, hb⟩
    refine ⟨b s, ?_⟩
    simp only [orderTwoValue, hb s s, hb 1 1, hs, one_smul, mul_one]
    rw [mul_inv_cancel, one_mul, mul_right_comm _ (b s), inv_mul_cancel_right]
  · rintro ⟨β, hβ⟩
    classical
    refine ⟨fun g => if g = 1 then c 1 1 else β, IsLocallyConstant.of_discrete _,
      fun σ τ => ?_⟩
    rcases hG σ with rfl | rfl <;> rcases hG τ with rfl | rfl
    · simp
    · simp [hs1, hc.apply_one_left]
    · simpa [hs1] using hc.apply_one_right _
    · simp only [hs, hs1, ite_false, ite_true]
      rw [mul_right_comm, ← hβ, orderTwoValue, mul_inv_cancel_right]

/-- Over the trivial group every `2`-cochain is a coboundary. -/
theorem isTwoCoboundary_of_forall_eq_one (hG : ∀ g : G, g = 1) (c : G → G → A) :
    IsTwoCoboundary c := by
  refine ⟨fun _ => c 1 1, IsLocallyConstant.const _, fun σ τ => ?_⟩
  rw [hG σ, hG τ]
  simp

open Classical in
/-- The `2`-cochain with value `t` at `(s, s)` and `1` elsewhere. -/
def orderTwoCocycle (s : G) (t : A) : G → G → A :=
  fun g h => if g = s ∧ h = s then t else 1

/-- For a discrete group `{1, s}` of order two and `t` fixed by `s`, `orderTwoCocycle s t` is a
`2`-cocycle. -/
theorem isTwoCocycle_orderTwoCocycle [DiscreteTopology G] {s : G}
    (hG : ∀ g : G, g = 1 ∨ g = s) (hs1 : s ≠ 1) (hs : s * s = 1) {t : A} (ht : s • t = t) :
    IsTwoCocycle (orderTwoCocycle s t) := by
  refine ⟨IsLocallyConstant.of_discrete _, fun σ τ ρ => ?_⟩
  rcases hG σ with rfl | rfl <;> rcases hG τ with rfl | rfl <;> rcases hG ρ with rfl | rfl <;>
    simp [orderTwoCocycle, Ne.symm hs1, hs, ht]

omit [TopologicalSpace G] [MulDistribMulAction G A] in
/-- The element `c(s, s) c(1, 1)` of `orderTwoCocycle s t` is `t`. -/
theorem orderTwoValue_orderTwoCocycle {s : G} (hs1 : s ≠ 1) (t : A) :
    orderTwoValue s (orderTwoCocycle s t) = t := by
  simp [orderTwoValue, orderTwoCocycle, Ne.symm hs1]

omit [Group G] [TopologicalSpace G] [MulDistribMulAction G A] in
/-- The push-forward of `orderTwoCocycle s t` along a homomorphism `χ` is
`orderTwoCocycle s (χ t)`. -/
theorem map_orderTwoCocycle {B : Type*} [CommGroup B] (s : G) (t : A) (χ : A →* B) :
    (fun g h => χ (orderTwoCocycle s t g h)) = orderTwoCocycle s (χ t) := by
  funext g h
  unfold orderTwoCocycle
  split_ifs <;> simp

end OrderTwo

section Archimedean

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]

omit [IsSepClosure F K] in
/-- A field extension of a field isomorphic to `ℝ` or `ℂ` has characteristic zero. -/
theorem charZero_of_archimedean (hF : Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ)) : CharZero K := by
  have : CharZero F := by
    rcases hF with hF | hF
    · obtain ⟨e⟩ := hF
      exact e.toRingHom.charZero
    · obtain ⟨e⟩ := hF
      exact e.toRingHom.charZero
  exact charZero_of_injective_algebraMap (algebraMap F K).injective

/-- For `F ≅ ℝ` the Galois group `Gal(K/F) = {1, c}` has two elements. -/
theorem card_eq_two_of_real (e : F ≃+* ℝ) : Nat.card (K ≃ₐ[F] K) = 2 :=
  Nat.card_eq_two_iff.2 ⟨1, conj e, (conj_ne_one (K := K) e).symm, Set.eq_univ_of_forall fun σ => by
    rcases eq_one_or_eq_conj e σ with rfl | rfl
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ rfl⟩

/-- Complex conjugation inverts the roots of unity of `Kˣ`. -/
theorem conj_smul_units_of_pow_eq_one (e : F ≃+* ℝ) {x : Kˣ} {k : ℕ} (hk : 0 < k)
    (hx : x ^ k = 1) : conj (K := K) e • x = x⁻¹ := by
  apply Units.ext
  rw [Units.val_inv_eq_inv_val]
  exact conj_apply_of_pow_eq_one e hk (by rw [← Units.val_pow_eq_pow_val, hx, Units.val_one])

/-- For `F ≅ ℝ`, a `2`-cocycle `f` with values in `Kˣ` and `f(c, c) f(1, 1) = -1` is not a
coboundary, since `-1` is not a norm `z z̄`. -/
theorem not_isTwoCoboundary_of_orderTwoValue_eq_neg_one (e : F ≃+* ℝ)
    {f : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → Kˣ} (hf : IsTwoCocycle f)
    (h : orderTwoValue (conj e) f = -1) : ¬ IsTwoCoboundary f := by
  have : DiscreteTopology (K ≃ₐ[F] K) := discreteTopology_of_archimedean (Or.inl ⟨e⟩)
  rw [isTwoCoboundary_iff_orderTwoValue (eq_one_or_eq_conj e) (conj_ne_one e) (conj_mul_self e)
    hf]
  rintro ⟨β, hβ⟩
  apply mul_conj_ne_neg_one e (β : K)
  have := congrArg Units.val (h.symm.trans hβ)
  rw [Units.val_neg, Units.val_one, Units.val_mul] at this
  rw [mul_comm]
  exact this.symm

/-- The duality statement for `F ≅ ℝ`: if the push-forward of a `2`-cocycle `c` with values in a
finite `Γ`-module `A` along every Galois-equivariant character `A → Kˣ` has invariant `0`, then
`c` is a coboundary. -/
theorem isTwoCoboundary_of_forall_hasInvariant_of_real (e : F ≃+* ℝ)
    {inv : cohomology (unitsModule F K) 2 → RationalModIntegers} (hinv : IsLocalInvariant F K inv)
    {A : Type u} [CommGroup A] [MulDistribMulAction (K ≃ₐ[F] K) A] [Finite A]
    {c : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → A} (hc : IsTwoCocycle c)
    (h : ∀ χ : A →* Kˣ, (∀ (σ : K ≃ₐ[F] K) (a : A), χ (σ • a) = σ • χ a) →
      HasInvariant inv (fun σ τ => χ (c σ τ)) 0) :
    IsTwoCoboundary c := by
  have : DiscreteTopology (K ≃ₐ[F] K) := discreteTopology_of_archimedean (Or.inl ⟨e⟩)
  have : CharZero K := charZero_of_archimedean (Or.inl ⟨e⟩)
  have : IsSepClosed K := IsSepClosure.sep_closed F
  have hG := eq_one_or_eq_conj (K := K) e
  have hs1 := conj_ne_one (K := K) e
  have hs := conj_mul_self (K := K) e
  rw [isTwoCoboundary_iff_orderTwoValue hG hs1 hs hc]
  by_contra hne
  let ν : A →* A :=
    { toFun := fun b => conj (K := K) e • b * b
      map_one' := by simp
      map_mul' := fun a b => by rw [smul_mul', mul_mul_mul_comm] }
  have hα : (QuotientGroup.mk (orderTwoValue (conj e) c) : A ⧸ ν.range) ≠ 1 := by
    rw [ne_eq, QuotientGroup.eq_one_iff]
    rintro ⟨b, hb⟩
    exact hne ⟨b, hb.symm⟩
  have : NeZero ((Monoid.exponent (A ⧸ ν.range) : ℕ) : K) :=
    ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (A ⧸ ν.range) K hα
  let χ : A →* Kˣ := φ.comp (QuotientGroup.mk' ν.range)
  have hχν : ∀ b, χ (conj (K := K) e • b) * χ b = 1 := fun b => by
    rw [← map_mul]
    change φ (QuotientGroup.mk (ν b)) = 1
    rw [(QuotientGroup.eq_one_iff _).2 (MonoidHom.mem_range.2 ⟨b, rfl⟩), map_one]
  have hχ : ∀ (σ : K ≃ₐ[F] K) (a : A), χ (σ • a) = σ • χ a := by
    intro σ a
    rcases hG σ with rfl | rfl
    · rw [one_smul, one_smul]
    · rw [conj_smul_units_of_pow_eq_one e Nat.card_pos
        (by rw [← map_pow, pow_card_eq_one', map_one] : χ a ^ Nat.card A = 1)]
      exact eq_inv_of_mul_eq_one_left (hχν a)
  have hfc := hc.map χ hχ
  have hcb : IsTwoCoboundary fun σ τ => χ (c σ τ) :=
    (isTwoCoboundary_iff _ hfc).2
      ((hinv.eq_zero_iff _).1 ((hasInvariant_iff inv hfc 0).1 (h χ hχ)))
  refine not_isTwoCoboundary_of_orderTwoValue_eq_neg_one e hfc ?_ hcb
  have hval : orderTwoValue (conj e) (fun σ τ => χ (c σ τ)) = χ (orderTwoValue (conj e) c) :=
    (map_mul χ _ _).symm
  have h1 : χ (orderTwoValue (conj e) c) ≠ 1 := hφ
  have h2 : χ (orderTwoValue (conj e) c) * χ (orderTwoValue (conj e) c) = 1 := by
    have h := hχν (orderTwoValue (conj e) c)
    rwa [hc.smul_orderTwoValue hs] at h
  rw [hval]
  apply Units.ext
  have h2' := congrArg Units.val h2
  rw [Units.val_mul, Units.val_one] at h2'
  rcases mul_self_eq_one_iff.1 h2' with h3 | h3
  · exact absurd (Units.ext h3) h1
  · rw [h3, Units.val_neg, Units.val_one]

/-- **Duality for archimedean `F`.** For `F ≅ ℝ` or `F ≅ ℂ`, a `2`-cocycle `c` with values in a
finite `Γ`-module `A` is a coboundary exactly when its push-forward along every
Galois-equivariant character `A → Kˣ` has invariant `0`. -/
theorem isTwoCoboundary_iff_forall_hasInvariant_of_archimedean
    (hF : Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))
    {inv : cohomology (unitsModule F K) 2 → RationalModIntegers} (hinv : IsLocalInvariant F K inv)
    {A : Type u} [CommGroup A] [MulDistribMulAction (K ≃ₐ[F] K) A] [Finite A]
    {c : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → A} (hc : IsTwoCocycle c) :
    IsTwoCoboundary c ↔ ∀ χ : A →* Kˣ, (∀ (σ : K ≃ₐ[F] K) (a : A), χ (σ • a) = σ • χ a) →
      HasInvariant inv (fun σ τ => χ (c σ τ)) 0 := by
  refine ⟨fun hcb χ hχ =>
    hasInvariant_zero_of_isTwoCoboundary hinv (hc.map χ hχ) (hcb.map χ hχ), fun h => ?_⟩
  rcases hF with hF | hF
  · obtain ⟨e⟩ := hF
    exact isTwoCoboundary_of_forall_hasInvariant_of_real e hinv hc h
  · obtain ⟨e⟩ := hF
    exact isTwoCoboundary_of_forall_eq_one (eq_one_of_complex e) c

/-- For `F ≅ ℝ`, `Gal(K/F)` acts trivially on `u_{E/F,n}(K)`: for `f ∈ R_{E/F}[n]`, the quotient
`f / c(f)` is the constant map with value `f(1) f(c)`. -/
theorem smul_levelU_eq_self_of_real (e : F ≃+* ℝ) (i : Level F K) (σ : K ≃ₐ[F] K)
    (x : LevelU i) : σ • x = x := by
  rcases eq_one_or_eq_conj e σ with rfl | rfl
  · exact one_smul _ x
  induction x using QuotientGroup.induction_on with
  | H f =>
    have hs : (conj (K := K) e)⁻¹ = conj e := inv_eq_of_mul_eq_one_left (conj_mul_self e)
    have hss : conj (K := K) e * conj e = 1 := conj_mul_self e
    have hval : ∀ y : i.Quot, Units.map (conj (K := K) e : K →* K) (f.1 y) = (f.1 y)⁻¹ :=
      fun y => Units.ext (congrArg Units.val
        (conj_smul_units_of_pow_eq_one e i.order.pos (f.2 y)))
    change QuotientGroup.mk (levelRAction i (conj e) f) = QuotientGroup.mk f
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
    refine ⟨f.1 (QuotientGroup.mk (conj e)) * f.1 (QuotientGroup.mk 1), ?_, fun x => ?_⟩
    · rw [mul_pow, f.2, f.2, one_mul]
    · obtain ⟨τ, rfl⟩ := QuotientGroup.mk_surjective x
      change ((conj e • f.1) (QuotientGroup.mk τ))⁻¹ * f.1 (QuotientGroup.mk τ) = _
      rw [LevelMaps.smul_apply, hs, hval, inv_inv, MulAction.Quotient.smul_mk, smul_eq_mul]
      rcases eq_one_or_eq_conj e τ with rfl | rfl
      · rw [mul_one]
      · rw [hss, mul_comm]

/-- For `F ≅ ℝ`, an `n`-th root of unity `ζ` with `ζ^a = -1` gives a `2`-cocycle of `u_{E/F,n}`
whose push-forward under `a · N_{E/F}` has invariant `1/2`: the cocycle supported at `(c, c)`
with value the class of `ζ` placed at one point of `Γ_{E/F}`. -/
theorem exists_hasInvariant_half_of_real (e : F ≃+* ℝ)
    {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}
    (hhalf : ∀ y, y ≠ 0 → inv y = rationalClass (1 / 2)) (i : Level F K) (a : ℕ)
    (ha : (i.order : ℕ) ∣ a * (i.subgroup : Subgroup (K ≃ₐ[F] K)).index)
    (ζ : Kˣ) (hζ : ζ ^ (i.order : ℕ) = 1) (hζa : ζ ^ a = -1) :
    ∃ c : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → LevelU i, IsTwoCocycle c ∧
      HasInvariant inv (fun σ τ => levelCharacter i a ha (c σ τ)) (rationalClass (1 / 2)) := by
  have : DiscreteTopology (K ≃ₐ[F] K) := discreteTopology_of_archimedean (Or.inl ⟨e⟩)
  let t : LevelU i := QuotientGroup.mk (levelRDelta i (QuotientGroup.mk 1) ζ hζ)
  have hc : IsTwoCocycle (orderTwoCocycle (conj e) t) :=
    isTwoCocycle_orderTwoCocycle (eq_one_or_eq_conj e) (conj_ne_one e) (conj_mul_self e)
      (smul_levelU_eq_self_of_real e i _ t)
  refine ⟨_, hc, ?_⟩
  have hχt : levelCharacter i a ha t = -1 := by
    rw [← hζa]
    change ∏ x : i.Quot, (levelRDelta i (QuotientGroup.mk 1) ζ hζ).val x ^ a = ζ ^ a
    classical
    rw [Finset.prod_eq_single (QuotientGroup.mk 1)]
    · rw [levelRDelta_apply]
      simp
    · intro x _ hx
      rw [levelRDelta_apply, ite_eq_right hx, one_pow]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hf := hc.map (levelCharacter i a ha) (levelCharacter_smul i a ha)
  rw [hasInvariant_iff inv hf]
  refine hhalf _ fun h0 => not_isTwoCoboundary_of_orderTwoValue_eq_neg_one e hf ?_
    ((isTwoCoboundary_iff _ hf).2 h0)
  rw [map_orderTwoCocycle, orderTwoValue_orderTwoCocycle (conj_ne_one e), hχt]

/-- An element of `ℚ/ℤ` of order two is the class of `1/2`. -/
theorem eq_rationalClass_half_of_two_nsmul {q : RationalModIntegers} (hq : 2 • q = 0)
    (hq0 : q ≠ 0) : q = rationalClass (1 / 2) := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective q
  have h2 : ((2 • r : ℚ) : RationalModIntegers) = 0 := by
    rw [QuotientAddGroup.mk_nsmul]
    exact hq
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_zero_iff _).1 h2)
  rw [zsmul_eq_mul, mul_one, nsmul_eq_mul, Nat.cast_ofNat] at hk
  change (r : RationalModIntegers) = ((1 / 2 : ℚ) : RationalModIntegers)
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
  · exfalso
    apply hq0
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
    refine ⟨m, ?_⟩
    rw [zsmul_eq_mul, mul_one]
    push_cast at hk
    linarith
  · refine ⟨-m, ?_⟩
    rw [zsmul_eq_mul, mul_one]
    push_cast at hk ⊢
    linarith

/-- **The archimedean case of `LevelSecondCohomologyStatement`**, for a local invariant `inv`
whose nonzero values are `1/2`: for `F ≅ ℝ` or `F ≅ ℂ` both conjuncts of the statement hold at
every level `(E/F, n)`. -/
theorem levelSecondCohomology_of_archimedean (hF : Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))
    {inv : cohomology (unitsModule F K) 2 → RationalModIntegers} (hinv : IsLocalInvariant F K inv)
    (hhalf : ∀ y, y ≠ 0 → inv y = rationalClass (1 / 2)) (i : Level F K) :
    (∀ c : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → LevelU i, IsTwoCocycle c →
        (IsTwoCoboundary c ↔
          ∀ (a : ℕ) (ha : (i.order : ℕ) ∣ a * (i.subgroup : Subgroup (K ≃ₐ[F] K)).index),
            HasInvariant inv (fun σ τ => levelCharacter i a ha (c σ τ)) 0)) ∧
      ∀ q : RationalModIntegers,
        Nat.gcd i.order (i.subgroup : Subgroup (K ≃ₐ[F] K)).index • q = 0 →
        ∃ c : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → LevelU i, IsTwoCocycle c ∧
          ∃ ha : (i.order : ℕ) ∣ (i.order / Nat.gcd i.order
              (i.subgroup : Subgroup (K ≃ₐ[F] K)).index) *
              (i.subgroup : Subgroup (K ≃ₐ[F] K)).index,
            HasInvariant inv (fun σ τ => levelCharacter i _ ha (c σ τ)) q := by
  have : CharZero K := charZero_of_archimedean hF
  have : IsSepClosed K := IsSepClosure.sep_closed F
  refine ⟨fun c hc => ⟨fun hcb a ha => hasInvariant_zero_of_isTwoCoboundary hinv
      (hc.map _ (levelCharacter_smul i a ha)) (hcb.map _ (levelCharacter_smul i a ha)),
    fun h => (isTwoCoboundary_iff_forall_hasInvariant_of_archimedean hF hinv hc).2
      fun χ hχ => ?_⟩, fun q hq => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := exists_eq_levelCharacter i χ fun σ x => (hχ σ x).trans (Units.ext rfl)
    exact h a ha
  have hdvd : (i.order : ℕ) ∣ (i.order / Nat.gcd i.order
      (i.subgroup : Subgroup (K ≃ₐ[F] K)).index) * (i.subgroup : Subgroup (K ≃ₐ[F] K)).index := by
    obtain ⟨k, hk⟩ := Nat.gcd_dvd_right (i.order : ℕ) (i.subgroup : Subgroup (K ≃ₐ[F] K)).index
    refine ⟨k, ?_⟩
    calc (i.order / Nat.gcd i.order (i.subgroup : Subgroup (K ≃ₐ[F] K)).index) *
          (i.subgroup : Subgroup (K ≃ₐ[F] K)).index =
        (i.order / Nat.gcd i.order (i.subgroup : Subgroup (K ≃ₐ[F] K)).index) *
          (Nat.gcd i.order (i.subgroup : Subgroup (K ≃ₐ[F] K)).index * k) := by rw [← hk]
      _ = i.order * k := by rw [← mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
  by_cases hq0 : q = 0
  · subst hq0
    refine ⟨fun _ _ => 1, ⟨IsLocallyConstant.const 1, fun _ _ _ => by simp⟩, hdvd, ?_⟩
    simp only [map_one]
    exact hasInvariant_one hinv
  rcases hF with hF | hF
  · obtain ⟨e⟩ := hF
    have hd : Nat.gcd i.order (i.subgroup : Subgroup (K ≃ₐ[F] K)).index ∣ 2 :=
      (Nat.gcd_dvd_right _ _).trans
        (card_eq_two_of_real (K := K) e ▸ (i.subgroup : Subgroup (K ≃ₐ[F] K)).index_dvd_card)
    have hd2 : Nat.gcd i.order (i.subgroup : Subgroup (K ≃ₐ[F] K)).index = 2 := by
      rcases (Nat.dvd_prime Nat.prime_two).1 hd with h1 | h2
      · rw [h1, one_smul] at hq
        exact absurd hq hq0
      · exact h2
    have hn2 : 2 ∣ (i.order : ℕ) := hd2 ▸ Nat.gcd_dvd_left _ _
    rw [hd2] at hq
    have : NeZero ((i.order : ℕ) : K) := ⟨Nat.cast_ne_zero.2 i.order.ne_zero⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K (i.order : ℕ)
    have hζ0 : ζ ≠ 0 := hζ.ne_zero i.order.ne_zero
    have hhalfdvd : (i.order : ℕ) / 2 ∣ (i.order : ℕ) := Nat.div_dvd_of_dvd hn2
    have hhalf0 : (i.order : ℕ) / 2 ≠ 0 := by
      have := i.order.pos
      omega
    have hζ2 := hζ.pow_of_dvd hhalf0 hhalfdvd
    rw [Nat.div_div_self hn2 i.order.ne_zero] at hζ2
    obtain ⟨c, hc, hinvc⟩ := exists_hasInvariant_half_of_real e hhalf i _ hdvd
      (Units.mk0 ζ hζ0) (Units.ext (by simp [hζ.pow_eq_one]))
      (Units.ext (by rw [hd2]; simp [hζ2.eq_neg_one_of_two_right]))
    exact ⟨c, hc, hdvd, eq_rationalClass_half_of_two_nsmul hq hq0 ▸ hinvc⟩
  · obtain ⟨e⟩ := hF
    exfalso
    apply hq0
    have hidx : (i.subgroup : Subgroup (K ≃ₐ[F] K)).index = 1 :=
      Subgroup.index_eq_one.2 (eq_top_iff.2 fun σ _ => by
        rw [eq_one_of_complex e σ]
        exact one_mem _)
    rw [hidx, Nat.gcd_one_right, one_smul] at hq
    exact hq

/-- **The archimedean case of `LevelSecondCohomologyStatement`**: for `F ≅ ℝ` or `F ≅ ℂ` and the
archimedean local invariant (nonzero classes have invariant `1/2`), both conjuncts of the
statement hold at every level `(E/F, n)`. -/
theorem levelSecondCohomology_archimedean (hF : Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))
    (i : Level F K) :
    (∀ c : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → LevelU i, IsTwoCocycle c →
        (IsTwoCoboundary c ↔
          ∀ (a : ℕ) (ha : (i.order : ℕ) ∣ a * (i.subgroup : Subgroup (K ≃ₐ[F] K)).index),
            HasInvariant (fun y => by classical exact if y = 0 then 0 else rationalClass (1 / 2))
              (fun σ τ => levelCharacter i a ha (c σ τ)) 0)) ∧
      ∀ q : RationalModIntegers,
        Nat.gcd i.order (i.subgroup : Subgroup (K ≃ₐ[F] K)).index • q = 0 →
        ∃ c : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → LevelU i, IsTwoCocycle c ∧
          ∃ ha : (i.order : ℕ) ∣ (i.order / Nat.gcd i.order
              (i.subgroup : Subgroup (K ≃ₐ[F] K)).index) *
              (i.subgroup : Subgroup (K ≃ₐ[F] K)).index,
            HasInvariant (fun y => by classical exact if y = 0 then 0 else rationalClass (1 / 2))
              (fun σ τ => levelCharacter i _ ha (c σ τ)) q :=
  levelSecondCohomology_of_archimedean hF (IsLocalInvariant.archimedean hF)
    (fun _ hy => by simp [hy]) i

end Archimedean

end Langlands.Endoscopy.Rigid
