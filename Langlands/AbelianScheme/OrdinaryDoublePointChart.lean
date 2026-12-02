import Langlands.AbelianScheme.NodeCompletionBaseChange
import Langlands.RingTheory.NodeChart

/-! # Obtaining node charts from the completed local ring -/

noncomputable section

namespace Langlands.AbelianScheme

open IsLocalRing Langlands.RingTheory

variable (k : Type*) [Field k]

local notation "P" => MvPolynomial (Fin 2) k
local notation "H" => (Ideal.span {(MvPolynomial.X 0 * MvPolynomial.X 1 : P)})
local notation "P₀" => NodePolynomialRing k
local notation "J" => nodePolynomialIdeal k
local notation "u₀" => Ideal.Quotient.mk H (MvPolynomial.X 0)
local notation "v₀" => Ideal.Quotient.mk H (MvPolynomial.X 1)

private lemma nodePolynomial_span : J = Ideal.span {u₀, v₀} := by
  rw [nodePolynomialIdeal, MvPolynomial.idealOfVars, Ideal.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    fin_cases i <;> simp
  · rintro (rfl | rfl)
    · exact ⟨_, ⟨0, rfl⟩, rfl⟩
    · exact ⟨_, ⟨1, rfl⟩, rfl⟩

private lemma nodePolynomial_mul : u₀ * v₀ = 0 := by
  rw [← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

private lemma nodePolynomial_sq_le : J ^ 2 ≤ Ideal.span {u₀ + v₀} * J := by
  have huv := nodePolynomial_mul k
  have hvu : v₀ * u₀ = 0 := (mul_comm _ _).trans huv
  rw [pow_two, nodePolynomial_span, Ideal.span_insert, Ideal.sup_mul, Ideal.mul_sup,
    Ideal.mul_sup, Ideal.mul_sup]
  simp only [Ideal.span_singleton_mul_span_singleton, huv, hvu, Ideal.span_singleton_zero,
    sup_bot_eq, bot_sup_eq, add_mul, add_zero, zero_add, le_rfl]

private lemma nodePolynomial_indep (α β : P₀) (h : α * u₀ + β * v₀ ∈ J ^ 2) : α ∈ J ∧ β ∈ J := by
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective α
  obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective β
  let I := MvPolynomial.idealOfVars (Fin 2) k
  have hH : H ≤ I ^ 2 := by
    rw [Ideal.span_le, Set.singleton_subset_iff, pow_two]
    exact Ideal.mul_mem_mul (Ideal.subset_span ⟨0, rfl⟩) (Ideal.subset_span ⟨1, rfl⟩)
  rw [← map_mul, ← map_mul, ← map_add, nodePolynomialIdeal, ← Ideal.map_pow, ← Ideal.mem_comap,
    Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
    Ideal.mk_ker, sup_eq_left.mpr hH] at h
  have hc := (MvPolynomial.mem_pow_idealOfVars_iff' _ _).mp h (Finsupp.single 0 1)
    (by simp [Finsupp.degree_single])
  have hd := (MvPolynomial.mem_pow_idealOfVars_iff' _ _).mp h (Finsupp.single 1 1)
    (by simp [Finsupp.degree_single])
  simp only [AddMonoidAlgebra.coeff_add] at hc hd
  have coeff (i : Fin 2) : ((c * MvPolynomial.X 0).coeff (Finsupp.single i 1)) +
      ((d * MvPolynomial.X 1).coeff (Finsupp.single i 1)) = 0 := by
    fin_cases i
    · exact hc
    · exact hd
  have hc' : c.coeff 0 = 0 := by simpa [MvPolynomial.coeff_mul_X'] using coeff 0
  have hd' : d.coeff 0 = 0 := by simpa [MvPolynomial.coeff_mul_X'] using coeff 1
  have mem (f : P) (hf : f.coeff 0 = 0) : f ∈ I := by
    rw [show I = MvPolynomial.idealOfVars (Fin 2) k from rfl, idealOfVars_eq_ker,
      RingHom.mem_ker, MvPolynomial.constantCoeff_eq]
    exact hf
  exact ⟨Ideal.mem_map_of_mem _ (mem c hc'), Ideal.mem_map_of_mem _ (mem d hd')⟩

section LocalRing

variable {A : Type*} [CommRing A] [Algebra k A] [IsLocalRing A] [IsNoetherianRing A]

local notation "𝔪" => maximalIdeal A

/-- The split-node completion gives compatible isomorphisms of the quotients of the local
ring with those of the polynomial node at its origin. -/
def nodeQuotientPowEquivOfCompletion (e : AdicCompletion 𝔪 A ≃ₐ[k] NodeRing k) :
    QuotientPowEquiv k 𝔪 J :=
  (QuotientPowEquiv.ofAdicCompletion (R := k) A).trans
    ((QuotientPowEquiv.ofAlgEquivOfMapEq e _ _ (map_maximalIdeal_algEquiv e)).trans
      (nodeMaximalQuotientPowEquiv k).symm)

private theorem exists_nodeChart_of_quotientPowEquiv {D : Type*} [CommRing D] [Algebra k D]
    {M : Ideal D} (Φ : QuotientPowEquiv k 𝔪 M) {u v : D}
    (hM : M = Ideal.span {u, v}) (huv : u * v = 0)
    (hMsq : M ^ 2 ≤ Ideal.span {u + v} * M)
    (hMindep : ∀ α β : D, α * u + β * v ∈ M ^ 2 → α ∈ M ∧ β ∈ M) :
    ∃ a b, IsNodeChart 𝔪 a b := by
  let q := Ideal.Quotient.mk (M ^ 3)
  let r : A →+* D ⧸ M ^ 3 := (Φ.equiv 3).toRingHom.comp (Ideal.Quotient.mk (𝔪 ^ 3))
  have hr : Function.Surjective r := (Φ.equiv 3).surjective.comp Ideal.Quotient.mk_surjective
  have hk : RingHom.ker r = 𝔪 ^ 3 := by
    ext x
    rw [RingHom.mem_ker, ← Ideal.Quotient.eq_zero_iff_mem, ← (Φ.equiv 3).injective.eq_iff,
      map_zero]
    rfl
  have hmem {n : ℕ} (hn : n ≤ 3) {x : A} {y : D} (hxy : r x = q y) :
      x ∈ 𝔪 ^ n ↔ y ∈ M ^ n := by
    have he := Φ.compat hn (Ideal.Quotient.mk (𝔪 ^ 3) x)
    change Ideal.Quotient.factor (Ideal.pow_le_pow_right hn) (r x) = _ at he
    rw [hxy, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk] at he
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem,
      ← (Φ.equiv n).injective.eq_iff, map_zero, ← he]
  have hmap (n : ℕ) (hn : n ≤ 3) : (𝔪 ^ n).map r = (M ^ n).map q := by
    ext w
    rw [Ideal.mem_map_iff_of_surjective r hr,
      Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (I := M ^ 3) (r x)
      exact ⟨y, (hmem hn hy.symm).mp hx, hy⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, hx⟩ := hr (q y)
      exact ⟨x, (hmem hn hx).mpr hy, hx⟩
  have hm : (𝔪).map r = (M).map q := by simpa using hmap 1 (by decide)
  obtain ⟨a, ha⟩ := hr (q u)
  obtain ⟨b, hb⟩ := hr (q v)
  have hspan : (Ideal.span {a, b}).map r = (𝔪).map r := by
    rw [hm, congrArg (Ideal.map q) hM, Ideal.map_span, Ideal.map_span,
      Set.image_pair, Set.image_pair, ha, hb]
  have hab : a * b ∈ 𝔪 ^ 3 := by
    rw [← hk, RingHom.mem_ker, map_mul, ha, hb, ← map_mul, huv, map_zero]
  have hNak {I N : Ideal A} (hIN : I ≤ N ⊔ 𝔪 * I) : I ≤ N := by
    apply Submodule.le_of_le_smul_of_le_jacobson_bot I.fg_of_isNoetherianRing
      (I := 𝔪) (by rw [jacobson_eq_maximalIdeal _ bot_ne_top])
    exact hIN
  have hle {I N : Ideal A} (hl : I.map r ≤ N.map r) : I ≤ N ⊔ 𝔪 ^ 3 := by
    rw [Ideal.map_le_iff_le_comap, Ideal.comap_map_of_surjective _ hr,
      ← RingHom.ker_eq_comap_bot, hk] at hl
    exact hl
  have hgen : 𝔪 = Ideal.span {a, b} := by
    apply le_antisymm
    · apply hNak
      refine (hle hspan.ge).trans (sup_le_sup_left ?_ _)
      rw [← pow_two]
      exact Ideal.pow_le_pow_right (by decide : 2 ≤ 3)
    · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      have hu : u ∈ M := by rw [hM]; exact Ideal.subset_span (by simp)
      have hv : v ∈ M := by rw [hM]; exact Ideal.subset_span (by simp)
      exact ⟨by simpa using (hmem (n := 1) (by decide) ha).mpr (by simpa using hu),
        by simpa using (hmem (n := 1) (by decide) hb).mpr (by simpa using hv)⟩
  have hs₂ : 𝔪 ^ 2 ≤ Ideal.span {a + b} * 𝔪 := by
    apply hNak
    rw [← pow_succ']
    apply hle
    have hs : (Ideal.span {a + b}).map r = (Ideal.span {u + v}).map q := by
      rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton,
        map_add r, map_add q, ha, hb]
    rw [Ideal.map_mul r, hs, hmap 2 (by decide), hm, ← Ideal.map_mul q]
    exact Ideal.map_mono hMsq
  have hs₂' : Ideal.span {a + b} * 𝔪 = 𝔪 ^ 2 := by
    refine le_antisymm ?_ hs₂
    rw [pow_two]
    refine Ideal.mul_mono ?_ le_rfl
    rw [Ideal.span_singleton_le_iff_mem]
    rw [hgen]
    exact Ideal.add_mem _ (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
  refine ⟨a, b, maximalIdeal.isMaximal A, hgen, hs₂, ?_, ?_⟩
  · have hEq : 𝔪 ^ 3 = Ideal.span {(a + b) ^ 2} * 𝔪 := by
      calc 𝔪 ^ 3 = 𝔪 * 𝔪 ^ 2 := pow_succ' _ _
        _ = 𝔪 * (Ideal.span {a + b} * 𝔪) := by rw [hs₂']
        _ = Ideal.span {a + b} * 𝔪 ^ 2 := by rw [mul_left_comm, pow_two]
        _ = Ideal.span {(a + b) ^ 2} * 𝔪 := by
          rw [← hs₂', ← mul_assoc, Ideal.span_singleton_mul_span_singleton, pow_two]
    rwa [← hEq]
  · intro α β hαβ
    obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (I := M ^ 3) (r α)
    obtain ⟨d, hd⟩ := Ideal.Quotient.mk_surjective (I := M ^ 3) (r β)
    have he : r (α * a + β * b) = q (c * u + d * v) := by
      rw [map_add r, map_add q, map_mul r, map_mul r, map_mul q, map_mul q, ha, hb, hc, hd]
    obtain ⟨hc', hd'⟩ := hMindep c d ((hmem (n := 2) (by decide) he).mp hαβ)
    exact ⟨by simpa using (hmem (n := 1) (by decide) hc.symm).mpr (by simpa using hc'),
      by simpa using (hmem (n := 1) (by decide) hd.symm).mpr (by simpa using hd')⟩

/-- The completed local ring hypothesis produces two generators satisfying the node chart
relations. Only the quotients through the third power of the maximal ideal are used. -/
theorem exists_nodeChart_of_completion (e : AdicCompletion 𝔪 A ≃ₐ[k] NodeRing k) :
    ∃ a b, IsNodeChart 𝔪 a b :=
  exists_nodeChart_of_quotientPowEquiv k (nodeQuotientPowEquivOfCompletion k e)
    (nodePolynomial_span k) (nodePolynomial_mul k) (nodePolynomial_sq_le k)
    (nodePolynomial_indep k)

/-- The residue field of a local ring with split-node completion is the coefficient field. -/
def residueFieldEquivOfNodeCompletion (e : AdicCompletion 𝔪 A ≃ₐ[k] NodeRing k) :
    IsLocalRing.ResidueField A ≃ₐ[k] k := by
  let f : P →ₐ[k] k := MvPolynomial.aeval (fun _ ↦ 0)
  have hker : RingHom.ker f = MvPolynomial.idealOfVars (Fin 2) k := by
    rw [idealOfVars_eq_ker]
    ext z
    simp only [RingHom.mem_ker, f, MvPolynomial.aeval_zero', Algebra.algebraMap_self,
      RingHom.id_apply]
  have hH : H ≤ RingHom.ker f := by
    rw [hker, Ideal.span_le, Set.singleton_subset_iff]
    exact node_mem_idealOfVars k
  let g : P₀ →ₐ[k] k := Ideal.Quotient.liftₐ H f hH
  have hg : RingHom.ker g = J := by
    ext x
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [RingHom.mem_ker]
    change f z = 0 ↔ Ideal.Quotient.mk H z ∈ J
    rw [← RingHom.mem_ker, hker, nodePolynomialIdeal, ← Ideal.mem_comap,
      Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker, sup_eq_left.mpr (hker ▸ hH)]
  exact (Ideal.quotientEquivAlgOfEq k (pow_one 𝔪).symm).trans
    (((nodeQuotientPowEquivOfCompletion k e).equiv 1).trans
      ((Ideal.quotientEquivAlgOfEq k ((pow_one J).trans hg.symm)).trans
        (Ideal.quotientKerAlgEquivOfSurjective (f := g) fun x ↦ ⟨algebraMap k P₀ x, g.commutes x⟩)))

end LocalRing

end Langlands.AbelianScheme

namespace Langlands.RingTheory

open IsLocalRing

variable {B : Type*} [CommRing B]

/-- An inclusion of finitely generated ideals after localization can be cleared by one
common denominator. -/
theorem exists_span_singleton_mul_le_of_localization {M : Submonoid B}
    (S : Type*) [CommRing S] [Algebra B S] [IsLocalization M S] {I J : Ideal B}
    (hI : I.FG) (h : I.map (algebraMap B S) ≤ J.map (algebraMap B S)) :
    ∃ d : M, Ideal.span {(d : B)} * I ≤ J := by
  classical
  obtain ⟨s, hs⟩ := hI
  have clear (t : Finset B) (ht : ∀ x ∈ t, ∃ d : M, (d : B) * x ∈ J) :
      ∃ d : M, ∀ x ∈ t, (d : B) * x ∈ J := by
    induction t using Finset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | @insert x t hxt ih =>
      obtain ⟨c, hc⟩ := ht x (Finset.mem_insert_self _ _)
      obtain ⟨d, hd⟩ := ih fun y hy ↦ ht y (Finset.mem_insert_of_mem hy)
      refine ⟨c * d, ?_⟩
      intro y hy
      rw [Finset.mem_insert] at hy
      change (c : B) * d * y ∈ J
      rcases hy with rfl | hy
      · rw [mul_comm (c : B), mul_assoc]
        exact J.mul_mem_left _ hc
      · rw [mul_assoc]
        exact J.mul_mem_left _ (hd y hy)
  obtain ⟨d, hd⟩ := clear s (fun x hx ↦ by
    have hxI : x ∈ I := hs ▸ Submodule.subset_span (R := B) hx
    obtain ⟨g, hg, hgj⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff M S J x).mp
      (h (Ideal.mem_map_of_mem _ hxI))
    exact ⟨⟨g, hg⟩, hgj⟩)
  refine ⟨d, ?_⟩
  rw [Ideal.span_singleton_mul_le_iff]
  change (I : Submodule B B) ≤ Submodule.comap (LinearMap.mul B B (d : B)) J
  rw [← hs, Submodule.span_le]
  exact hd

/-- If a common denominator for an ideal inclusion becomes a unit, the inclusion holds in
the target ring. -/
private theorem map_le_of_span_singleton_mul_le {S : Type*} [CommRing S] (f : B →+* S)
    {d : B} (hd : IsUnit (f d)) {I J : Ideal B} (h : Ideal.span {d} * I ≤ J) :
    I.map f ≤ J.map f := by
  have he := Ideal.map_mono (f := f) h
  rwa [Ideal.map_mul, Ideal.map_span, Set.image_singleton,
    Ideal.span_singleton_eq_top.mpr hd, Ideal.top_mul] at he

namespace IsNodeChart

variable {I : Ideal B} {a b : B}

/-- Scaling both generators by a unit preserves the node chart relations. -/
theorem unit_mul (h : IsNodeChart I a b) {d : B} (hd : IsUnit d) :
    IsNodeChart I (d * a) (d * b) := by
  refine ⟨h.isMaximal, ?_, ?_, ?_, ?_⟩
  · rw [Ideal.span_insert, Ideal.span_singleton_mul_left_unit hd,
      Ideal.span_singleton_mul_left_unit hd, ← Ideal.span_insert]
    exact h.span_eq
  · rw [← mul_add, Ideal.span_singleton_mul_left_unit hd]
    exact h.sq_le
  · rw [← mul_add, mul_pow, Ideal.span_singleton_mul_left_unit (hd.pow 2)]
    have he : (d * a) * (d * b) = d ^ 2 * (a * b) := by ring
    rw [he]
    exact (Ideal.unit_mul_mem_iff_mem _ (hd.pow 2)).mpr h.mul_mem
  · intro α β hαβ
    apply h.indep
    apply (Ideal.unit_mul_mem_iff_mem _ hd).mp
    rwa [mul_add, mul_left_comm d α, mul_left_comm d β]

/-- The maximal ideal of a local ring with a node chart needs more than one generator. -/
theorem not_isPrincipal (h : IsNodeChart I a b) : ¬ I.IsPrincipal := by
  rintro ⟨z, hz⟩
  obtain ⟨α, ha⟩ := Ideal.mem_span_singleton'.mp (hz ▸ h.a_mem)
  obtain ⟨β, hb⟩ := Ideal.mem_span_singleton'.mp (hz ▸ h.b_mem)
  have he : β * a + (-α) * b = 0 := by rw [← ha, ← hb]; ring
  have hα := (h.indep β (-α) (by rw [he]; exact (I ^ 2).zero_mem)).2
  apply h.a_notMem_sq
  rw [← ha, pow_two]
  exact Ideal.mul_mem_mul (neg_mem_iff.mp hα) (hz.symm ▸ Ideal.mem_span_singleton_self z)

/-- A node chart in a local ring at a maximal ideal spreads to a principal open neighbourhood.
The two coordinates on that neighbourhood are the images of two elements of the original ring. -/
theorem exists_away_nodeChart [IsNoetherianRing B] (𝔪 : Ideal B) [𝔪.IsMaximal]
    (A : Type*) [CommRing A] [Algebra B A] [IsLocalization.AtPrime A 𝔪] [IsLocalRing A]
    {a' b' : A} (h : IsNodeChart (maximalIdeal A) a' b') :
    ∃ g ∉ 𝔪, ∃ a b : B, ∀ (T : Type*) [CommRing T] [Algebra B T] [IsLocalization.Away g T],
      IsNodeChart (𝔪.map (algebraMap B T)) (algebraMap B T a) (algebraMap B T b) := by
  let f := algebraMap B A
  obtain ⟨a, b, d, ha, hb⟩ := IsLocalization.surj₂ 𝔪.primeCompl A a' b'
  have hunit := IsLocalization.map_units A d
  have ha' : f d * a' = f a := (mul_comm _ _).trans ha
  have hb' : f d * b' = f b := (mul_comm _ _).trans hb
  have h' : IsNodeChart (maximalIdeal A) (f a) (f b) := ha' ▸ hb' ▸ h.unit_mul hunit
  have hm := IsLocalization.AtPrime.map_eq_maximalIdeal 𝔪 A
  have hab : Ideal.span {a, b} ≤ 𝔪 := by
    rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨(IsLocalization.AtPrime.to_map_mem_maximal_iff A 𝔪 _).mp h'.a_mem,
      (IsLocalization.AtPrime.to_map_mem_maximal_iff A 𝔪 _).mp h'.b_mem⟩
  obtain ⟨g₁, hg₁⟩ := exists_span_singleton_mul_le_of_localization (M := 𝔪.primeCompl)
    A 𝔪.fg_of_isNoetherianRing
    (J := Ideal.span {a, b}) (by
      rw [hm, h'.span_eq, Ideal.map_span, Set.image_pair])
  obtain ⟨g₂, hg₂⟩ := exists_span_singleton_mul_le_of_localization (M := 𝔪.primeCompl)
    A (𝔪 ^ 2).fg_of_isNoetherianRing
    (J := Ideal.span {a + b} * 𝔪) (by
      rw [Ideal.map_pow, Ideal.map_mul, Ideal.map_span, Set.image_singleton, map_add, hm]
      exact h'.sq_le)
  obtain ⟨g₃, hg₃⟩ := exists_span_singleton_mul_le_of_localization (M := 𝔪.primeCompl) A
    (Ideal.span {a * b}).fg_of_isNoetherianRing
    (J := Ideal.span {(a + b) ^ 2} * 𝔪) (by
      rw [Ideal.map_mul, Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton,
        map_mul, map_pow, map_add, Ideal.span_singleton_le_iff_mem, hm]
      exact h'.mul_mem)
  let g : 𝔪.primeCompl := g₁ * g₂ * g₃
  refine ⟨g, g.2, a, b, ?_⟩
  intro T _ _ _
  let i := algebraMap B T
  have u₁ : IsUnit (i g₁) := IsLocalization.Away.isUnit_of_dvd (S := T) (x := (g : B))
    (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have u₂ : IsUnit (i g₂) := IsLocalization.Away.isUnit_of_dvd (S := T) (x := (g : B))
    (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have u₃ : IsUnit (i g₃) := IsLocalization.Away.isUnit_of_dvd (S := T) (x := (g : B))
    (dvd_mul_left _ _)
  have hm' : (𝔪.map i).IsMaximal := IsLocalization.isMaximal_of_isMaximal_disjoint
    (Submonoid.powers (g : B)) T 𝔪 ((𝔪.disjoint_powers_iff_notMem_of_isPrime _).mpr g.2)
  have eqSpan : 𝔪.map i = (Ideal.span {a, b}).map i :=
    le_antisymm (map_le_of_span_singleton_mul_le i u₁ hg₁) (Ideal.map_mono hab)
  refine ⟨hm', ?_, ?_, ?_, ?_⟩
  · rwa [Ideal.map_span, Set.image_pair] at eqSpan
  · have hs := map_le_of_span_singleton_mul_le i u₂ hg₂
    rwa [Ideal.map_mul, Ideal.map_pow, Ideal.map_span, Set.image_singleton, map_add] at hs
  · have hp := map_le_of_span_singleton_mul_le i u₃ hg₃
    rwa [Ideal.map_mul, Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton,
      map_mul, map_pow, map_add, Ideal.span_singleton_le_iff_mem] at hp
  · let j : T →+* A := IsLocalization.Away.lift (S := T) (g : B) (IsLocalization.map_units A g)
    have hj : j.comp i = f := IsLocalization.Away.lift_comp _ _
    have hj' (x : B) : j (i x) = f x := DFunLike.congr_fun hj x
    intro α β hαβ
    have hmap := Ideal.mem_map_of_mem j hαβ
    rw [Ideal.map_pow, Ideal.map_map, hj, hm, map_add, map_mul, map_mul, hj', hj'] at hmap
    obtain ⟨hα, hβ⟩ := h'.indep _ _ hmap
    have hcomap : (maximalIdeal A).comap j = 𝔪.map i := by
      refine (hm'.eq_of_le (Ideal.comap_ne_top _ (maximalIdeal.isMaximal A).ne_top) ?_).symm
      rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, hj, hm]
    exact ⟨hcomap ▸ hα, hcomap ▸ hβ⟩

end IsNodeChart

end Langlands.RingTheory
