import Langlands.BaseChange.Unitary.PrincipalSeriesInertBlock

/-!
# The adjacent transpositions of a fixed factor away from the middle

Let `w = w̄` be a fixed index of the similitude group and `p, q = p + 1` adjacent coordinates
with `q < q̄`. The permutation family that is `(p q)(q̄ p̄)` at `w` and the identity elsewhere
gives a Weyl representative `s`, and `s = Φ(w₀)` for the homomorphism
`Φ : GL₂(B_w) → G` of `PrincipalSeriesInertBlock` and the Weyl element `w₀` of `GL₂`.

The intertwining radical `U_s` is the image of the root group: `a ↦ Φ(u(a))` is a
homeomorphism `B_w ≃ₜ U_s` (`inertParam`) whose inverse is the entry `(p, q)` of the
`w`-component; an element `u` of `N` with vanishing entry `(p, q)` also has vanishing entry
`(q̄, p̄)`, because its `w`-component is fixed by the twist. With the coroot
`x ↦ Φ(diag(x, x⁻¹))` (`inertCoroot`) this supplies the data of the rank-one reduction
`hasSphericalIntegral_coroot`, and for `z = χ(Φ(diag(ϖ, ϖ⁻¹)))` with `|z| < 1` the spherical
intertwining integral along `s` is `(1 - q_w⁻¹ z) / (1 - z) · φ_{K,χ}`, where `q_w` is the
residue cardinality of `B_w` (`principalSeriesBorel_hasSphericalIntegral_inertStep`). This is
the factor `c_α(χ)` of Casselman, *The unramified principal series of p-adic groups I*,
Compositio Math. 40 (1980), §3, for a root of the quasi-split unitary group whose root group
is the additive group of the quadratic extension `B_w`.
-/

set_option autoImplicit false

open Matrix ValuativeRel

namespace Langlands.BaseChange.Unitary

noncomputable section

namespace SimilitudeModel

open GeneralLinear Shimura

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

/-- The twist fixes the Weyl element of `GL₂`. -/
theorem revTwist_swapTwo {R : Type*} [CommRing R] (c : R ≃+* R) :
    revTwist c (swapTwo : GL (Fin 2) R) = swapTwo := by
  apply Units.ext
  ext i j
  rw [revTwist_entry, swapTwo_inv, swapTwo_val]
  fin_cases i <;> fin_cases j <;> simp [Fin.rev]

/-- The permutation `(p q)(q̄ p̄)`. -/
abbrev inertSwap (p q : Fin n) : Equiv.Perm (Fin n) := Equiv.swap p q * Equiv.swap q.rev p.rev

theorem inertSwap_mirror {p q : Fin n} (hpq : q.val = p.val + 1) (hq : q < q.rev) (i : Fin n) :
    inertSwap p q i = (inertSwap p q i.rev).rev := by
  rw [Fin.lt_def, Fin.val_rev] at hq
  simp only [inertSwap, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> simp only [Fin.ext_iff, Fin.val_rev] at * <;> omega

theorem inertSwap_apply_p {p q : Fin n} (hpq : q.val = p.val + 1) (hq : q < q.rev) :
    inertSwap p q p = q := by
  rw [Fin.lt_def, Fin.val_rev] at hq
  have h1 : p ≠ q.rev := fun h => by rw [Fin.ext_iff, Fin.val_rev] at h; omega
  have h2 : p ≠ p.rev := fun h => by rw [Fin.ext_iff, Fin.val_rev] at h; omega
  rw [inertSwap, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2,
    Equiv.swap_apply_left]

theorem inertSwap_apply_q {p q : Fin n} (hpq : q.val = p.val + 1) (hq : q < q.rev) :
    inertSwap p q q = p := by
  rw [Fin.lt_def, Fin.val_rev] at hq
  have h1 : q ≠ q.rev := fun h => by rw [Fin.ext_iff, Fin.val_rev] at h; omega
  have h2 : q ≠ p.rev := fun h => by rw [Fin.ext_iff, Fin.val_rev] at h; omega
  rw [inertSwap, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2,
    Equiv.swap_apply_right]

/-- `(p q)(q̄ p̄)` preserves the order of all pairs except `(p, q)` and `(q̄, p̄)`. -/
theorem inertSwap_lt {p q : Fin n} (hpq : q.val = p.val + 1) (hq : q < q.rev) {i j : Fin n}
    (hij : i < j) (h1 : ¬(i = p ∧ j = q)) (h2 : ¬(i = q.rev ∧ j = p.rev)) :
    inertSwap p q i < inertSwap p q j := by
  rw [Fin.lt_def, Fin.val_rev] at hq
  rw [Fin.lt_def] at hij ⊢
  simp only [Fin.ext_iff, Fin.val_rev, not_and] at h1 h2
  simp only [inertSwap, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> simp only [Fin.ext_iff, Fin.val_rev] at * <;> omega

variable [LinearOrder C.unitary.W]

/-- The permutation family: `(p q)(q̄ p̄)` at the fixed index `w`, the identity elsewhere. -/
def inertPerm (w : C.unitary.FixedIndex) (p q : Fin n) : C.unitary.W → Equiv.Perm (Fin n) :=
  fun v => if v = w then inertSwap p q else 1

theorem inertPerm_self (w : C.unitary.FixedIndex) (p q : Fin n) :
    C.inertPerm w p q w = inertSwap p q := by
  simp [inertPerm]

theorem inertPerm_of_ne (w : C.unitary.FixedIndex) (p q : Fin n) {v : C.unitary.W}
    (hv : v ≠ w) : C.inertPerm w p q v = 1 := by
  simp [inertPerm, hv]

theorem isMirrorFamily_inertPerm (w : C.unitary.FixedIndex) {p q : Fin n}
    (hpq : q.val = p.val + 1) (hq : q < q.rev) : C.IsMirrorFamily (C.inertPerm w p q) := by
  intro v i
  by_cases h1 : v = w
  · subst h1
    rw [w.property, inertPerm_self]
    exact inertSwap_mirror hpq hq i
  have h2 : C.unitary.bar v ≠ w := fun h => h1 (by
    rw [← C.unitary.bar_involutive v, h, w.property])
  rw [inertPerm_of_ne _ w p q h1, inertPerm_of_ne _ w p q h2]
  simp

omit [LinearOrder C.unitary.W] in
/-- At a fixed index the component of a twist-fixed element is fixed by the twist of the
factor. -/
theorem toPi_entry_of_twistPi_fixed {g : C.G} (hg : C.twistPi (C.toPi g) = C.toPi g)
    (w : C.unitary.FixedIndex) (i j : Fin n) :
    (C.toPi g w).val i j =
      C.unitary.fixedConj w w.property (((C.toPi g w)⁻¹).val j.rev i.rev) := by
  have key : ∀ (u : C.unitary.W) (e : (w : C.unitary.W) = u),
      RingEquiv.cast (R := C.unitary.B) e (((C.toPi g w)⁻¹).val j.rev i.rev) =
        ((C.toPi g u)⁻¹).val j.rev i.rev := by
    rintro u rfl
    rfl
  rw [C.toPi_entry_of_twistPi hg, ← key _ w.property.symm]
  rfl

section Rep

variable [IsTopologicalRing S] [T2Space S] [NeZero n]
  (w : C.unitary.FixedIndex) {p q : Fin n} (hpq : q.val = p.val + 1) (hq : q < q.rev)

/-- The Weyl representative of `(p q)(q̄ p̄)` at `w`. -/
def inertRep : C.principalSeriesBorel.WeylRepresentative :=
  C.permRepresentative (C.isMirrorFamily_inertPerm w hpq hq)

theorem inertRep_element :
    ((C.inertRep w hpq hq).element : C.G) =
      C.permElement (C.isMirrorFamily_inertPerm w hpq hq) := rfl

/-- The Weyl representative is the image of the Weyl element of `GL₂`. -/
theorem inertEmbedding_swapTwo :
    C.inertEmbedding w hpq hq swapTwo = C.permElement (C.isMirrorFamily_inertPerm w hpq hq) := by
  have hσ := C.isMirrorFamily_inertPerm w hpq hq
  apply C.toPi_injective
  funext v
  rw [C.toPi_permElement hσ]
  change _ = permutation n _ (C.inertPerm w p q v)
  by_cases h1 : v = w
  · subst h1
    rw [toPi_inertEmbedding_self, inertPerm_self, inertBlock_apply, revTwist_swapTwo,
      blockEmbed_swapTwo, blockEmbed_swapTwo, map_mul]
  · rw [C.toPi_inertEmbedding_of_ne w hpq hq _ h1, inertPerm_of_ne _ w p q h1, map_one]

/-- Conjugating the image of `Φ` by the Weyl representative is `Φ` of the conjugate by `w₀`. -/
theorem inertRep_inv_conj (A : GL (Fin 2) (C.unitary.B w)) :
    ((C.inertRep w hpq hq).element : C.G)⁻¹ * C.inertEmbedding w hpq hq A *
      (C.inertRep w hpq hq).element = C.inertEmbedding w hpq hq (swapTwo⁻¹ * A * swapTwo) := by
  rw [inertRep_element, map_mul, map_mul, map_inv, inertEmbedding_swapTwo]

theorem upperRoot_mem_upperUnipotent {R : Type*} [CommRing R] (a : R) :
    upperRoot a ∈ upperUnipotent 2 R := by
  rw [mem_upperUnipotent_iff]
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · rw [upperRoot_val]; fin_cases i <;> fin_cases j <;> simp_all
  · rw [upperRoot_val]; fin_cases i <;> simp

omit [IsTopologicalRing S] [T2Space S] [NeZero n] in
theorem inertEmbedding_upperRoot_mem_N (a : C.unitary.B w) :
    C.inertEmbedding w hpq hq (upperRoot a) ∈ C.N :=
  C.inertEmbedding_mem_N w hpq hq (upperRoot_mem_upperUnipotent a)

/-- `Φ(u(a))` lies in the intertwining radical of the transposition. -/
theorem inertEmbedding_upperRoot_mem_intertwiningRadical (a : C.unitary.B w) :
    C.inertEmbedding w hpq hq (upperRoot a) ∈
      C.principalSeriesBorel.intertwiningRadical (C.inertRep w hpq hq) := by
  rw [PrincipalSeries.BorelData.mem_intertwiningRadical_iff']
  refine ⟨C.inertEmbedding_upperRoot_mem_N w hpq hq a, ?_⟩
  rw [inertRep_inv_conj]
  apply C.inertEmbedding_mem_oppositeRadical w hpq hq
  rw [mem_lowerUnipotent_iff]
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · rw [swapTwo_conj_upperRoot_val]
    fin_cases i <;> fin_cases j <;> simp_all
  · rw [swapTwo_conj_upperRoot_val]
    fin_cases i <;> simp

omit [LinearOrder C.unitary.W] [IsTopologicalRing S] [T2Space S] [NeZero n] in
include hpq in
/-- The coordinate `(p, q)` at `w` is additive on `N`. -/
theorem inertCoordinate_mul {u v : C.G} (hu : u ∈ C.N) (hv : v ∈ C.N) :
    (C.toPi (u * v) w).val p q = (C.toPi u w).val p q + (C.toPi v w).val p q := by
  rw [map_mul, Pi.mul_apply]
  exact upperUnipotent_mul_entry_adjacent (C.toPi_mem_upperUnipotent hu w)
    (C.toPi_mem_upperUnipotent hv w) hpq

/-- An element of `N` has vanishing coordinate `(p, q)` at `w` exactly when its conjugate by
the Weyl representative stays in `N`. -/
theorem inertCoordinate_eq_zero_iff {u : C.G} (hu : u ∈ C.N) :
    (C.toPi u w).val p q = 0 ↔
      ((C.inertRep w hpq hq).element : C.G)⁻¹ * u * (C.inertRep w hpq hq).element ∈ C.N := by
  have hσ := C.isMirrorFamily_inertPerm w hpq hq
  have hU := (mem_upperUnipotent_iff _ _ _).mp (C.toPi_mem_upperUnipotent hu w)
  rw [inertRep_element]
  constructor
  · intro h0
    have h0' : (C.toPi u w).val q.rev p.rev = 0 := by
      rw [C.toPi_entry_of_twistPi_fixed (C.twistPi_toPi_of_mem_N hu) w, Fin.rev_rev, Fin.rev_rev,
        upperUnipotent_inv_entry_adjacent (C.toPi_mem_upperUnipotent hu w) hpq, h0, neg_zero,
        map_zero]
    have hg : C.twistPi (C.toPi ((C.permElement hσ)⁻¹ * u * C.permElement hσ)) =
        C.toPi ((C.permElement hσ)⁻¹ * u * C.permElement hσ) :=
      C.twistPi_toPi_mul (C.twistPi_toPi_mul
        (C.twistPi_toPi_inv (C.twistPi_toPi_permElement hσ)) (C.twistPi_toPi_of_mem_N hu))
        (C.twistPi_toPi_permElement hσ)
    refine C.mem_N_of_components hg (w := (w : C.unitary.W)) ?_ ?_
    · rw [mem_upperUnipotent_iff]
      refine ⟨fun i j hji => ?_, fun i => ?_⟩
      · rw [C.toPi_permElement_conj_entry hσ, inertPerm_self]
        by_cases hpq' : j = p ∧ i = q
        · obtain ⟨rfl, rfl⟩ := hpq'
          rw [inertSwap_apply_q hpq hq, inertSwap_apply_p hpq hq]
          exact h0
        by_cases hpq'' : j = q.rev ∧ i = p.rev
        · obtain ⟨rfl, rfl⟩ := hpq''
          have e1 : inertSwap p q p.rev = q.rev := by
            rw [inertSwap_mirror hpq hq, Fin.rev_rev, inertSwap_apply_p hpq hq]
          have e2 : inertSwap p q q.rev = p.rev := by
            rw [inertSwap_mirror hpq hq, Fin.rev_rev, inertSwap_apply_q hpq hq]
          rw [e1, e2]
          exact h0'
        exact hU.1 _ _ (inertSwap_lt hpq hq hji hpq' hpq'')
      · rw [C.toPi_permElement_conj_entry hσ]
        exact hU.2 _
    · intro v hv _
      have hV := (mem_upperUnipotent_iff _ _ _).mp (C.toPi_mem_upperUnipotent hu v)
      rw [mem_upperUnipotent_iff]
      refine ⟨fun i j hji => ?_, fun i => ?_⟩
      · rw [C.toPi_permElement_conj_entry hσ, inertPerm_of_ne _ w p q hv]
        exact hV.1 i j hji
      · rw [C.toPi_permElement_conj_entry hσ]
        exact hV.2 _
  · intro hN
    have hV := (mem_upperUnipotent_iff _ _ _).mp (C.toPi_mem_upperUnipotent hN w)
    have h := hV.1 q p (lt_of_adjacent hpq)
    rwa [C.toPi_permElement_conj_entry hσ, inertPerm_self, inertSwap_apply_q hpq hq,
      inertSwap_apply_p hpq hq] at h

omit [LinearOrder C.unitary.W] in
theorem continuous_coordinate (v : C.unitary.W) (i j : Fin n) :
    Continuous fun g : C.G => (C.toPi g v).val i j :=
  (Units.continuous_val.comp ((continuous_apply v).comp
    C.isClosedEmbedding_toPi.continuous)).matrix_elem i j

/-- The coroot `x ↦ Φ(diag(x, x⁻¹))`, as a map into the torus. -/
def inertCoroot : (C.unitary.B w)ˣ →* C.principalSeriesBorel.borel.M :=
  ((C.inertEmbedding w hpq hq).comp torusTwo).codRestrict _ fun x =>
    C.inertEmbedding_mem_T w hpq hq (torusTwo_isDiag x)

theorem inertCoroot_coe (x : (C.unitary.B w)ˣ) :
    ((C.inertCoroot w hpq hq x : C.principalSeriesBorel.borel.M) : C.G) =
      C.inertEmbedding w hpq hq (torusTwo x) := rfl

theorem inertCoroot_conj (x : (C.unitary.B w)ˣ) (a : C.unitary.B w) :
    ((C.inertCoroot w hpq hq x : C.principalSeriesBorel.borel.M) : C.G) *
        C.inertEmbedding w hpq hq (upperRoot a) *
        ((C.inertCoroot w hpq hq x : C.principalSeriesBorel.borel.M) : C.G)⁻¹ =
      C.inertEmbedding w hpq hq (upperRoot ((x : C.unitary.B w) ^ 2 * a)) := by
  rw [inertCoroot_coe, ← map_inv (C.inertEmbedding w hpq hq),
    ← map_mul (C.inertEmbedding w hpq hq), ← map_mul (C.inertEmbedding w hpq hq),
    torusTwo_conj_upperRoot]

theorem leviConj_inertCoroot (x : (C.unitary.B w)ˣ) :
    C.principalSeriesBorel.leviConj (C.inertRep w hpq hq).element
      (C.inertCoroot w hpq hq x) = (C.inertCoroot w hpq hq x)⁻¹ := by
  apply Subtype.ext
  rw [PrincipalSeries.BorelData.leviConj_apply, inertCoroot_coe, inertRep_inv_conj,
    swapTwo_inv_conj_torusTwo, map_inv, Subgroup.coe_inv, inertCoroot_coe]

theorem inertCoroot_mem_K (v : (C.unitary.B w)ˣ)
    (hv : FML.ord (C.unitary.B w) (v : C.unitary.B w) = 0) :
    ((C.inertCoroot w hpq hq v : C.principalSeriesBorel.borel.M) : C.G) ∈ C.K.subgroup := by
  have hv1 : (v : C.unitary.B w) ∈ (valuation (C.unitary.B w)).integer :=
    (FML.ord_nonneg_iff_mem_integer _ _).mp hv.ge
  have hv2 : (v : C.unitary.B w)⁻¹ ∈ (valuation (C.unitary.B w)).integer := by
    apply (FML.ord_nonneg_iff_mem_integer _ _).mp
    have h := FML.ord_mul (C.unitary.B w) (v : C.unitary.B w) (v : C.unitary.B w)⁻¹
    rw [mul_inv_cancel₀ v.ne_zero, FML.ord_one, hv, zero_add] at h
    exact h.le
  rw [inertCoroot_coe]
  apply C.inertEmbedding_mem_K w hpq hq
  rw [mem_integralMatrices_iff]
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · rw [torusTwo_val]
    fin_cases i <;> fin_cases j <;> simp [hv1, hv2]
  · rw [← map_inv, torusTwo_val, inv_inv]
    fin_cases i <;> fin_cases j <;> simp [hv1, hv2]

theorem inertEmbedding_upperRoot_mem_K_iff (a : C.unitary.B w) :
    C.inertEmbedding w hpq hq (upperRoot a) ∈ C.K.subgroup ↔
      a ∈ (valuation (C.unitary.B w)).integer := by
  constructor
  · intro h
    have h1 := (C.mem_K_iff_integralMatrices _).mp h w
    rw [mem_integralMatrices_iff] at h1
    have h2 := h1.1 p q
    rwa [inertCoordinate_inertEmbedding, upperRoot_val] at h2
  · intro ha
    apply C.inertEmbedding_mem_K w hpq hq
    rw [mem_integralMatrices_iff]
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · rw [upperRoot_val]
      fin_cases i <;> fin_cases j <;> simp [ha]
    · rw [upperRoot_inv_val]
      fin_cases i <;> fin_cases j <;> simp [ha]

/-- The rank-one Iwasawa decomposition of `s⁻¹ Φ(u(a))` for `a` of negative order. -/
theorem inertRep_inv_mul_inertEmbedding (a : C.unitary.B w) (ha : a ≠ 0)
    (hord : FML.ord (C.unitary.B w) a < 0) :
    ∃ u ∈ C.N, ∃ k ∈ C.K.subgroup,
      ((C.inertRep w hpq hq).element : C.G)⁻¹ * C.inertEmbedding w hpq hq (upperRoot a) =
        u * ((C.inertCoroot w hpq hq (Units.mk0 a ha)⁻¹ : C.principalSeriesBorel.borel.M) :
          C.G) * k := by
  have hinv : a⁻¹ ∈ (valuation (C.unitary.B w)).integer := by
    apply (FML.ord_nonneg_iff_mem_integer _ _).mp
    have h := FML.ord_mul (C.unitary.B w) a a⁻¹
    rw [mul_inv_cancel₀ ha, FML.ord_one] at h
    by_contra hlt
    have hlt' : FML.ord (C.unitary.B w) a⁻¹ < 0 := lt_of_not_ge hlt
    have : FML.ord (C.unitary.B w) a + FML.ord (C.unitary.B w) a⁻¹ < 0 := by
      have hne : FML.ord (C.unitary.B w) a ≠ ⊤ := (FML.ord_ne_top_iff _).mpr ha
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne
      have hne' : FML.ord (C.unitary.B w) a⁻¹ ≠ ⊤ := (FML.ord_ne_top_iff _).mpr (inv_ne_zero ha)
      obtain ⟨m', hm'⟩ := WithTop.ne_top_iff_exists.mp hne'
      have h1 : m < 0 := by rw [← hm] at hord; exact_mod_cast hord
      have h2 : m' < 0 := by rw [← hm'] at hlt'; exact_mod_cast hlt'
      rw [← hm, ← hm', ← WithTop.coe_add]
      exact_mod_cast (show m + m' < 0 by omega)
    rw [← h] at this
    exact lt_irrefl _ this
  rw [inertRep_element, ← C.inertEmbedding_swapTwo w hpq hq,
    ← map_inv (C.inertEmbedding w hpq hq), ← map_mul (C.inertEmbedding w hpq hq),
    swapTwo_inv_mul_upperRoot ha]
  refine ⟨C.inertEmbedding w hpq hq (upperRoot a⁻¹), C.inertEmbedding_upperRoot_mem_N w hpq hq _,
    C.inertEmbedding w hpq hq (lowerTwo a⁻¹), ?_, ?_⟩
  · apply C.inertEmbedding_mem_K w hpq hq
    rw [mem_integralMatrices_iff]
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · rw [lowerTwo_val]
      fin_cases i <;> fin_cases j <;> simp [hinv]
    · rw [lowerTwo_inv_val]
      fin_cases i <;> fin_cases j <;> simp [hinv]
  · rw [map_inv (C.inertCoroot w hpq hq), Subgroup.coe_inv, inertCoroot_coe, map_mul, map_mul,
      map_inv]

/-- The parametrization `a ↦ Φ(u(a))` of the intertwining radical of the transposition. -/
def inertParam : C.unitary.B w ≃ₜ
    C.principalSeriesBorel.intertwiningRadical (C.inertRep w hpq hq) :=
  PrincipalSeries.BorelData.paramEquiv (C.inertRep w hpq hq)
    (fun a => C.inertEmbedding w hpq hq (upperRoot a))
    (C.inertEmbedding_upperRoot_mem_intertwiningRadical w hpq hq)
    (fun a b => by rw [upperRoot_add, map_mul])
    (fun g : C.G => (C.toPi g w).val p q)
    (fun a => by rw [inertCoordinate_inertEmbedding, upperRoot_val]; rfl)
    (fun _ hu _ hv => C.inertCoordinate_mul w hpq hu hv)
    (fun _ hu => C.inertCoordinate_eq_zero_iff w hpq hq hu)
    C.N_inf_oppositeRadical
    ((C.continuous_inertEmbedding w hpq hq).comp continuous_upperRoot)
    (C.continuous_coordinate w p q)

theorem inertParam_apply (a : C.unitary.B w) :
    ((C.inertParam w hpq hq a : C.principalSeriesBorel.intertwiningRadical
      (C.inertRep w hpq hq)) : C.G) = C.inertEmbedding w hpq hq (upperRoot a) := rfl

theorem inertParam_add (a b : C.unitary.B w) :
    C.inertParam w hpq hq (a + b) = C.inertParam w hpq hq a * C.inertParam w hpq hq b :=
  Subtype.ext (by
    rw [Subgroup.coe_mul, inertParam_apply, inertParam_apply, inertParam_apply, upperRoot_add,
      map_mul])

/-- The value `χ(Φ(diag(ϖ, ϖ⁻¹)))` of an unramified character at the coroot of the
transposition, evaluated at the uniformizer `ϖ` of `B_w`. -/
abbrev inertCorootValue (χ : C.principalSeriesBorel.UnramifiedCharacter) : ℂ :=
  (χ.toMonoidHom (C.inertCoroot w hpq hq (Units.mk0 (LocalField.uniformizer (C.unitary.B w))
    (LocalField.uniformizer_ne_zero _))) : ℂ)

/-- **The spherical integral of an adjacent transposition at a fixed factor.** For the
transposition `(p q)(q̄ p̄)` at a fixed index, with `q = p + 1 < q̄`,
`z = χ(Φ(diag(ϖ, ϖ⁻¹)))` and `|z| < 1`, the integral of `φ_{K,χ}(s⁻¹ u g)` over `U_s` is
`(1 - q_w⁻¹ z) / (1 - z) · φ_{K,χ}(g)`, given the modulus identity
`δ^{1/2}(s⁻¹ m s) δ_{U_s}(m) = δ^{1/2}(m)` on the torus. -/
theorem hasSphericalIntegral_inertStep (hB : C.principalSeriesBorel.IsIwasawa)
    (hMop : C.principalSeriesBorel.borel.M ≤
      Subgroup.normalizer (C.principalSeriesBorel.opposite : Set C.G))
    (χ : C.principalSeriesBorel.UnramifiedCharacter)
    (hδ : ∀ m : C.principalSeriesBorel.borel.M,
      (C.principalSeriesBorel.borel.halfModulus
        (C.principalSeriesBorel.leviConj (C.inertRep w hpq hq).element m) : ℂ) *
      (((C.principalSeriesBorel.radicalModulus hMop (C.inertRep w hpq hq) m :
        NNReal) : ℝ) : ℂ) = C.principalSeriesBorel.borel.halfModulus m)
    (hz : ‖C.inertCorootValue w hpq hq χ‖ < 1) :
    hB.HasSphericalIntegral (C.inertRep w hpq hq) χ
      ((1 - (LocalField.residueCardinality (C.unitary.B w) : ℂ)⁻¹ *
          C.inertCorootValue w hpq hq χ) /
        (1 - C.inertCorootValue w hpq hq χ)) :=
  hB.hasSphericalIntegral_coroot hMop (C.inertRep w hpq hq) χ hδ (C.inertParam w hpq hq)
    (C.inertParam_add w hpq hq)
    (fun a => by rw [inertParam_apply]; exact C.inertEmbedding_upperRoot_mem_K_iff w hpq hq a)
    (fun g : C.G => (C.toPi g w).val p q)
    (fun a => by
      change (C.toPi (C.inertEmbedding w hpq hq (upperRoot a)) w).val p q = a
      rw [inertCoordinate_inertEmbedding, upperRoot_val]
      rfl)
    (fun _ hu _ hv => C.inertCoordinate_mul w hpq hu hv)
    (fun _ hu => C.inertCoordinate_eq_zero_iff w hpq hq hu)
    (C.inertCoroot w hpq hq) (fun x a => C.inertCoroot_conj w hpq hq x a)
    (C.leviConj_inertCoroot w hpq hq) (fun v hv => C.inertCoroot_mem_K w hpq hq v hv)
    (fun a ha hord => C.inertRep_inv_mul_inertEmbedding w hpq hq a ha hord) hz

/-- The `|χ|` companion of `hasSphericalIntegral_inertStep`. -/
theorem hasSphericalIntegral_inertStep_abs (hB : C.principalSeriesBorel.IsIwasawa)
    (hMop : C.principalSeriesBorel.borel.M ≤
      Subgroup.normalizer (C.principalSeriesBorel.opposite : Set C.G))
    (χ : C.principalSeriesBorel.UnramifiedCharacter)
    (hδ : ∀ m : C.principalSeriesBorel.borel.M,
      (C.principalSeriesBorel.borel.halfModulus
        (C.principalSeriesBorel.leviConj (C.inertRep w hpq hq).element m) : ℂ) *
      (((C.principalSeriesBorel.radicalModulus hMop (C.inertRep w hpq hq) m :
        NNReal) : ℝ) : ℂ) = C.principalSeriesBorel.borel.halfModulus m)
    (hz : ‖C.inertCorootValue w hpq hq χ‖ < 1) :
    hB.HasSphericalIntegral (C.inertRep w hpq hq) χ.abs
      ((1 - (LocalField.residueCardinality (C.unitary.B w) : ℂ)⁻¹ *
          ((‖C.inertCorootValue w hpq hq χ‖ : ℝ) : ℂ)) /
        (1 - ((‖C.inertCorootValue w hpq hq χ‖ : ℝ) : ℂ))) :=
  hB.hasSphericalIntegral_coroot_abs hMop (C.inertRep w hpq hq) χ hδ (C.inertParam w hpq hq)
    (C.inertParam_add w hpq hq)
    (fun a => by rw [inertParam_apply]; exact C.inertEmbedding_upperRoot_mem_K_iff w hpq hq a)
    (fun g : C.G => (C.toPi g w).val p q)
    (fun a => by
      change (C.toPi (C.inertEmbedding w hpq hq (upperRoot a)) w).val p q = a
      rw [inertCoordinate_inertEmbedding, upperRoot_val]
      rfl)
    (fun _ hu _ hv => C.inertCoordinate_mul w hpq hu hv)
    (fun _ hu => C.inertCoordinate_eq_zero_iff w hpq hq hu)
    (C.inertCoroot w hpq hq) (fun x a => C.inertCoroot_conj w hpq hq x a)
    (C.leviConj_inertCoroot w hpq hq) (fun v hv => C.inertCoroot_mem_K w hpq hq v hv)
    (fun a ha hord => C.inertRep_inv_mul_inertEmbedding w hpq hq a ha hord) hz

/-- **The spherical integral of an adjacent transposition at a fixed factor of the similitude
group.** If `2` is a unit in the multiplier algebra, then for the transposition `(p q)(q̄ p̄)`
at a fixed index, with `q = p + 1 < q̄`, and `z = χ(Φ(diag(ϖ, ϖ⁻¹)))` with `|z| < 1`, the
integral of `φ_{K,χ}(s⁻¹ u g)` over `U_s` is `(1 - q_w⁻¹ z) / (1 - z) · φ_{K,χ}(g)`. -/
theorem principalSeriesBorel_hasSphericalIntegral_inertStep (h2 : IsUnit (2 : S))
    (χ : C.principalSeriesBorel.UnramifiedCharacter)
    (hz : ‖C.inertCorootValue w hpq hq χ‖ < 1) :
    (C.principalSeriesBorel_isIwasawa h2).HasSphericalIntegral (C.inertRep w hpq hq) χ
      ((1 - (LocalField.residueCardinality (C.unitary.B w) : ℂ)⁻¹ *
          C.inertCorootValue w hpq hq χ) /
        (1 - C.inertCorootValue w hpq hq χ)) :=
  C.hasSphericalIntegral_inertStep w hpq hq (C.principalSeriesBorel_isIwasawa h2)
    (C.principalSeriesBorel_le_normalizer_opposite h2) χ
    (C.principalSeriesBorel_halfModulus_leviConj_mul_radicalModulus h2
      (C.principalSeriesBorel_le_normalizer_opposite h2) _) hz

/-- The `|χ|` companion of `principalSeriesBorel_hasSphericalIntegral_inertStep`. -/
theorem principalSeriesBorel_hasSphericalIntegral_inertStep_abs (h2 : IsUnit (2 : S))
    (χ : C.principalSeriesBorel.UnramifiedCharacter)
    (hz : ‖C.inertCorootValue w hpq hq χ‖ < 1) :
    (C.principalSeriesBorel_isIwasawa h2).HasSphericalIntegral (C.inertRep w hpq hq) χ.abs
      ((1 - (LocalField.residueCardinality (C.unitary.B w) : ℂ)⁻¹ *
          ((‖C.inertCorootValue w hpq hq χ‖ : ℝ) : ℂ)) /
        (1 - ((‖C.inertCorootValue w hpq hq χ‖ : ℝ) : ℂ))) :=
  C.hasSphericalIntegral_inertStep_abs w hpq hq (C.principalSeriesBorel_isIwasawa h2)
    (C.principalSeriesBorel_le_normalizer_opposite h2) χ
    (C.principalSeriesBorel_halfModulus_leviConj_mul_radicalModulus h2
      (C.principalSeriesBorel_le_normalizer_opposite h2) _) hz

end Rep

end SimilitudeModel

end

end Langlands.BaseChange.Unitary
