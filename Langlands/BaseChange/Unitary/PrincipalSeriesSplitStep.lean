import Langlands.BaseChange.Unitary.PrincipalSeriesMirrorPermutations
import Langlands.BaseChange.Unitary.PrincipalSeriesBlockEmbedding
import Langlands.BaseChange.Unitary.PrincipalSeriesRootParameter
import Langlands.BaseChange.Unitary.PrincipalSeriesMatrixModulus

/-!
# The adjacent transpositions of a conjugate pair of factors

Let `w < w̄` be a pair of distinct conjugate indices of the similitude group and let
`p, q = p + 1` be adjacent coordinates. The unitary elements with coordinate `A ∈ GL_n(B_w)` at
`w` (and the determined partner at `w̄`) give a homomorphism `GL_n(B_w) → G`; composed with the
block embedding of `GL₂` at `(p, q)` it is the homomorphism `Φ : GL₂(B_w) → G` of this module
(`splitEmbedding`). The permutation family that is the transposition `(p q)` at `w` and its mirror
`(p̄ q̄)` at `w̄` gives a Weyl representative `s` with `s = Φ(w₀)` for the Weyl element `w₀` of
`GL₂`.

The intertwining radical `U_s` is the image of the root group: `a ↦ Φ(u(a))` is a
homeomorphism `B_w ≃ₜ U_s` (`splitParam`) whose inverse is the entry `(p, q)` of the
`w`-component. With the coroot `x ↦ Φ(diag(x, x⁻¹))` (`splitCoroot`) this supplies the data of
the rank-one reduction `hasSphericalIntegral_coroot`, and for `z = χ(Φ(diag(ϖ, ϖ⁻¹)))` with
`|z| < 1` the spherical intertwining integral along `s` is
`(1 - q_w⁻¹ z) / (1 - z) · φ_{K,χ}` (`principalSeriesBorel_hasSphericalIntegral_splitStep`).
This is the factor `c_α(χ)` of Casselman, *The unramified principal series of p-adic groups
I*, Compositio Math. 40 (1980), §3, for a root whose root group is the additive group
of the field `B_w`.
-/

set_option autoImplicit false

open Matrix ValuativeRel

namespace Langlands.BaseChange.Unitary

noncomputable section

namespace SimilitudeModel

open GeneralLinear Shimura

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)
  [LinearOrder C.unitary.W]

/-- The element of the similitude group with paired coordinate `a` at `w`. -/
def pairedElement (w : C.unitary.PairedIndex) : GL (Fin n) (C.unitary.B w) →* C.G :=
  C.unitaryInclusion.comp (C.unitary.pairedUnitary w)

theorem toPi_pairedElement (w : C.unitary.PairedIndex) (a : GL (Fin n) (C.unitary.B w)) :
    C.toPi (C.pairedElement w a) = C.unitary.pairedPi w a := by
  funext v
  rw [pairedElement, MonoidHom.comp_apply, toPi_unitaryInclusion,
    UnramifiedUnitaryDatum.matrixComponent_pairedUnitary]

theorem twistPi_toPi_pairedElement (w : C.unitary.PairedIndex) (a : GL (Fin n) (C.unitary.B w)) :
    C.twistPi (C.toPi (C.pairedElement w a)) = C.toPi (C.pairedElement w a) :=
  C.twistPi_toPi_of_multiplier_eq_one (C.multiplier_unitaryInclusion _)

theorem toPi_pairedElement_self (w : C.unitary.PairedIndex) (a : GL (Fin n) (C.unitary.B w)) :
    C.toPi (C.pairedElement w a) w = a := by
  rw [toPi_pairedElement, UnramifiedUnitaryDatum.pairedPi_self]

theorem toPi_pairedElement_of_ne (w : C.unitary.PairedIndex) (a : GL (Fin n) (C.unitary.B w))
    {v : C.unitary.W} (hv : v ≠ w) (hv' : v ≠ C.unitary.bar w) :
    C.toPi (C.pairedElement w a) v = 1 := by
  rw [toPi_pairedElement, UnramifiedUnitaryDatum.pairedPi_of_ne _ w a hv hv']

theorem ne_of_adjacent {p q : Fin n} (hpq : q.val = p.val + 1) : p ≠ q :=
  fun h => by rw [h] at hpq; omega

theorem lt_of_adjacent {p q : Fin n} (hpq : q.val = p.val + 1) : p < q := by
  rw [Fin.lt_def]; omega

section Split

variable (w : C.unitary.PairedIndex) {p q : Fin n} (hpq : q.val = p.val + 1)

/-- The block embedding of `GL₂(B_w)` at the adjacent coordinates `(p, q)` of the paired
index `w`. -/
def splitEmbedding : GL (Fin 2) (C.unitary.B w) →* C.G :=
  (C.pairedElement w).comp (blockEmbed (pairEmbedding p q (ne_of_adjacent hpq)))

theorem twistPi_toPi_splitEmbedding (A : GL (Fin 2) (C.unitary.B w)) :
    C.twistPi (C.toPi (C.splitEmbedding w hpq A)) = C.toPi (C.splitEmbedding w hpq A) :=
  C.twistPi_toPi_pairedElement w _

theorem toPi_splitEmbedding_self (A : GL (Fin 2) (C.unitary.B w)) :
    C.toPi (C.splitEmbedding w hpq A) w = blockEmbed (pairEmbedding p q (ne_of_adjacent hpq)) A :=
  C.toPi_pairedElement_self w _

theorem toPi_splitEmbedding_of_ne (A : GL (Fin 2) (C.unitary.B w)) {v : C.unitary.W}
    (hv : v ≠ w) (hv' : v ≠ C.unitary.bar w) : C.toPi (C.splitEmbedding w hpq A) v = 1 :=
  C.toPi_pairedElement_of_ne w _ hv hv'

theorem splitEmbedding_mem_N {A : GL (Fin 2) (C.unitary.B w)}
    (hA : ∀ a b, b < a → A.val a b = 0) (hA' : ∀ a, A.val a a = 1) :
    C.splitEmbedding w hpq A ∈ C.N := by
  refine C.mem_N_of_component (C.twistPi_toPi_splitEmbedding w hpq A) (w := w) ?_
    (fun v hv hv' => C.toPi_splitEmbedding_of_ne w hpq A hv hv')
  rw [toPi_splitEmbedding_self]
  exact blockEmbed_mem_upperUnipotent (pairEmbedding_strictMono (lt_of_adjacent hpq)) hA hA'

theorem splitEmbedding_mem_oppositeRadical {A : GL (Fin 2) (C.unitary.B w)}
    (hA : ∀ a b, a < b → A.val a b = 0) (hA' : ∀ a, A.val a a = 1) :
    C.splitEmbedding w hpq A ∈ C.oppositeRadical := by
  refine C.mem_oppositeRadical_of_component (C.twistPi_toPi_splitEmbedding w hpq A) (w := w) ?_
    (fun v hv hv' => C.toPi_splitEmbedding_of_ne w hpq A hv hv')
  rw [toPi_splitEmbedding_self]
  exact blockEmbed_mem_lowerUnipotent (pairEmbedding_strictMono (lt_of_adjacent hpq)) hA hA'

theorem splitEmbedding_mem_T {A : GL (Fin 2) (C.unitary.B w)} (hA : A.val.IsDiag) :
    C.splitEmbedding w hpq A ∈ C.T := by
  refine C.mem_T_of_component (C.twistPi_toPi_splitEmbedding w hpq A) (w := w) ?_
    (fun v hv hv' => C.toPi_splitEmbedding_of_ne w hpq A hv hv')
  rw [toPi_splitEmbedding_self]
  exact blockEmbed_isDiag _ hA

theorem splitEmbedding_mem_K [IsTopologicalRing S] [T2Space S] [NeZero n]
    {A : GL (Fin 2) (C.unitary.B w)}
    (hA : ∀ a b, A.val a b ∈ (valuation (C.unitary.B w)).integer)
    (hA' : ∀ a b, (A⁻¹).val a b ∈ (valuation (C.unitary.B w)).integer) :
    C.splitEmbedding w hpq A ∈ C.K.subgroup := by
  refine C.mem_K_of_component (C.twistPi_toPi_splitEmbedding w hpq A) (w := w) ?_
    (fun v hv hv' => C.toPi_splitEmbedding_of_ne w hpq A hv hv')
  rw [toPi_splitEmbedding_self]
  exact blockEmbed_mem_integralMatrices _ hA hA'

end Split

/-- Conjugating a transposition by the reversal of coordinates. -/
theorem rev_swap_rev (p q i : Fin n) :
    (Equiv.swap p q i.rev).rev = Equiv.swap p.rev q.rev i := by
  simp only [Equiv.swap_apply_def]
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 <;>
    simp only [Fin.ext_iff, Fin.val_rev] at * <;> omega

/-- The permutation family: `(p q)` at `w`, its mirror at `w̄`, the identity elsewhere. -/
def splitPerm (w : C.unitary.PairedIndex) (p q : Fin n) : C.unitary.W → Equiv.Perm (Fin n) :=
  fun v => if v = w then Equiv.swap p q
    else if v = C.unitary.bar w then Equiv.swap p.rev q.rev else 1

theorem splitPerm_self (w : C.unitary.PairedIndex) (p q : Fin n) :
    C.splitPerm w p q w = Equiv.swap p q := by
  simp [splitPerm]

theorem splitPerm_bar (w : C.unitary.PairedIndex) (p q : Fin n) :
    C.splitPerm w p q (C.unitary.bar w) = Equiv.swap p.rev q.rev := by
  simp [splitPerm, C.unitary.bar_ne_self_of_paired w]

theorem splitPerm_of_ne (w : C.unitary.PairedIndex) (p q : Fin n) {v : C.unitary.W}
    (hv : v ≠ w) (hv' : v ≠ C.unitary.bar w) : C.splitPerm w p q v = 1 := by
  simp [splitPerm, hv, hv']

theorem isMirrorFamily_splitPerm (w : C.unitary.PairedIndex) (p q : Fin n) :
    C.IsMirrorFamily (C.splitPerm w p q) := by
  intro v i
  have hbw := C.unitary.bar_ne_self_of_paired w
  by_cases h1 : v = w
  · subst h1
    rw [splitPerm_bar, splitPerm_self, rev_swap_rev]
  by_cases h2 : v = C.unitary.bar w
  · subst h2
    rw [C.unitary.bar_involutive, splitPerm_self, splitPerm_bar, rev_swap_rev, Fin.rev_rev,
      Fin.rev_rev]
  have h3 : C.unitary.bar v ≠ w := fun h => h2 (by rw [← h, C.unitary.bar_involutive])
  have h4 : C.unitary.bar v ≠ C.unitary.bar w := fun h => h1 (C.unitary.bar_involutive.injective h)
  rw [splitPerm_of_ne _ w p q h3 h4, splitPerm_of_ne _ w p q h1 h2]
  simp

section Rep

variable [IsTopologicalRing S] [T2Space S] [NeZero n]
  (w : C.unitary.PairedIndex) {p q : Fin n} (hpq : q.val = p.val + 1)

/-- The Weyl representative of the transposition `(p q)` at `w`. -/
def splitRep : C.principalSeriesBorel.WeylRepresentative :=
  C.permRepresentative (C.isMirrorFamily_splitPerm w p q)

theorem splitRep_element :
    ((C.splitRep w (p := p) (q := q)).element : C.G) =
      C.permElement (C.isMirrorFamily_splitPerm w p q) := rfl

/-- The Weyl representative is the image of the Weyl element of `GL₂`. -/
theorem splitEmbedding_swapTwo :
    C.splitEmbedding w hpq swapTwo = C.permElement (C.isMirrorFamily_splitPerm w p q) := by
  have hσ := C.isMirrorFamily_splitPerm w p q
  have hP : C.twistPi (C.toPi (C.permElement hσ)) = C.toPi (C.permElement hσ) := by
    rw [C.toPi_permElement hσ]
    exact C.twistPi_permPi hσ
  have hw : C.toPi (C.splitEmbedding w hpq swapTwo) w = C.toPi (C.permElement hσ) w := by
    rw [toPi_splitEmbedding_self, blockEmbed_swapTwo, C.toPi_permElement hσ]
    change _ = permutation n _ (C.splitPerm w p q w)
    rw [splitPerm_self]
  apply C.toPi_injective
  funext v
  by_cases h1 : v = w
  · subst h1
    exact hw
  by_cases h2 : v = C.unitary.bar w
  · subst h2
    exact C.toPi_bar_eq_of_eq (C.twistPi_toPi_splitEmbedding w hpq _) hP hw
  rw [C.toPi_splitEmbedding_of_ne w hpq _ h1 h2, C.toPi_permElement hσ]
  change 1 = permutation n _ (C.splitPerm w p q v)
  rw [splitPerm_of_ne _ w p q h1 h2, map_one]

/-- Conjugating the image of `Φ` by the Weyl representative is `Φ` of the conjugate by `w₀`. -/
theorem splitRep_inv_conj (A : GL (Fin 2) (C.unitary.B w)) :
    ((C.splitRep w (p := p) (q := q)).element : C.G)⁻¹ * C.splitEmbedding w hpq A *
      (C.splitRep w (p := p) (q := q)).element =
      C.splitEmbedding w hpq (swapTwo⁻¹ * A * swapTwo) := by
  rw [splitRep_element, map_mul, map_mul, map_inv, splitEmbedding_swapTwo]

omit [LinearOrder C.unitary.W] [IsTopologicalRing S] [T2Space S] [NeZero n] in
theorem toPi_mem_upperUnipotent {u : C.G} (hu : u ∈ C.N) (v : C.unitary.W) :
    C.toPi u v ∈ upperUnipotent n (C.unitary.B v) :=
  (Subgroup.mem_pi _).mp ((C.mem_N_iff_toPi_mem_piUpper u).mp hu) v (Set.mem_univ _)

omit [IsTopologicalRing S] [T2Space S] [NeZero n] in
/-- The coordinate `(p, q)` at `w` of `Φ(A)` is the upper right entry of `A`. -/
theorem splitCoordinate_splitEmbedding (A : GL (Fin 2) (C.unitary.B w)) :
    (C.toPi (C.splitEmbedding w hpq A) w).val p q = A.val 0 1 := by
  rw [toPi_splitEmbedding_self]
  exact blockEmbed_apply_range (pairEmbedding p q (ne_of_adjacent hpq)) A 0 1

omit [IsTopologicalRing S] [T2Space S] [NeZero n] in
theorem splitEmbedding_upperRoot_mem_N (a : C.unitary.B w) :
    C.splitEmbedding w hpq (upperRoot a) ∈ C.N :=
  C.splitEmbedding_mem_N w hpq
    (fun i j hij => by rw [upperRoot_val]; fin_cases i <;> fin_cases j <;> simp_all)
    (fun i => by rw [upperRoot_val]; fin_cases i <;> simp)

/-- `Φ(u(a))` lies in the intertwining radical of the split transposition. -/
theorem splitEmbedding_upperRoot_mem_intertwiningRadical (a : C.unitary.B w) :
    C.splitEmbedding w hpq (upperRoot a) ∈
      C.principalSeriesBorel.intertwiningRadical (C.splitRep w (p := p) (q := q)) := by
  rw [PrincipalSeries.BorelData.mem_intertwiningRadical_iff']
  refine ⟨C.splitEmbedding_upperRoot_mem_N w hpq a, ?_⟩
  rw [splitRep_inv_conj]
  apply C.splitEmbedding_mem_oppositeRadical w hpq
  · intro i j hij
    rw [swapTwo_conj_upperRoot_val]
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    rw [swapTwo_conj_upperRoot_val]
    fin_cases i <;> simp

include hpq in
omit [IsTopologicalRing S] [T2Space S] [NeZero n] in
/-- The coordinate `(p, q)` at `w` is additive on `N`. -/
theorem splitCoordinate_mul {u v : C.G} (hu : u ∈ C.N) (hv : v ∈ C.N) :
    (C.toPi (u * v) w).val p q = (C.toPi u w).val p q + (C.toPi v w).val p q := by
  rw [map_mul, Pi.mul_apply]
  exact upperUnipotent_mul_entry_adjacent (C.toPi_mem_upperUnipotent hu w)
    (C.toPi_mem_upperUnipotent hv w) hpq

include hpq in
/-- An element of `N` has vanishing coordinate `(p, q)` at `w` exactly when its conjugate by
the Weyl representative stays in `N`. -/
theorem splitCoordinate_eq_zero_iff {u : C.G} (hu : u ∈ C.N) :
    (C.toPi u w).val p q = 0 ↔
      ((C.splitRep w (p := p) (q := q)).element : C.G)⁻¹ * u *
        (C.splitRep w (p := p) (q := q)).element ∈ C.N := by
  have hσ := C.isMirrorFamily_splitPerm w p q
  rw [splitRep_element]
  constructor
  · intro h0
    have hg : C.twistPi (C.toPi ((C.permElement hσ)⁻¹ * u * C.permElement hσ)) =
        C.toPi ((C.permElement hσ)⁻¹ * u * C.permElement hσ) :=
      C.twistPi_toPi_mul (C.twistPi_toPi_mul
        (C.twistPi_toPi_inv (C.twistPi_toPi_permElement hσ)) (C.twistPi_toPi_of_mem_N hu))
        (C.twistPi_toPi_permElement hσ)
    refine C.mem_N_of_components hg (w := (w : C.unitary.W)) ?_ ?_
    · have hU := (mem_upperUnipotent_iff _ _ _).mp (C.toPi_mem_upperUnipotent hu w)
      rw [mem_upperUnipotent_iff]
      refine ⟨fun i j hji => ?_, fun i => ?_⟩
      · rw [C.toPi_permElement_conj_entry hσ, splitPerm_self]
        by_cases hpq' : j = p ∧ i = q
        · obtain ⟨rfl, rfl⟩ := hpq'
          rw [Equiv.swap_apply_right, Equiv.swap_apply_left]
          exact h0
        · exact hU.1 _ _ (swap_lt_swap_of_adjacent hpq hji hpq')
      · rw [C.toPi_permElement_conj_entry hσ]
        exact hU.2 _
    · intro v hv hv'
      have hU := (mem_upperUnipotent_iff _ _ _).mp (C.toPi_mem_upperUnipotent hu v)
      rw [mem_upperUnipotent_iff]
      refine ⟨fun i j hji => ?_, fun i => ?_⟩
      · rw [C.toPi_permElement_conj_entry hσ, splitPerm_of_ne _ w p q hv hv']
        exact hU.1 i j hji
      · rw [C.toPi_permElement_conj_entry hσ]
        exact hU.2 _
  · intro hN
    have hU := (mem_upperUnipotent_iff _ _ _).mp (C.toPi_mem_upperUnipotent hN w)
    have h := hU.1 q p (lt_of_adjacent hpq)
    rwa [C.toPi_permElement_conj_entry hσ, splitPerm_self, Equiv.swap_apply_right,
      Equiv.swap_apply_left] at h

theorem continuous_splitCoordinate :
    Continuous fun g : C.G => (C.toPi g w).val p q :=
  (Units.continuous_val.comp ((continuous_apply (w : C.unitary.W)).comp
    C.isClosedEmbedding_toPi.continuous)).matrix_elem p q

/-- `Φ` is continuous. -/
theorem continuous_splitEmbedding : Continuous (C.splitEmbedding w hpq) := by
  refine C.continuous_of_twistPi (C.twistPi_toPi_splitEmbedding w hpq) fun v => ?_
  have hw : ∀ u : C.unitary.W, u = w →
      Continuous fun A : GL (Fin 2) (C.unitary.B w) => C.toPi (C.splitEmbedding w hpq A) u := by
    rintro u rfl
    exact (continuous_blockEmbed _).congr fun A => (C.toPi_splitEmbedding_self w hpq A).symm
  by_cases h1 : v = w
  · exact Or.inl (hw v h1)
  by_cases h2 : v = C.unitary.bar w
  · exact Or.inr (hw _ (by rw [h2, C.unitary.bar_involutive]))
  · have hc : Continuous fun _ : GL (Fin 2) (C.unitary.B w) =>
        (1 : GeneralLinear n (C.unitary.B v)) := continuous_const
    exact Or.inl (hc.congr fun A => (C.toPi_splitEmbedding_of_ne w hpq A h1 h2).symm)

/-- The coroot `x ↦ Φ(diag(x, x⁻¹))`, as a map into the torus. -/
def splitCoroot : (C.unitary.B w)ˣ →* C.principalSeriesBorel.borel.M :=
  ((C.splitEmbedding w hpq).comp torusTwo).codRestrict _ fun x =>
    C.splitEmbedding_mem_T w hpq (torusTwo_isDiag x)

theorem splitCoroot_coe (x : (C.unitary.B w)ˣ) :
    ((C.splitCoroot w hpq x : C.principalSeriesBorel.borel.M) : C.G) =
      C.splitEmbedding w hpq (torusTwo x) := rfl

theorem splitCoroot_conj (x : (C.unitary.B w)ˣ) (a : C.unitary.B w) :
    ((C.splitCoroot w hpq x : C.principalSeriesBorel.borel.M) : C.G) *
        C.splitEmbedding w hpq (upperRoot a) *
        ((C.splitCoroot w hpq x : C.principalSeriesBorel.borel.M) : C.G)⁻¹ =
      C.splitEmbedding w hpq (upperRoot ((x : C.unitary.B w) ^ 2 * a)) := by
  rw [splitCoroot_coe, ← map_inv (C.splitEmbedding w hpq), ← map_mul (C.splitEmbedding w hpq),
    ← map_mul (C.splitEmbedding w hpq), torusTwo_conj_upperRoot]

theorem leviConj_splitCoroot (x : (C.unitary.B w)ˣ) :
    C.principalSeriesBorel.leviConj (C.splitRep w (p := p) (q := q)).element
      (C.splitCoroot w hpq x) = (C.splitCoroot w hpq x)⁻¹ := by
  apply Subtype.ext
  rw [PrincipalSeries.BorelData.leviConj_apply, splitCoroot_coe, splitRep_inv_conj,
    swapTwo_inv_conj_torusTwo, map_inv, Subgroup.coe_inv, splitCoroot_coe]

theorem splitCoroot_mem_K (v : (C.unitary.B w)ˣ)
    (hv : FML.ord (C.unitary.B w) (v : C.unitary.B w) = 0) :
    ((C.splitCoroot w hpq v : C.principalSeriesBorel.borel.M) : C.G) ∈ C.K.subgroup := by
  have hv1 : (v : C.unitary.B w) ∈ (valuation (C.unitary.B w)).integer :=
    (FML.ord_nonneg_iff_mem_integer _ _).mp hv.ge
  have hv2 : (v : C.unitary.B w)⁻¹ ∈ (valuation (C.unitary.B w)).integer := by
    apply (FML.ord_nonneg_iff_mem_integer _ _).mp
    have h := FML.ord_mul (C.unitary.B w) (v : C.unitary.B w) (v : C.unitary.B w)⁻¹
    rw [mul_inv_cancel₀ v.ne_zero, FML.ord_one, hv, zero_add] at h
    exact h.le
  rw [splitCoroot_coe]
  apply C.splitEmbedding_mem_K w hpq
  · intro i j
    rw [torusTwo_val]
    fin_cases i <;> fin_cases j <;> simp [hv1, hv2]
  · intro i j
    rw [← map_inv, torusTwo_val, inv_inv]
    fin_cases i <;> fin_cases j <;> simp [hv1, hv2]

theorem splitEmbedding_upperRoot_mem_K_iff (a : C.unitary.B w) :
    C.splitEmbedding w hpq (upperRoot a) ∈ C.K.subgroup ↔
      a ∈ (valuation (C.unitary.B w)).integer := by
  constructor
  · intro h
    have h1 := (C.mem_K_iff_integralMatrices _).mp h w
    rw [mem_integralMatrices_iff] at h1
    have h2 := h1.1 p q
    rwa [splitCoordinate_splitEmbedding, upperRoot_val] at h2
  · intro ha
    apply C.splitEmbedding_mem_K w hpq
    · intro i j
      rw [upperRoot_val]
      fin_cases i <;> fin_cases j <;> simp [ha]
    · intro i j
      rw [upperRoot_inv_val]
      fin_cases i <;> fin_cases j <;> simp [ha]

/-- The rank-one Iwasawa decomposition of `s⁻¹ Φ(u(a))` for `a` of negative order. -/
theorem splitRep_inv_mul_splitEmbedding (a : C.unitary.B w) (ha : a ≠ 0)
    (hord : FML.ord (C.unitary.B w) a < 0) :
    ∃ u ∈ C.N, ∃ k ∈ C.K.subgroup,
      ((C.splitRep w (p := p) (q := q)).element : C.G)⁻¹ * C.splitEmbedding w hpq (upperRoot a) =
        u * ((C.splitCoroot w hpq (Units.mk0 a ha)⁻¹ : C.principalSeriesBorel.borel.M) : C.G) *
          k := by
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
  rw [splitRep_element, ← C.splitEmbedding_swapTwo w hpq, ← map_inv (C.splitEmbedding w hpq),
    ← map_mul (C.splitEmbedding w hpq), swapTwo_inv_mul_upperRoot ha]
  refine ⟨C.splitEmbedding w hpq (upperRoot a⁻¹), C.splitEmbedding_upperRoot_mem_N w hpq _,
    C.splitEmbedding w hpq (lowerTwo a⁻¹), ?_, ?_⟩
  · apply C.splitEmbedding_mem_K w hpq
    · intro i j
      rw [lowerTwo_val]
      fin_cases i <;> fin_cases j <;> simp [hinv]
    · intro i j
      rw [lowerTwo_inv_val]
      fin_cases i <;> fin_cases j <;> simp [hinv]
  · rw [map_inv (C.splitCoroot w hpq), Subgroup.coe_inv, splitCoroot_coe, map_mul, map_mul,
      map_inv]

/-- The parametrization `a ↦ Φ(u(a))` of the intertwining radical of the split
transposition. -/
def splitParam : C.unitary.B w ≃ₜ
    C.principalSeriesBorel.intertwiningRadical (C.splitRep w (p := p) (q := q)) :=
  PrincipalSeries.BorelData.paramEquiv (C.splitRep w)
    (fun a => C.splitEmbedding w hpq (upperRoot a))
    (C.splitEmbedding_upperRoot_mem_intertwiningRadical w hpq)
    (fun a b => by rw [upperRoot_add, map_mul])
    (fun g : C.G => (C.toPi g w).val p q)
    (fun a => by rw [splitCoordinate_splitEmbedding, upperRoot_val]; rfl)
    (fun _ hu _ hv => C.splitCoordinate_mul w hpq hu hv)
    (fun _ hu => C.splitCoordinate_eq_zero_iff w hpq hu)
    C.N_inf_oppositeRadical
    ((C.continuous_splitEmbedding w hpq).comp continuous_upperRoot)
    (C.continuous_splitCoordinate w)

theorem splitParam_apply (a : C.unitary.B w) :
    ((C.splitParam w hpq a : C.principalSeriesBorel.intertwiningRadical
      (C.splitRep w (p := p) (q := q))) : C.G) = C.splitEmbedding w hpq (upperRoot a) := rfl

theorem splitParam_add (a b : C.unitary.B w) :
    C.splitParam w hpq (a + b) = C.splitParam w hpq a * C.splitParam w hpq b :=
  Subtype.ext (by
    rw [Subgroup.coe_mul, splitParam_apply, splitParam_apply, splitParam_apply, upperRoot_add,
      map_mul])

/-- The value `χ(Φ(diag(ϖ, ϖ⁻¹)))` of an unramified character at the coroot of the split
transposition, evaluated at the uniformizer `ϖ` of `B_w`. -/
abbrev splitCorootValue (χ : C.principalSeriesBorel.UnramifiedCharacter) : ℂ :=
  (χ.toMonoidHom (C.splitCoroot w hpq (Units.mk0 (LocalField.uniformizer (C.unitary.B w))
    (LocalField.uniformizer_ne_zero _))) : ℂ)

/-- **The spherical integral of a split adjacent transposition.** For the transposition of
adjacent coordinates `(p, p + 1)` at a pair of distinct conjugate factors, with
`z = χ(Φ(diag(ϖ, ϖ⁻¹)))` and `|z| < 1`, the integral of `φ_{K,χ}(s⁻¹ u g)` over `U_s` is
`(1 - q⁻¹ z) / (1 - z) · φ_{K,χ}(g)`, given the modulus identity
`δ^{1/2}(s⁻¹ m s) δ_{U_s}(m) = δ^{1/2}(m)` on the torus. -/
theorem hasSphericalIntegral_splitStep (hB : C.principalSeriesBorel.IsIwasawa)
    (hMop : C.principalSeriesBorel.borel.M ≤
      Subgroup.normalizer (C.principalSeriesBorel.opposite : Set C.G))
    (χ : C.principalSeriesBorel.UnramifiedCharacter)
    (hδ : ∀ m : C.principalSeriesBorel.borel.M,
      (C.principalSeriesBorel.borel.halfModulus
        (C.principalSeriesBorel.leviConj (C.splitRep w (p := p) (q := q)).element m) : ℂ) *
      (((C.principalSeriesBorel.radicalModulus hMop (C.splitRep w (p := p) (q := q)) m :
        NNReal) : ℝ) : ℂ) = C.principalSeriesBorel.borel.halfModulus m)
    (hz : ‖C.splitCorootValue w hpq χ‖ < 1) :
    hB.HasSphericalIntegral (C.splitRep w (p := p) (q := q)) χ
      ((1 - (LocalField.residueCardinality (C.unitary.B w) : ℂ)⁻¹ * C.splitCorootValue w hpq χ) /
        (1 - C.splitCorootValue w hpq χ)) :=
  hB.hasSphericalIntegral_coroot hMop (C.splitRep w) χ hδ (C.splitParam w hpq)
    (C.splitParam_add w hpq)
    (fun a => by rw [splitParam_apply]; exact C.splitEmbedding_upperRoot_mem_K_iff w hpq a)
    (fun g : C.G => (C.toPi g w).val p q)
    (fun a => by
      change (C.toPi (C.splitEmbedding w hpq (upperRoot a)) w).val p q = a
      rw [splitCoordinate_splitEmbedding, upperRoot_val]
      rfl)
    (fun _ hu _ hv => C.splitCoordinate_mul w hpq hu hv)
    (fun _ hu => C.splitCoordinate_eq_zero_iff w hpq hu)
    (C.splitCoroot w hpq) (fun x a => C.splitCoroot_conj w hpq x a)
    (C.leviConj_splitCoroot w hpq) (fun v hv => C.splitCoroot_mem_K w hpq v hv)
    (fun a ha hord => C.splitRep_inv_mul_splitEmbedding w hpq a ha hord) hz

/-- The `|χ|` companion of `hasSphericalIntegral_splitStep`. -/
theorem hasSphericalIntegral_splitStep_abs (hB : C.principalSeriesBorel.IsIwasawa)
    (hMop : C.principalSeriesBorel.borel.M ≤
      Subgroup.normalizer (C.principalSeriesBorel.opposite : Set C.G))
    (χ : C.principalSeriesBorel.UnramifiedCharacter)
    (hδ : ∀ m : C.principalSeriesBorel.borel.M,
      (C.principalSeriesBorel.borel.halfModulus
        (C.principalSeriesBorel.leviConj (C.splitRep w (p := p) (q := q)).element m) : ℂ) *
      (((C.principalSeriesBorel.radicalModulus hMop (C.splitRep w (p := p) (q := q)) m :
        NNReal) : ℝ) : ℂ) = C.principalSeriesBorel.borel.halfModulus m)
    (hz : ‖C.splitCorootValue w hpq χ‖ < 1) :
    hB.HasSphericalIntegral (C.splitRep w (p := p) (q := q)) χ.abs
      ((1 - (LocalField.residueCardinality (C.unitary.B w) : ℂ)⁻¹ *
          ((‖C.splitCorootValue w hpq χ‖ : ℝ) : ℂ)) /
        (1 - ((‖C.splitCorootValue w hpq χ‖ : ℝ) : ℂ))) :=
  hB.hasSphericalIntegral_coroot_abs hMop (C.splitRep w) χ hδ (C.splitParam w hpq)
    (C.splitParam_add w hpq)
    (fun a => by rw [splitParam_apply]; exact C.splitEmbedding_upperRoot_mem_K_iff w hpq a)
    (fun g : C.G => (C.toPi g w).val p q)
    (fun a => by
      change (C.toPi (C.splitEmbedding w hpq (upperRoot a)) w).val p q = a
      rw [splitCoordinate_splitEmbedding, upperRoot_val]
      rfl)
    (fun _ hu _ hv => C.splitCoordinate_mul w hpq hu hv)
    (fun _ hu => C.splitCoordinate_eq_zero_iff w hpq hu)
    (C.splitCoroot w hpq) (fun x a => C.splitCoroot_conj w hpq x a)
    (C.leviConj_splitCoroot w hpq) (fun v hv => C.splitCoroot_mem_K w hpq v hv)
    (fun a ha hord => C.splitRep_inv_mul_splitEmbedding w hpq a ha hord) hz

/-- **The spherical integral of a split adjacent transposition of the similitude group.**
If `2` is a unit in the multiplier algebra, then for the transposition of adjacent coordinates
`(p, p + 1)` at a pair of distinct conjugate factors and `z = χ(Φ(diag(ϖ, ϖ⁻¹)))` with
`|z| < 1`, the integral of `φ_{K,χ}(s⁻¹ u g)` over `U_s` is
`(1 - q⁻¹ z) / (1 - z) · φ_{K,χ}(g)`. -/
theorem principalSeriesBorel_hasSphericalIntegral_splitStep (h2 : IsUnit (2 : S))
    (χ : C.principalSeriesBorel.UnramifiedCharacter) (hz : ‖C.splitCorootValue w hpq χ‖ < 1) :
    (C.principalSeriesBorel_isIwasawa h2).HasSphericalIntegral (C.splitRep w (p := p) (q := q)) χ
      ((1 - (LocalField.residueCardinality (C.unitary.B w) : ℂ)⁻¹ * C.splitCorootValue w hpq χ) /
        (1 - C.splitCorootValue w hpq χ)) :=
  C.hasSphericalIntegral_splitStep w hpq (C.principalSeriesBorel_isIwasawa h2)
    (C.principalSeriesBorel_le_normalizer_opposite h2) χ
    (C.principalSeriesBorel_halfModulus_leviConj_mul_radicalModulus h2
      (C.principalSeriesBorel_le_normalizer_opposite h2) _) hz

/-- The `|χ|` companion of `principalSeriesBorel_hasSphericalIntegral_splitStep`. -/
theorem principalSeriesBorel_hasSphericalIntegral_splitStep_abs (h2 : IsUnit (2 : S))
    (χ : C.principalSeriesBorel.UnramifiedCharacter) (hz : ‖C.splitCorootValue w hpq χ‖ < 1) :
    (C.principalSeriesBorel_isIwasawa h2).HasSphericalIntegral (C.splitRep w (p := p) (q := q))
      χ.abs
      ((1 - (LocalField.residueCardinality (C.unitary.B w) : ℂ)⁻¹ *
          ((‖C.splitCorootValue w hpq χ‖ : ℝ) : ℂ)) /
        (1 - ((‖C.splitCorootValue w hpq χ‖ : ℝ) : ℂ))) :=
  C.hasSphericalIntegral_splitStep_abs w hpq (C.principalSeriesBorel_isIwasawa h2)
    (C.principalSeriesBorel_le_normalizer_opposite h2) χ
    (C.principalSeriesBorel_halfModulus_leviConj_mul_radicalModulus h2
      (C.principalSeriesBorel_le_normalizer_opposite h2) _) hz

end Rep

end SimilitudeModel

end

end Langlands.BaseChange.Unitary
