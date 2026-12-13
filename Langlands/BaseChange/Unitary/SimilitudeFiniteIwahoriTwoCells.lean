import Langlands.BaseChange.Unitary.SimilitudeFiniteIwahoriFactor
import Langlands.BaseChange.Unitary.SimilitudeIwahoriBlocks
import Langlands.BaseChange.Unitary.IwahoriTwoCell

/-! # Finite Iwahori reflections with two-dimensional root groups -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary.SimilitudeModel

open GeneralLinear Matrix ValuativeRel
open scoped WithZero

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {n : ℕ} [NeZero n] (C : SimilitudeModel S n)

omit [IsTopologicalRing S] [T2Space S] [NeZero n] in
theorem monomialOrder_mirror {p : C.unitary.W → Equiv.Perm (Fin n)}
    {e : C.unitary.W → Fin n → ℤ} (hp : C.IsMirrorFamily p) (he : C.IsMirrorExponent e)
    (w : C.unitary.W) (i j : Fin n) :
    C.monomialOrder p e (C.unitary.bar w) j.rev i.rev = C.monomialOrder p e w i j := by
  unfold monomialOrder iwahoriOrder
  rw [hp, hp, he, he, Fin.rev_rev, Fin.rev_rev]
  simp only [Fin.rev_lt_rev]
  omega

omit [IsTopologicalRing S] [T2Space S] [NeZero n] in
private theorem finiteOrders_of_mirrored_pair {σ : C.unitary.W → Equiv.Perm (Fin n)}
    (hσ : C.IsMirrorFamily σ) {w : C.unitary.W} {i j : Fin n} (hij : i < j)
    (hsi : σ w i = j) (hsj : σ w j = i)
    (hsup : ∀ v a b, a < b → σ v b < σ v a →
      (v = w ∧ a = i ∧ b = j) ∨ (v = C.unitary.bar w ∧ a = j.rev ∧ b = i.rev))
    (p : C.unitary.W → Equiv.Perm (Fin n)) (e : C.unitary.W → Fin n → ℤ)
    (hp : C.IsMirrorFamily p) (he : C.IsMirrorExponent e) :
    (∀ v a b, a < b → σ v b < σ v a → C.monomialOrder p e v a b ≤ 0) ∨
    ∀ v a b, a < b → σ v b < σ v a → C.monomialOrder p e v (σ v a) (σ v b) ≤ 0 := by
  by_cases h : C.monomialOrder p e w i j ≤ 0
  · refine Or.inl fun v a b hab hs => ?_
    rcases hsup v a b hab hs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact h
    · rwa [C.monomialOrder_mirror hp he]
  · have hr : C.monomialOrder p e w j i ≤ 0 := by
      have hs := C.monomialOrder_add_reverse p e w hij.ne
      omega
    refine Or.inr fun v a b hab hs => ?_
    rcases hsup v a b hab hs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rwa [hsi, hsj]
    · rw [hσ, hσ, Fin.rev_rev, Fin.rev_rev, hsj, hsi, C.monomialOrder_mirror hp he]
      exact hr

theorem finiteIwahoriRootPieces_conj_mem_oppositeRadical {σ : C.unitary.W → Equiv.Perm (Fin n)}
    (hσ : C.IsMirrorFamily σ) (hs : σ * σ = 1) {g : C.G}
    (hg : g ∈ C.finiteIwahoriRootPieces σ) :
    (C.permElement hσ)⁻¹ * g * C.permElement hσ ∈ C.oppositeRadical := by
  have hi : (C.permElement hσ)⁻¹ = C.permElement hσ :=
    inv_eq_of_mul_eq_one_right (C.permElement_mul_self hσ hs)
  rw [C.mem_oppositeRadical_iff]
  refine (Subgroup.mem_pi _).mpr fun w _ => ?_
  rw [show (C.permElement hσ)⁻¹ * g * C.permElement hσ =
    C.permElement hσ * g * (C.permElement hσ)⁻¹ by rw [hi],
    map_mul, map_mul, map_inv, C.toPi_permElement]
  exact (hg.2.2 w).2

private theorem eq_of_oppositeRadical_conj {s g u : C.G}
    (hg : s⁻¹ * g * s ∈ C.oppositeRadical) (hu : s⁻¹ * u * s ∈ C.oppositeRadical)
    (hN : s⁻¹ * (u⁻¹ * g) * s ∈ C.N) : g = u := by
  have h : s⁻¹ * (u⁻¹ * g) * s ∈ C.N ⊓ C.oppositeRadical := ⟨hN, by
    rw [show s⁻¹ * (u⁻¹ * g) * s = (s⁻¹ * u * s)⁻¹ * (s⁻¹ * g * s) by group]
    exact C.oppositeRadical.mul_mem (C.oppositeRadical.inv_mem hu) hg⟩
  rw [C.N_inf_oppositeRadical, Subgroup.mem_bot] at h
  calc
    g = u * s * (s⁻¹ * (u⁻¹ * g) * s) * s⁻¹ := by group
    _ = u := by simp [h, mul_assoc]

private theorem lowerRootTwo_mem_lower {F : Type*} [Field F] (a : F) :
    lowerRootTwo a ∈ lowerUnipotent 2 F := by
  rw [mem_lowerUnipotent_iff, lowerRootTwo_val]
  constructor
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i <;> rfl

private theorem strictLowerTwo {F : Type*} [Field F] [ValuativeRel F] {A : GL (Fin 2) F}
    (h : valuation F (A.val 1 0) < 1) :
    ∀ i j : Fin 2, j < i → valuation F (A.val i j) < 1 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- The finite two-cell formula is preserved by a rank-two embedding taking integral
matrices upper triangular modulo the maximal ideal into the Iwahori. -/
private theorem finiteTwoCell_of_hom {w : C.unitary.W}
    {D : Subgroup (GL (Fin 2) (C.unitary.B w))} (φ : D →* C.G)
    (hI : ∀ A : D, A.val ∈ integralMatrices (C.unitary.B w) 2 →
      (∀ i j, j < i → valuation (C.unitary.B w) (A.val.val i j) < 1) → φ A ∈ C.iwahori)
    {a : C.unitary.B w} (ha : valuation (C.unitary.B w) a ≤ 1)
    (hs : swapTwo ∈ D) (hU : upperRoot a ∈ D) (hUi : upperRoot a⁻¹ ∈ D) :
    C.HasIwahoriTwoCell (φ ⟨swapTwo, hs⟩) (φ ⟨upperRoot a, hU⟩) := by
  let σ : D := ⟨swapTwo, hs⟩
  let U : D := ⟨upperRoot a, hU⟩
  let L : D := σ⁻¹ * U * σ
  have hL : L.val = lowerRootTwo a := swapTwo_conj_upperRoot a
  have hconj : (φ σ)⁻¹ * φ U * φ σ = φ L := by simp [L]
  rcases ha.lt_or_eq with hsmall | hunit
  · exact Or.inl (hconj.symm ▸ hI L (hL ▸ lowerRootTwo_mem_integralMatrices hsmall.le)
      (strictLowerTwo (by rw [hL]; exact hsmall)))
  · have hnz : a ≠ 0 := by
      intro hz
      rw [hz, map_zero] at hunit
      exact zero_ne_one hunit
    let R : D := ⟨upperRoot a⁻¹, hUi⟩
    let M : D := R⁻¹ * L * R⁻¹ * σ⁻¹
    have hM : M.val = twoCellDiagonal (Units.mk0 a hnz) := by
      change (upperRoot a⁻¹)⁻¹ * L.val * (upperRoot a⁻¹)⁻¹ * swapTwo⁻¹ = _
      rw [hL, lowerRootTwo_eq_finite_cell hnz]
      group
    have hR : φ R ∈ C.iwahori := by
      apply hI R (upperRoot_mem_integralMatrices ?_) (strictLowerTwo ?_)
      · change valuation (C.unitary.B w) a⁻¹ ≤ 1
        rw [map_inv₀, hunit, inv_one]
      · change valuation (C.unitary.B w) 0 < 1
        rw [map_zero]
        exact zero_lt_one
    have hMI : φ M ∈ C.iwahori := by
      apply hI M
      · rw [hM]
        exact twoCellDiagonal_mem_integralMatrices hunit
      · apply strictLowerTwo
        rw [hM, twoCellDiagonal_val]
        change valuation (C.unitary.B w) 0 < 1
        rw [map_zero]
        exact zero_lt_one
    refine Or.inr ⟨φ R * φ M, mul_mem hR hMI, φ R, hR, ?_⟩
    rw [hconj, ← map_mul, ← map_mul, ← map_mul]
    apply congrArg φ
    change L = R * M * σ * R
    dsimp only [M]
    group

variable [LinearOrder C.unitary.W]

section Split

variable (w : C.unitary.PairedIndex) {p q : Fin n} (hpq : q.val = p.val + 1)

omit [IsTopologicalRing S] [T2Space S] [NeZero n] in
theorem splitPerm_mul_self : C.splitPerm w p q * C.splitPerm w p q = 1 := by
  funext v
  have : C.splitPerm w p q v * C.splitPerm w p q v = 1 := by
    simp only [splitPerm]
    split_ifs <;> simp
  exact this

include hpq

private theorem splitIwahori_twoCell {g : C.G} (hg : g ∈ C.finiteIwahoriRootPieces (C.splitPerm w p q)) :
    C.HasIwahoriTwoCell (C.permElement (C.isMirrorFamily_splitPerm w p q)) g := by
  let a := (C.toPi g w).val p q
  let u := C.splitEmbedding w hpq (upperRoot a)
  let s := C.permElement (C.isMirrorFamily_splitPerm w p q)
  have hu : u ∈ C.N := C.splitEmbedding_upperRoot_mem_N w hpq a
  have hcoord : (C.toPi (u⁻¹ * g) w).val p q = 0 := by
    rw [C.splitCoordinate_mul w hpq (inv_mem hu) hg.2.1, map_inv, Pi.inv_apply,
      upperUnipotent_inv_entry_adjacent (C.toPi_mem_upperUnipotent hu w) hpq,
      C.splitCoordinate_splitEmbedding]
    exact neg_add_cancel a
  have hconj : s⁻¹ * u * s ∈ C.oppositeRadical := by
    change ((C.splitRep w (p := p) (q := q)).element : C.G)⁻¹ * u *
      (C.splitRep w (p := p) (q := q)).element ∈ C.oppositeRadical
    rw [show u = C.splitEmbedding w hpq (upperRoot a) from rfl, C.splitRep_inv_conj w hpq,
      swapTwo_conj_upperRoot]
    obtain ⟨h₁, h₂⟩ := (mem_lowerUnipotent_iff _ _ _).mp (lowerRootTwo_mem_lower a)
    exact C.splitEmbedding_mem_oppositeRadical w hpq h₁ h₂
  have hgu : g = u := C.eq_of_oppositeRadical_conj
    (C.finiteIwahoriRootPieces_conj_mem_oppositeRadical (C.isMirrorFamily_splitPerm w p q)
      (C.splitPerm_mul_self w (p := p) (q := q)) hg) hconj
    ((C.splitCoordinate_eq_zero_iff w hpq (mul_mem (inv_mem hu) hg.2.1)).mp hcoord)
  have ha := ((C.mem_iwahori_iff_components g).mp hg.1 w).1
  have ha' : valuation (C.unitary.B w) a ≤ 1 :=
    (mem_integralMatrices_iff _).mp ha |>.1 p q
  let E := C.pairedIwahoriBlock (pairEmbedding p q (ne_of_adjacent hpq)) w
    (⊤ : Subgroup (GL (Fin 2) (C.unitary.B w)))
  have hc := C.finiteTwoCell_of_hom E.hom
    (fun A => E.mem_iwahori (pairEmbedding_strictMono (lt_of_adjacent hpq)) A)
    ha' (Subgroup.mem_top _) (Subgroup.mem_top _) (Subgroup.mem_top _)
  change C.HasIwahoriTwoCell (C.splitEmbedding w hpq swapTwo) u at hc
  rwa [C.splitEmbedding_swapTwo, ← hgu] at hc

variable (π : Sˣ) (hπ : ∀ w, (C.unitary.localData w).discreteValuation (C.scalar (π : S) w) =
  WithZero.exp (-1 : ℤ))

include hπ in
theorem splitIwahoriReflection_mem :
    C.permElement (C.isMirrorFamily_splitPerm w p q) ∈ C.iwahoriReflections π := by
  refine C.finiteIwahoriReflection_mem π hπ (C.isMirrorFamily_splitPerm w p q)
    (C.splitPerm_mul_self w (p := p) (q := q)) (fun g hg => C.splitIwahori_twoCell w hpq hg) ?_
  refine C.finiteOrders_of_mirrored_pair (C.isMirrorFamily_splitPerm w p q)
    (lt_of_adjacent hpq) (by rw [C.splitPerm_self, Equiv.swap_apply_left])
    (by rw [C.splitPerm_self, Equiv.swap_apply_right]) ?_
  intro v i j hij hs
  by_cases hv : v = w
  · subst v
    left
    refine ⟨rfl, ?_⟩
    by_contra h
    rw [C.splitPerm_self] at hs
    exact (swap_lt_swap_of_adjacent hpq hij h).not_gt hs
  by_cases hv' : v = C.unitary.bar w
  · subst v
    right
    refine ⟨rfl, ?_⟩
    by_contra h
    rw [C.splitPerm_bar, Equiv.swap_comm] at hs
    have hr : p.rev.val = q.rev.val + 1 := by simp only [Fin.val_rev]; omega
    exact (swap_lt_swap_of_adjacent hr hij h).not_gt hs
  rw [C.splitPerm_of_ne w p q hv hv'] at hs
  exact (hij.not_gt hs).elim

end Split

section Fixed

variable (w : C.unitary.FixedIndex)

omit [IsTopologicalRing S] [T2Space S] [NeZero n] [LinearOrder C.unitary.W] in
theorem fixedConj_continuous_symm :
    Continuous (C.unitary.fixedConj w w.property).symm := by
  have h : ⇑(C.unitary.fixedConj w w.property).symm = ⇑(C.unitary.fixedConj w w.property) :=
    funext fun a => (C.unitary.fixedConj w w.property).symm_apply_eq.mpr
      (C.unitary.fixedConj_fixedConj w w.property a).symm
  rw [h]
  exact C.unitary.fixedConj_continuous w w.property

variable (π : Sˣ) (hπ : ∀ v, (C.unitary.localData v).discreteValuation (C.scalar (π : S) v) =
  WithZero.exp (-1 : ℤ))

section Inert

variable {p q : Fin n} (hpq : q.val = p.val + 1) (hq : q < q.rev)

omit [IsTopologicalRing S] [T2Space S] [NeZero n] in
include hpq hq in
theorem inertPerm_mul_self : C.inertPerm w p q * C.inertPerm w p q = 1 := by
  funext v
  change C.inertPerm w p q v * C.inertPerm w p q v = 1
  by_cases hv : v = w
  · subst v
    rw [C.inertPerm_self]
    have hd : [p, q, q.rev, p.rev].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
        List.nodup_nil, and_true]
      exact ⟨⟨ne_of_adjacent hpq, inert_disjoint hpq hq 0 0, inert_disjoint hpq hq 0 1⟩,
        ⟨inert_disjoint hpq hq 1 0, inert_disjoint hpq hq 1 1⟩,
        Fin.rev_injective.ne (ne_of_adjacent hpq).symm⟩
    rw [(Equiv.Perm.disjoint_swap_swap hd).commute.symm.mul_mul_mul_comm]
    simp
  · rw [C.inertPerm_of_ne w p q hv, one_mul]

private theorem inertEmbedding_mem_iwahori_of_block (A : GL (Fin 2) (C.unitary.B w))
    (hint : A ∈ integralMatrices (C.unitary.B w) 2)
    (hstrict : ∀ i j, j < i → valuation (C.unitary.B w) (A.val i j) < 1) :
    C.inertEmbedding w hpq hq A ∈ C.iwahori := by
  let c := C.unitary.fixedConj w w.property
  let ι := inertLeft hpq
  let κ := inertRight hpq
  have hι : StrictMono ι := pairEmbedding_strictMono (lt_of_adjacent hpq)
  have hκ : StrictMono κ := inertRight_strictMono hpq
  let X := blockEmbed ι A
  obtain ⟨h₁, h₂⟩ := (mem_integralMatrices_iff _).mp hint
  obtain ⟨hX₁, hX₂⟩ := (mem_integralMatrices_iff _).mp (blockEmbed_mem_integralMatrices ι h₁ h₂)
  have h_inv := C.lowerIwahori_inv (w := (w : C.unitary.W)) (x := X.val) (y := (X⁻¹).val)
    (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]) hX₁ hX₂
    (C.blockEmbed_strict_lower hι hstrict)
  have hB (i j : Fin 2) (hji : j < i) :
      valuation (C.unitary.B w) ((revTwist c A).val i j) < 1 := by
    rw [revTwist_entry]
    apply (LocalField.valuation_lt_one_map_iff c (C.unitary.fixedConj_continuous w w.property)
      (C.fixedConj_continuous_symm w) _).mpr
    have ht := h_inv (ι j.rev) (ι i.rev) (hι (Fin.rev_lt_rev.mpr hji))
    change valuation (C.unitary.B w) (((blockEmbed ι A)⁻¹).val (ι j.rev) (ι i.rev)) < 1 at ht
    rwa [← map_inv, blockEmbed_apply_range] at ht
  refine C.mem_iwahori_of_component (C.twistPi_toPi_inertEmbedding w hpq hq A) (w := w) ?_ ?_
    (fun v hv _ => C.toPi_inertEmbedding_of_ne w hpq hq A hv)
  · rw [C.toPi_inertEmbedding_self]
    exact C.inertBlock_mem_integralMatrices w hpq hq hint
  · intro i j hji
    rw [C.toPi_inertEmbedding_self, C.inertBlock_apply,
      blockEmbed_mul_blockEmbed_apply (inert_disjoint hpq hq)]
    split_ifs
    · exact C.blockEmbed_strict_lower hι hstrict i j hji
    · exact C.blockEmbed_strict_lower hκ hB i j hji

include hpq hq in
private theorem inertIwahori_twoCell {g : C.G}
    (hg : g ∈ C.finiteIwahoriRootPieces (C.inertPerm w p q)) :
    C.HasIwahoriTwoCell (C.permElement (C.isMirrorFamily_inertPerm w hpq hq)) g := by
  let a := (C.toPi g w).val p q
  let u := C.inertEmbedding w hpq hq (upperRoot a)
  let s := (C.inertRep w hpq hq).element.val
  have hu : u ∈ C.N := C.inertEmbedding_upperRoot_mem_N w hpq hq a
  have hcoord : (C.toPi (u⁻¹ * g) w).val p q = 0 := by
    rw [C.inertCoordinate_mul w hpq (inv_mem hu) hg.2.1, map_inv, Pi.inv_apply,
      upperUnipotent_inv_entry_adjacent (C.toPi_mem_upperUnipotent hu w) hpq,
      C.inertCoordinate_inertEmbedding]
    exact neg_add_cancel a
  have hconj : s⁻¹ * u * s ∈ C.oppositeRadical := by
    change ((C.inertRep w hpq hq).element : C.G)⁻¹ *
      C.inertEmbedding w hpq hq (upperRoot a) * (C.inertRep w hpq hq).element ∈ C.oppositeRadical
    rw [C.inertRep_inv_conj w hpq hq, swapTwo_conj_upperRoot]
    exact C.inertEmbedding_mem_oppositeRadical w hpq hq (lowerRootTwo_mem_lower a)
  have hgu : g = u := C.eq_of_oppositeRadical_conj
    (C.finiteIwahoriRootPieces_conj_mem_oppositeRadical (C.isMirrorFamily_inertPerm w hpq hq)
      (C.inertPerm_mul_self w hpq hq) hg) hconj
    ((C.inertCoordinate_eq_zero_iff w hpq hq (mul_mem (inv_mem hu) hg.2.1)).mp hcoord)
  have ha := ((C.mem_iwahori_iff_components g).mp hg.1 w).1
  have ha' : valuation (C.unitary.B w) a ≤ 1 :=
    (mem_integralMatrices_iff _).mp ha |>.1 p q
  let D : Subgroup (GL (Fin 2) (C.unitary.B w)) := ⊤
  have hc := C.finiteTwoCell_of_hom ((C.inertEmbedding w hpq hq).comp D.subtype)
    (fun A => C.inertEmbedding_mem_iwahori_of_block w hpq hq A.val)
    ha' (Subgroup.mem_top _) (Subgroup.mem_top _) (Subgroup.mem_top _)
  change C.HasIwahoriTwoCell (C.inertEmbedding w hpq hq swapTwo) u at hc
  rwa [C.inertEmbedding_swapTwo, ← hgu] at hc

include hπ in
theorem inertIwahoriReflection_mem :
    C.permElement (C.isMirrorFamily_inertPerm w hpq hq) ∈ C.iwahoriReflections π := by
  refine C.finiteIwahoriReflection_mem π hπ (C.isMirrorFamily_inertPerm w hpq hq)
    (C.inertPerm_mul_self w hpq hq) (fun g hg => C.inertIwahori_twoCell w hpq hq hg) ?_
  refine C.finiteOrders_of_mirrored_pair (C.isMirrorFamily_inertPerm w hpq hq)
    (lt_of_adjacent hpq) (by rw [C.inertPerm_self, inertSwap_apply_p hpq hq])
    (by rw [C.inertPerm_self, inertSwap_apply_q hpq hq]) ?_
  intro v i j hij hs
  by_cases hv : v = w
  · subst v
    rw [C.inertPerm_self] at hs
    by_cases h : i = p ∧ j = q
    · exact Or.inl ⟨rfl, h⟩
    by_cases h' : i = q.rev ∧ j = p.rev
    · exact Or.inr ⟨w.property.symm, h'⟩
    exact ((inertSwap_lt hpq hq hij h h').not_gt hs).elim
  rw [C.inertPerm_of_ne w p q hv] at hs
  exact (hij.not_gt hs).elim

end Inert

section Middle

variable {p : Fin n} (hp : p.rev.val = p.val + 1)

omit [IsTopologicalRing S] [T2Space S] [NeZero n] in
theorem middlePerm_mul_self (p : Fin n) : C.middlePerm w p * C.middlePerm w p = 1 := by
  funext v
  change C.middlePerm w p v * C.middlePerm w p v = 1
  simp only [middlePerm]
  split_ifs <;> simp

include hp in
private theorem middleIwahori_twoCell {g : C.G}
    (hg : g ∈ C.finiteIwahoriRootPieces (C.middlePerm w p)) :
    C.HasIwahoriTwoCell (C.permElement (C.isMirrorFamily_middlePerm w p)) g := by
  let a := (C.toPi g w).val p p.rev
  let c := C.unitary.fixedConj w w.property
  have hs : c a = -a := C.middleCoordinate_conj w hp hg.2.1
  let U : unitaryTwo c := ⟨upperRoot a, upperRoot_mem_unitaryTwo c hs⟩
  let u := C.middleEmbedding w hp U
  let s := (C.middleRep w p).element.val
  have hu : u ∈ C.N := C.middleEmbedding_mem_N w hp (upperRoot_mem_upperUnipotent a)
  have hcoord : (C.toPi (u⁻¹ * g) w).val p p.rev = 0 := by
    rw [map_mul, Pi.mul_apply, upperUnipotent_mul_entry_adjacent
      (C.toPi_mem_upperUnipotent (inv_mem hu) w) (C.toPi_mem_upperUnipotent hg.2.1 w) hp,
      map_inv, Pi.inv_apply, upperUnipotent_inv_entry_adjacent (C.toPi_mem_upperUnipotent hu w) hp,
      C.middleCoordinate_middleEmbedding]
    exact neg_add_cancel a
  have hconj : s⁻¹ * u * s ∈ C.oppositeRadical := by
    change ((C.middleRep w p).element : C.G)⁻¹ * C.middleEmbedding w hp U *
      (C.middleRep w p).element ∈ C.oppositeRadical
    rw [C.middleRep_inv_conj w hp]
    apply C.middleEmbedding_mem_oppositeRadical
    change swapTwo⁻¹ * upperRoot a * swapTwo ∈ _
    rw [swapTwo_conj_upperRoot]
    exact lowerRootTwo_mem_lower a
  have hgu : g = u := C.eq_of_oppositeRadical_conj
    (C.finiteIwahoriRootPieces_conj_mem_oppositeRadical (C.isMirrorFamily_middlePerm w p)
      (C.middlePerm_mul_self w p) hg) hconj
    ((C.middleCoordinate_eq_zero_iff w hp (mul_mem (inv_mem hu) hg.2.1)).mp hcoord)
  have ha := ((C.mem_iwahori_iff_components g).mp hg.1 w).1
  have ha' : valuation (C.unitary.B w) a ≤ 1 :=
    (mem_integralMatrices_iff _).mp ha |>.1 p p.rev
  have hi {A : unitaryTwo c} (hint : A.val ∈ integralMatrices (C.unitary.B w) 2)
      (hstrict : ∀ i j, j < i → valuation (C.unitary.B w) (A.val.val i j) < 1) :
      C.middleEmbedding w hp A ∈ C.iwahori :=
    C.mem_iwahori_of_block (pairEmbedding_strictMono (lt_of_adjacent hp))
      (C.twistPi_toPi_middleEmbedding w hp A) (C.toPi_middleEmbedding_self w hp A)
      (fun v hv _ => C.toPi_middleEmbedding_of_ne w hp A hv) hint hstrict
  have hrec : c a⁻¹ = -(a⁻¹) := by rw [map_inv₀, hs, inv_neg]
  have hc := C.finiteTwoCell_of_hom (C.middleEmbedding w hp) (fun _ => hi)
    ha' (swapTwo_mem_unitaryTwo c) U.property (upperRoot_mem_unitaryTwo c hrec)
  change C.HasIwahoriTwoCell (C.middleEmbedding w hp (unitaryTwoSwap c)) u at hc
  rwa [C.middleEmbedding_swap, ← hgu] at hc

include hp hπ in
theorem middleIwahoriReflection_mem :
    C.permElement (C.isMirrorFamily_middlePerm w p) ∈ C.iwahoriReflections π := by
  refine C.finiteIwahoriReflection_mem π hπ (C.isMirrorFamily_middlePerm w p)
    (C.middlePerm_mul_self w p) (fun g hg => C.middleIwahori_twoCell w hp hg) ?_
  refine C.finiteOrders_of_mirrored_pair (C.isMirrorFamily_middlePerm w p)
    (lt_of_adjacent hp) (by rw [C.middlePerm_self, Equiv.swap_apply_left])
    (by rw [C.middlePerm_self, Equiv.swap_apply_right]) ?_
  intro v i j hij hs
  by_cases hv : v = w
  · subst v
    left
    refine ⟨rfl, ?_⟩
    by_contra ht
    rw [C.middlePerm_self] at hs
    exact (swap_lt_swap_of_adjacent hp hij ht).not_gt hs
  rw [C.middlePerm_of_ne w p hv] at hs
  exact (hij.not_gt hs).elim

end Middle

end Fixed

end Langlands.BaseChange.Unitary.SimilitudeModel
