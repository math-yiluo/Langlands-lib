import Langlands.BaseChange.Unitary.SimilitudeFiniteIwahoriTwoCells
import Langlands.BaseChange.Unitary.IwahoriThreeCell
import Langlands.BaseChange.Unitary.IwahoriUpperBlock

/-! # The finite Iwahori reflection at the middle triple -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary.SimilitudeModel

open GeneralLinear Matrix ValuativeRel
open scoped WithZero

variable {n : ℕ} {p : Fin n} (hp : p.rev.val = p.val + 2)

/-- The three consecutive coordinates about the middle coordinate. -/
def middleTriple : Fin 3 ↪ Fin n where
  toFun i := ⟨p.val + i.val, by have := p.rev.isLt; omega⟩
  inj' a b h := Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)

theorem middleTriple_strictMono : StrictMono (middleTriple hp) := by
  intro i j h
  change p.val + i.val < p.val + j.val
  exact Nat.add_lt_add_left h _

private theorem middleTriple_zero : middleTriple hp 0 = p := Fin.ext (Nat.add_zero _)

private theorem middleTriple_two : middleTriple hp 2 = p.rev := Fin.ext hp.symm

private theorem middleTriple_rev (i : Fin 3) : middleTriple hp i.rev = (middleTriple hp i).rev := by
  apply Fin.ext
  rw [Fin.val_rev]
  change p.val + i.rev.val = n - (p.val + i.val + 1)
  have hp' := hp
  rw [Fin.val_rev] at hp'
  simp only [Fin.val_rev]
  omega

private theorem mem_middleTriple_range (i : Fin n) :
    i ∈ Set.range (middleTriple hp) ↔ p ≤ i ∧ i ≤ p.rev := by
  constructor
  · rintro ⟨a, rfl⟩
    change p.val ≤ p.val + a.val ∧ p.val + a.val ≤ p.rev.val
    have := a.isLt
    omega
  · rintro ⟨h₁, h₂⟩
    change p.val ≤ i.val at h₁
    change i.val ≤ p.rev.val at h₂
    refine ⟨⟨i.val - p.val, by omega⟩, Fin.ext ?_⟩
    change p.val + (i.val - p.val) = i.val
    omega

private theorem middleTriple_interval (a b : Fin 3) (i : Fin n)
    (ha : middleTriple hp a ≤ i) (hb : i ≤ middleTriple hp b) :
    i ∈ Set.range (middleTriple hp) := by
  have ha' := (mem_middleTriple_range hp (middleTriple hp a)).mp ⟨a, rfl⟩
  have hb' := (mem_middleTriple_range hp (middleTriple hp b)).mp ⟨b, rfl⟩
  exact (mem_middleTriple_range hp i).mpr ⟨ha'.1.trans ha, hb.trans hb'.2⟩

private theorem middleTriple_swap (i : Fin 3) :
    Equiv.swap p p.rev (middleTriple hp i) = middleTriple hp i.rev := by
  fin_cases i
  · change Equiv.swap p p.rev (middleTriple hp 0) = middleTriple hp 2
    rw [middleTriple_zero, middleTriple_two, Equiv.swap_apply_left]
  · change Equiv.swap p p.rev (middleTriple hp 1) = middleTriple hp 1
    apply Equiv.swap_apply_of_ne_of_ne
    · intro he
      have h := congrArg Fin.val he
      change p.val + 1 = p.val at h
      omega
    · intro he
      have h := congrArg Fin.val he
      change p.val + 1 = p.rev.val at h
      omega
  · change Equiv.swap p p.rev (middleTriple hp 2) = middleTriple hp 0
    rw [middleTriple_two, middleTriple_zero, Equiv.swap_apply_right]

private theorem middleTriple_swap_of_notMem {i : Fin n}
    (hi : i ∉ Set.range (middleTriple hp)) : Equiv.swap p p.rev i = i :=
  Equiv.swap_apply_of_ne_of_ne (fun h => hi ⟨0, (middleTriple_zero hp).trans h.symm⟩)
    (fun h => hi ⟨2, (middleTriple_two hp).trans h.symm⟩)

private theorem middleTriple_swap_inversion {i j : Fin n} (hij : i < j)
    (hs : Equiv.swap p p.rev j < Equiv.swap p p.rev i) :
    i ∈ Set.range (middleTriple hp) ∧ j ∈ Set.range (middleTriple hp) := by
  rw [mem_middleTriple_range, mem_middleTriple_range]
  simp only [Equiv.swap_apply_def] at hs
  split_ifs at hs <;> simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff] at * <;> omega

private theorem blockEmbed_middleTriple_weylLong {F : Type*} [CommRing F] :
    blockEmbed (middleTriple hp) (weylLong 3 F) = permutation n F (Equiv.swap p p.rev) := by
  apply Units.ext
  ext i j
  rw [permutation_entry]
  by_cases hj : j ∈ Set.range (middleTriple hp)
  · obtain ⟨b, rfl⟩ := hj
    rw [middleTriple_swap]
    by_cases hi : i ∈ Set.range (middleTriple hp)
    · obtain ⟨a, rfl⟩ := hi
      rw [blockEmbed_apply_range, weylLong_entry]
      simp
    · rw [blockEmbed_apply_left _ _ hi,
        Matrix.one_apply_ne (fun h => hi ⟨b, h.symm⟩),
        ite_eq_right (fun h => hi ⟨b.rev, h⟩)]
  · rw [blockEmbed_apply_right _ _ _ hj, middleTriple_swap_of_notMem hp hj, Matrix.one_apply]
    simp [eq_comm]

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  [NeZero n] (C : SimilitudeModel S n) [LinearOrder C.unitary.W] (w : C.unitary.FixedIndex)

omit [IsTopologicalRing S] [T2Space S] [NeZero n] in
private theorem middleTriple_inversions (v : C.unitary.W) (i j : Fin n) (hij : i < j)
    (hs : C.middlePerm w p v j < C.middlePerm w p v i) :
    v = w ∧ i ∈ Set.range (middleTriple hp) ∧ j ∈ Set.range (middleTriple hp) := by
  by_cases hv : v = w
  · subst v
    rw [C.middlePerm_self] at hs
    exact ⟨rfl, middleTriple_swap_inversion hp hij hs⟩
  rw [C.middlePerm_of_ne w p hv] at hs
  exact (hij.not_gt hs).elim

include hp in
private theorem middleTriple_twoCell {g : C.G}
    (hg : g ∈ C.finiteIwahoriRootPieces (C.middlePerm w p)) :
    C.HasIwahoriTwoCell (C.permElement (C.isMirrorFamily_middlePerm w p)) g := by
  let F := C.unitary.B w
  let c := C.unitary.fixedConj w w.property
  let D := unitaryBlock 3 c
  let ι := middleTriple hp
  let E := C.fixedIwahoriBlock ι w (middleTriple_rev hp)
  let R := upperBlock (R := F) ι (middleTriple_strictMono hp) (middleTriple_interval hp)
  let u : upperUnipotent n F := ⟨C.toPi g w, C.toPi_mem_upperUnipotent hg.2.1 w⟩
  let A := R u
  have hfg := C.twistPi_toPi_of_mem_N hg.2.1
  have hA : revTwist c A.val = A.val := by
    rw [upperBlock_revTwist ι (middleTriple_strictMono hp) (middleTriple_interval hp)
      c (middleTriple_rev hp)]
    exact congrArg (fun x : upperUnipotent n F => (R x).val)
      (Subtype.ext (C.revTwist_toPi_fixed hfg w))
  let U : D := ⟨A.val, hA⟩
  let Q : D := ⟨weylLong 3 F, revTwist_weylLong_three c⟩
  have hU : E.hom U = g := by
    refine E.eq_of_selected hfg (fun v hv _ => ?_) ?_
    · apply Units.ext
      ext i j
      by_cases h : i = j
      · subst j
        rw [Units.val_one, Matrix.one_apply_eq]
        exact (C.toPi_mem_upperUnipotent hg.2.1 v).2 i
      · rw [Units.val_one, Matrix.one_apply_ne h]
        by_contra hn
        obtain ⟨hij, hs⟩ := C.finiteIwahoriRootPieces_support hg v h hn
        exact hv (C.middleTriple_inversions hp w v i j hij hs).1
    · apply Units.ext
      ext i j
      by_cases hi : i ∈ Set.range ι
      · by_cases hj : j ∈ Set.range ι
        · obtain ⟨a, rfl⟩ := hi
          obtain ⟨b, rfl⟩ := hj
          rw [blockEmbed_apply_range]
          rfl
        · have h : i ≠ j := fun h => hj (h ▸ hi)
          rw [blockEmbed_apply_right _ _ _ hj, Matrix.one_apply_ne h]
          by_contra hn
          obtain ⟨hij, hs⟩ := C.finiteIwahoriRootPieces_support hg w h hn
          exact hj (C.middleTriple_inversions hp w w i j hij hs).2.2
      · rw [blockEmbed_apply_left _ _ hi]
        by_cases h : i = j
        · subst j
          rw [Matrix.one_apply_eq]
          exact (C.toPi_mem_upperUnipotent hg.2.1 w).2 i
        · rw [Matrix.one_apply_ne h]
          by_contra hn
          obtain ⟨hij, hs⟩ := C.finiteIwahoriRootPieces_support hg w h hn
          exact hi (C.middleTriple_inversions hp w w i j hij hs).2.1
  let s := C.permElement (C.isMirrorFamily_middlePerm w p)
  have hQ : E.hom Q = s := by
    refine E.eq_of_selected (C.twistPi_toPi_permElement _) (fun v hv _ => ?_) ?_
    · rw [C.toPi_permElement, permPi, C.middlePerm_of_ne w p hv, map_one]
    · rw [C.toPi_permElement, permPi, C.middlePerm_self]
      exact (blockEmbed_middleTriple_weylLong hp).symm
  let L : D := Q * U * Q
  have hconj : s⁻¹ * g * s = E.hom L := by
    have hQinv : Q⁻¹ = Q := Subtype.ext (weylLong_inv 3 F)
    rw [← hQ, ← hU, ← map_inv, hQinv, ← map_mul, ← map_mul]
  have hAi : A.val ∈ integralMatrices F 3 := by
    obtain ⟨h₁, h₂⟩ := (mem_integralMatrices_iff _).mp ((C.mem_iwahori_iff_components g).mp hg.1 w).1
    rw [mem_integralMatrices_iff]
    refine ⟨fun i j => h₁ (ι i) (ι j), fun i j => ?_⟩
    change valuation F (((R u).val⁻¹).val i j) ≤ 1
    rw [← Subgroup.coe_inv, ← map_inv]
    exact h₂ (ι i) (ι j)
  have hQi : Q.val ∈ integralMatrices F 3 := by
    change weylLong 3 F ∈ integralMatrices F 3
    rw [mem_integralMatrices_iff, weylLong_inv]
    have hb (i j : Fin 3) : valuation F (weylLong 3 F i j) ≤ 1 := by
      rw [weylLong_entry]
      split_ifs <;> simp
    exact ⟨hb, hb⟩
  have hLi : L.val ∈ integralMatrices F 3 :=
    (integralMatrices F 3).mul_mem ((integralMatrices F 3).mul_mem hQi hAi) hQi
  have hLl : L.val ∈ lowerUnipotent 3 F := by
    obtain ⟨h₁, h₂⟩ := (mem_upperUnipotent_iff 3 F A.val).mp A.property
    rw [mem_lowerUnipotent_iff]
    refine ⟨fun i j h => ?_, fun i => ?_⟩
    · change (weylLong 3 F * A.val * weylLong 3 F) i j = 0
      rw [weylLong_conjugate_entry]
      exact h₁ _ _ (Fin.rev_lt_rev.mpr h)
    · change (weylLong 3 F * A.val * weylLong 3 F) i i = 1
      rw [weylLong_conjugate_entry]
      exact h₂ _
  have hc := C.unitary.fixedConj_continuous w w.property
  have hcs := C.fixedConj_continuous_symm w
  rcases lowerUnitaryThree_twoCell c (LocalField.valuation_lt_one_map_iff c hc hcs)
    (LocalField.valuation_le_one_map_iff c hc hcs) hLl L.property hLi with
    hsmall | ⟨l, d, r, hlu, hdD, hru, hli, hdi, hri, hlf, hdf, hrf, he⟩
  · exact Or.inl (hconj.symm ▸ E.mem_iwahori (middleTriple_strictMono hp) L hLi hsmall)
  · let l' : D := ⟨l, hlf⟩
    let d' : D := ⟨d, hdf⟩
    let r' : D := ⟨r, hrf⟩
    have hI {B : D} (hint : B.val ∈ integralMatrices F 3)
        (hz : ∀ i j, j < i → B.val.val i j = 0) : E.hom B ∈ C.iwahori := by
      apply E.mem_iwahori (middleTriple_strictMono hp) B hint
      intro i j hij
      rw [hz i j hij, map_zero]
      exact zero_lt_one
    refine Or.inr ⟨E.hom l' * E.hom d', mul_mem (hI hli hlu.1)
      (hI hdi fun _ _ h => hdD h.ne'), E.hom r', hI hri hru.1, ?_⟩
    change s⁻¹ * g * s = E.hom l' * E.hom d' * s * E.hom r'
    rw [hconj, ← hQ, ← map_mul, ← map_mul, ← map_mul]
    apply congrArg E.hom
    apply Subtype.ext
    change L.val = l * d * weylLong 3 F * r
    simpa only [mul_assoc] using he

omit [IsTopologicalRing S] [T2Space S] [NeZero n] [LinearOrder C.unitary.W] in
private theorem monomialOrder_le_zero_trans (p' : C.unitary.W → Equiv.Perm (Fin n))
    (e : C.unitary.W → Fin n → ℤ) (v : C.unitary.W) {i j k : Fin n}
    (h₁ : C.monomialOrder p' e v i j ≤ 0) (h₂ : C.monomialOrder p' e v j k ≤ 0) :
    C.monomialOrder p' e v i k ≤ 0 := by
  rw [C.monomialOrder_le_iff_score_nonneg] at h₁ h₂ ⊢
  have h := C.monomialScore_add p' e v 0 0 i j k
  rw [add_zero] at h
  rw [h]
  exact add_nonneg h₁ h₂

variable (π : Sˣ) (hπ : ∀ v, (C.unitary.localData v).discreteValuation (C.scalar (π : S) v) =
  WithZero.exp (-1 : ℤ))

include hp hπ in
theorem middleTripleIwahoriReflection_mem :
    C.permElement (C.isMirrorFamily_middlePerm w p) ∈ C.iwahoriReflections π := by
  refine C.finiteIwahoriReflection_mem π hπ (C.isMirrorFamily_middlePerm w p)
    (C.middlePerm_mul_self w p) (fun g hg => C.middleTriple_twoCell hp w hg) ?_
  intro p' e hpm hem
  let ι := middleTriple hp
  have hm (i j : Fin 3) : C.monomialOrder p' e w (ι j.rev) (ι i.rev) =
      C.monomialOrder p' e w (ι i) (ι j) := by
    have h := C.monomialOrder_mirror hpm hem w (ι i) (ι j)
    rw [w.property] at h
    rw [middleTriple_rev, middleTriple_rev]
    exact h
  have hm₁ : C.monomialOrder p' e w (ι 1) (ι 2) = C.monomialOrder p' e w (ι 0) (ι 1) := hm 0 1
  have hm₂ : C.monomialOrder p' e w (ι 2) (ι 1) = C.monomialOrder p' e w (ι 1) (ι 0) := hm 1 0
  have hs : C.monomialOrder p' e w (ι 0) (ι 1) + C.monomialOrder p' e w (ι 1) (ι 0) = 1 :=
    C.monomialOrder_add_reverse p' e w (ι.injective.ne (by decide))
  by_cases h : C.monomialOrder p' e w (ι 0) (ι 1) ≤ 0
  · have h₁₂ := hm₁.trans_le h
    have h₀₂ := C.monomialOrder_le_zero_trans p' e w h h₁₂
    refine Or.inl fun v i j hij hinv => ?_
    obtain ⟨rfl, ⟨a, rfl⟩, ⟨b, rfl⟩⟩ := C.middleTriple_inversions hp w v i j hij hinv
    have hab := (middleTriple_strictMono hp).lt_iff_lt.mp hij
    fin_cases a <;> fin_cases b <;> first | exact h | exact h₁₂ | exact h₀₂ | norm_num at hab
  · have h₁₀ : C.monomialOrder p' e w (ι 1) (ι 0) ≤ 0 := by omega
    have h₂₁ := hm₂.trans_le h₁₀
    have h₂₀ := C.monomialOrder_le_zero_trans p' e w h₂₁ h₁₀
    refine Or.inr fun v i j hij hinv => ?_
    obtain ⟨rfl, ⟨a, rfl⟩, ⟨b, rfl⟩⟩ := C.middleTriple_inversions hp w v i j hij hinv
    have hab := (middleTriple_strictMono hp).lt_iff_lt.mp hij
    rw [C.middlePerm_self, middleTriple_swap, middleTriple_swap]
    fin_cases a <;> fin_cases b <;> first | exact h₁₀ | exact h₂₁ | exact h₂₀ | norm_num at hab

end Langlands.BaseChange.Unitary.SimilitudeModel
