import Langlands.BaseChange.Unitary.SimilitudeAffineReflection
import Langlands.BaseChange.Unitary.SimilitudeIwahoriReflection
import Langlands.BaseChange.Unitary.IwahoriTraceCorrection
import Langlands.BaseChange.Unitary.SimilitudeIwahoriBorelFactor

/-! # The affine Iwahori cells -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary.SimilitudeModel

open GeneralLinear Matrix ValuativeRel
open scoped Classical WithZero

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {n : ℕ} [NeZero n] (C : SimilitudeModel S n)

/-- Affine conjugation preserves the Iwahori bounds on a component away from
the chosen orbit, or when the lower endpoint in that component has order at least two. -/
theorem affineIwahori_conj_component (π : Sˣ)
    (hπ : ∀ v, (C.unitary.localData v).discreteValuation (C.scalar (π : S) v) =
      WithZero.exp (-1 : ℤ)) (w : C.unitary.W) {p : Fin n} (hp : p < p.rev)
    (hfirst : ∀ i, p ≤ i) {g : C.G} (hg : g ∈ C.iwahori) (v : C.unitary.W)
    (hentry : (v = w ∨ v = C.unitary.bar w) →
      (C.unitary.localData v).discreteValuation ((C.toPi g v).val p.rev p) ≤
        WithZero.exp (-2 : ℤ)) :
    let s := C.affineIwahoriReflection π w hp
    C.toPi (s⁻¹ * g * s) v ∈ integralMatrices (C.unitary.B v) n ∧
      ∀ i j, j < i → valuation (C.unitary.B v) ((C.toPi (s⁻¹ * g * s) v).val i j) < 1 := by
  suffices h : ∀ i j, (C.unitary.localData v).discreteValuation ((C.toPi g v).val i j) ≤
      WithZero.exp (-C.monomialOrder (C.affineIwahoriPerm w p)
        (C.affineIwahoriExponent w p) v i j) by
    simpa only [C.affineIwahoriReflection_inv π w hp] using
      (C.monomial_conj_component_iff π hπ (C.toPi_affineIwahoriReflection π w hp) hg v).mpr h
  have hbase := ((C.mem_iwahori_iff_bounds g).mp hg).1 v
  intro i j
  rw [C.monomialOrder_affineIwahori w hp hfirst]
  by_cases hv : v = w ∨ v = C.unitary.bar w
  · rw [ite_eq_left hv]
    by_cases hlow : i = p.rev ∧ j = p
    · rw [ite_eq_left hlow, hlow.1, hlow.2]
      exact hentry hv
    rw [ite_eq_right hlow]
    by_cases hupp : i = p ∧ j = p.rev
    · rw [ite_eq_left hupp, hupp.1, hupp.2]
      exact (hbase p p.rev).trans (WithZero.exp_le_exp.mpr (by norm_num [iwahoriOrder, hp.not_gt]))
    rw [ite_eq_right hupp]
    exact hbase i j
  rw [ite_eq_right hv]
  exact hbase i j

private theorem affine_parameter_bounds {F : Type*} [Field F]
    (v : Valuation F (WithZero (Multiplicative ℤ))) {y : Fˣ} {a : F}
    (hy : v (y : F) = WithZero.exp (-1 : ℤ)) (ha : v a ≤ WithZero.exp (-1 : ℤ)) :
    let b := (y : F)⁻¹ * (y : F)⁻¹ * a
    v b ≤ 1 ∨ ∃ h : b ≠ 0, v b⁻¹ ≤ WithZero.exp (-1 : ℤ) ∧
      v (↑(-(Units.mk0 b h * y)⁻¹) : F) = 1 := by
  let b := (y : F)⁻¹ * (y : F)⁻¹ * a
  change v b ≤ 1 ∨ _
  by_cases hb : v b ≤ 1
  · exact Or.inl hb
  have hyinv : v ((y : F)⁻¹) = WithZero.exp (1 : ℤ) := by
    rw [map_inv₀, hy, ← WithZero.exp_neg, neg_neg]
  have hle : v b ≤ WithZero.exp (1 : ℤ) := calc
    v b = (WithZero.exp (1 : ℤ) * WithZero.exp (1 : ℤ)) * v a := by
      dsimp only [b]
      rw [map_mul, map_mul, hyinv]
    _ ≤ (WithZero.exp (1 : ℤ) * WithZero.exp (1 : ℤ)) * WithZero.exp (-1 : ℤ) :=
      mul_le_mul' le_rfl ha
    _ = _ := by rw [← WithZero.exp_add, ← WithZero.exp_add]; norm_num
  have hval : v b = WithZero.exp (1 : ℤ) :=
    le_antisymm hle (le_of_not_gt fun h =>
      hb (by simpa using (le_exp_sub_one_iff_lt_exp _ 1).mpr h))
  have hne : b ≠ 0 := by
    intro h
    rw [h, map_zero] at hval
    exact WithZero.exp_pos.ne hval
  refine Or.inr ⟨hne, ?_, ?_⟩
  · rw [map_inv₀, hval, ← WithZero.exp_neg]
  · rw [Units.val_neg, Units.val_inv_eq_inv_val, Units.val_mul, Units.val_mk0,
      Valuation.map_neg, map_inv₀, map_mul, hval, hy, ← WithZero.exp_add]
    norm_num

omit [IsTopologicalRing S] [T2Space S] [NeZero n] in
private theorem strictLowerTwo {w : C.unitary.W} {A : GL (Fin 2) (C.unitary.B w)}
    (h : valuation (C.unitary.B w) (A.val 1 0) < 1) :
    ∀ i j : Fin 2, j < i → valuation (C.unitary.B w) (A.val i j) < 1 := by
  intro i j hij
  have hi : i = 1 := by omega
  have hj : j = 0 := by omega
  simpa only [hi, hj] using h

section Block

variable {w : C.unitary.W} {p : Fin n} (hp : p < p.rev)
  {D : Subgroup (GL (Fin 2) (C.unitary.B w))}
  (E : C.IwahoriBlockEmbedding w (pairEmbedding p p.rev hp.ne) D)

theorem affineIwahoriReflection_eq_block (π : Sˣ)
    (hs : affineSwapTwo (C.componentUnit π w) ∈ D) :
    E.hom ⟨_, hs⟩ = C.affineIwahoriReflection π w hp :=
  E.eq_of_selected (C.twistPi_toPi_affineIwahoriReflection π w hp)
    (fun _ hv hv' => C.toPi_affineIwahoriReflection_off π w hp (not_or.mpr ⟨hv, hv'⟩))
    (C.toPi_affineIwahoriReflection_selected π w hp (Or.inl rfl))

/-- Conjugating an integral endpoint root by the affine reflection either gives
an integral upper root or a product in the affine reflection cell. -/
theorem affineIwahori_twoCell_of_lowerRoot (π : Sˣ)
    (hπ : (C.unitary.localData w).discreteValuation (C.scalar (π : S) w) =
      WithZero.exp (-1 : ℤ)) {a : C.unitary.B w}
    (ha : (C.unitary.localData w).discreteValuation a ≤ WithZero.exp (-1 : ℤ))
    (hroot : lowerRootTwo a ∈ D)
    (hs : affineSwapTwo (C.componentUnit π w) ∈ D)
    (hrec : lowerRootTwo
      (((C.componentUnit π w : C.unitary.B w)⁻¹ *
        (C.componentUnit π w : C.unitary.B w)⁻¹ * a)⁻¹) ∈ D) :
    C.HasIwahoriTwoCell (C.affineIwahoriReflection π w hp) (E.hom ⟨_, hroot⟩) := by
  let v := (C.unitary.localData w).discreteValuation
  let y := C.componentUnit π w
  let b := (y : C.unitary.B w)⁻¹ * (y : C.unitary.B w)⁻¹ * a
  let A : D := ⟨affineSwapTwo y, hs⟩
  let L : D := ⟨lowerRootTwo a, hroot⟩
  have hbD : upperRoot b ∈ D := by
    rw [← affineSwapTwo_conj_lowerRootTwo]
    exact mul_mem (mul_mem (inv_mem hs) hroot) hs
  let B : D := ⟨upperRoot b, hbD⟩
  have hsMap : E.hom A = C.affineIwahoriReflection π w hp :=
    C.affineIwahoriReflection_eq_block hp E π hs
  have hconj : (C.affineIwahoriReflection π w hp)⁻¹ * E.hom L *
      C.affineIwahoriReflection π w hp = E.hom B := calc
    _ = E.hom (A⁻¹ * L * A) := by rw [map_mul, map_mul, map_inv, hsMap]
    _ = E.hom B := congrArg E.hom (Subtype.ext (affineSwapTwo_conj_lowerRootTwo y a))
  have hι := pairEmbedding_strictMono hp
  have hy : v (y : C.unitary.B w) = WithZero.exp (-1 : ℤ) := by
    simpa only [v, y, C.val_componentUnit] using hπ
  rcases affine_parameter_bounds v hy ha with hb | ⟨hb, hbl, hbd⟩
  · refine Or.inl (hconj.symm ▸ E.mem_iwahori hι B
      (upperRoot_mem_integralMatrices ((C.valuation_discrete_le_one w b).mp hb)) ?_)
    apply C.strictLowerTwo
    change valuation (C.unitary.B w) 0 < 1
    rw [map_zero]
    exact zero_lt_one
  · let Q : D := ⟨lowerRootTwo b⁻¹, hrec⟩
    let M : D := Q⁻¹ * B * Q⁻¹ * A⁻¹
    have hmat := upperRoot_eq_affine_cell y (b := b) hb
    have hM : M.val = twoCellDiagonal (-(Units.mk0 b hb * y)⁻¹) := by
      change (lowerRootTwo b⁻¹)⁻¹ * upperRoot b * (lowerRootTwo b⁻¹)⁻¹ *
        (affineSwapTwo y)⁻¹ = _
      rw [hmat]
      group
    have hbl' := (C.valuation_discrete_le_exp_neg_one w b⁻¹).mp hbl
    have hQ : E.hom Q ∈ C.iwahori :=
      E.mem_iwahori hι Q (lowerRootTwo_mem_integralMatrices hbl'.le) (C.strictLowerTwo hbl')
    have hMmem : E.hom M ∈ C.iwahori := by
      apply E.mem_iwahori hι M
      · rw [hM]
        exact twoCellDiagonal_mem_integralMatrices ((C.valuation_discrete_eq_one w _).mp hbd)
      · apply C.strictLowerTwo
        rw [hM]
        change valuation (C.unitary.B w) 0 < 1
        rw [map_zero]
        exact zero_lt_one
    refine Or.inr ⟨E.hom Q * E.hom M, mul_mem hQ hMmem, E.hom Q, hQ, ?_⟩
    rw [hconj, ← hsMap, ← map_mul, ← map_mul, ← map_mul]
    apply congrArg E.hom
    apply Subtype.ext
    change upperRoot b = lowerRootTwo b⁻¹ * M.val * affineSwapTwo y * lowerRootTwo b⁻¹
    rw [hM]
    simpa only [mul_assoc] using hmat

theorem lowerRoot_mem_iwahori_of_affine_bound {a : C.unitary.B w}
    (ha : (C.unitary.localData w).discreteValuation a ≤ WithZero.exp (-1 : ℤ))
    (hr : lowerRootTwo a ∈ D) :
    E.hom ⟨_, hr⟩ ∈ C.iwahori := by
  have h := (C.valuation_discrete_le_exp_neg_one w a).mp ha
  exact E.mem_iwahori (pairEmbedding_strictMono hp) ⟨_, hr⟩
    (lowerRootTwo_mem_integralMatrices h.le) (C.strictLowerTwo h)

end Block

omit [NeZero n] in
private theorem blockEmbed_lowerRoot_val {F : Type*} [Field F] {p q : Fin n} (h : p ≠ q)
    (a : F) :
    (blockEmbed (pairEmbedding p q h) (lowerRootTwo a)).val =
      1 + Matrix.single q p a := by
  let ι := pairEmbedding p q h
  ext i j
  by_cases hi : i ∈ Set.range ι
  · by_cases hj : j ∈ Set.range ι
    · obtain ⟨b, rfl⟩ := hi
      obtain ⟨c, rfl⟩ := hj
      change (blockEmbed ι (lowerRootTwo a)).val (ι b) (ι c) =
        (1 + Matrix.single q p a) (ι b) (ι c)
      rw [blockEmbed_apply_range, lowerRootTwo_val, Matrix.add_apply]
      fin_cases b <;> fin_cases c <;>
        simp [ι, h, h.symm, Matrix.one_apply]
    · have hpj : p ≠ j := fun h => hj ⟨0, h⟩
      rw [blockEmbed_apply_right _ _ _ hj, Matrix.add_apply,
        Matrix.single_apply_of_col_ne _ _ hpj, add_zero]
  · have hqi : q ≠ i := fun h => hi ⟨1, h⟩
    rw [blockEmbed_apply_left _ _ hi, Matrix.add_apply,
      Matrix.single_apply_of_row_ne hqi, add_zero]

private theorem lowerRootTwo_inv_eq {F : Type*} [Field F] (a : F) :
    (lowerRootTwo a)⁻¹ = lowerRootTwo (-a) :=
  Units.ext (lowerRootTwo_inv_val a)

section Reduction

variable {w : C.unitary.W} {p : Fin n} (hp : p < p.rev)
  {D : Subgroup (GL (Fin 2) (C.unitary.B w))}
  (E : C.IwahoriBlockEmbedding w (pairEmbedding p p.rev hp.ne) D)

/-- Every Iwahori element has an affine root piece on the left once the
lower endpoint of its opposite radical factor has been lifted. -/
theorem affineIwahori_decomp_of_endpoint_lift (π : Sˣ)
    (hπ : ∀ v, (C.unitary.localData v).discreteValuation (C.scalar (π : S) v) =
      WithZero.exp (-1 : ℤ)) (hfirst : ∀ i, p ≤ i)
    (hlift : ∀ l ∈ C.iwahori ⊓ C.oppositeRadical, ∃ a : C.unitary.B w,
      lowerRootTwo a ∈ D ∧
      (C.unitary.localData w).discreteValuation a ≤ WithZero.exp (-1 : ℤ) ∧
      (C.unitary.localData w).discreteValuation ((C.toPi l w).val p.rev p - a) ≤
        WithZero.exp (-2 : ℤ)) {g : C.G} (hg : g ∈ C.iwahori) :
    ∃ (a : C.unitary.B w) (haD : lowerRootTwo a ∈ D) (r : C.G),
      (C.unitary.localData w).discreteValuation a ≤ WithZero.exp (-1 : ℤ) ∧
      g = E.hom ⟨_, haD⟩ * r ∧
      (C.affineIwahoriReflection π w hp)⁻¹ * r * C.affineIwahoriReflection π w hp ∈ C.iwahori := by
  obtain ⟨l, hl, t, ht, u, hu, rfl⟩ := C.iwahori_factor_lower_first hg
  obtain ⟨a, haD, ha, hares⟩ := hlift l hl
  let L : D := ⟨lowerRootTwo a, haD⟩
  let l' := (E.hom L)⁻¹ * l
  let s := C.affineIwahoriReflection π w hp
  have hL : E.hom L ∈ C.iwahori := C.lowerRoot_mem_iwahori_of_affine_bound hp E ha haD
  have hl' : l' ∈ C.iwahori := mul_mem (inv_mem hL) hl.1
  have hlf := C.twistPi_toPi_of_mem_oppositeRadical hl.2
  have hsf := C.twistPi_toPi_affineIwahoriReflection π w hp
  have hfix : C.twistPi (C.toPi (s⁻¹ * l' * s)) = C.toPi (s⁻¹ * l' * s) := by
    simp only [s, l', map_mul, map_inv, hlf, hsf, E.twistFixed]
  have hpdiag : (C.toPi l w).val p p = 1 :=
    ((mem_lowerUnipotent_iff _ _ _).mp
      ((Subgroup.mem_pi _).mp ((C.mem_oppositeRadical_iff l).mp hl.2) w trivial)).2 p
  have hle : (C.toPi l' w).val p.rev p = (C.toPi l w).val p.rev p - a := by
    simp only [l', map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, E.selected]
    rw [← map_inv, Units.val_mul, lowerRootTwo_inv_eq, blockEmbed_lowerRoot_val,
      Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.single_mul_apply_same,
      hpdiag, mul_one, sub_eq_add_neg]
  have hsel := C.affineIwahori_conj_component π hπ w hp hfirst hl' w
    (fun _ => hle.symm ▸ hares)
  have hcL : s⁻¹ * l' * s ∈ C.iwahori :=
    C.mem_iwahori_of_components hfix hsel.1 hsel.2 fun v hv hv' =>
      C.affineIwahori_conj_component π hπ w hp hfirst hl' v
        (fun hor => (not_or.mpr ⟨hv, hv'⟩ hor).elim)
  have hcT : s⁻¹ * t * s ∈ C.iwahori := by
    apply (C.mem_iwahori_iff_components _).mpr
    intro v
    apply C.affineIwahori_conj_component π hπ w hp hfirst ht.1 v
    intro _
    rw [(C.mem_T_iff_toPi t).mp ht.2 v hp.ne', map_zero]
    exact zero_le
  have hcU : s⁻¹ * u * s ∈ C.iwahori := by
    apply (C.mem_iwahori_iff_components _).mpr
    intro v
    apply C.affineIwahori_conj_component π hπ w hp hfirst hu.1 v
    intro _
    have hzero := ((mem_upperUnipotent_iff _ _ _).mp (C.toPi_mem_upperUnipotent hu.2 v)).1 p.rev p hp
    change (C.toPi u v).val p.rev p = 0 at hzero
    rw [hzero, map_zero]
    exact zero_le
  refine ⟨a, haD, l' * t * u, ha, ?_, ?_⟩
  · change l * t * u = E.hom L * (l' * t * u)
    simp only [l', mul_assoc, mul_inv_cancel_left]
  · have heq : s⁻¹ * (l' * t * u) * s =
        (s⁻¹ * l' * s) * (s⁻¹ * t * s) * (s⁻¹ * u * s) := by group
    exact heq.symm ▸ mul_mem (mul_mem hcL hcT) hcU

private theorem monomial_conj_lowerRoot_mem (π : Sˣ)
    (hπ : ∀ v, (C.unitary.localData v).discreteValuation (C.scalar (π : S) v) =
      WithZero.exp (-1 : ℤ)) {m : C.G}
    {q : C.unitary.W → Equiv.Perm (Fin n)} {e : C.unitary.W → Fin n → ℤ}
    (hq : C.IsMirrorFamily q) (he : C.IsMirrorExponent e) (hm : C.toPi m = C.monomialPi π q e)
    (horder : C.monomialOrder q e w p.rev p ≤ 1) {a : C.unitary.B w}
    (haD : lowerRootTwo a ∈ D)
    (ha : (C.unitary.localData w).discreteValuation a ≤ WithZero.exp (-1 : ℤ)) :
    m * E.hom ⟨_, haD⟩ * m⁻¹ ∈ C.iwahori := by
  apply E.monomial_conj_mem_iwahori π hπ hq he hm ⟨_, haD⟩
    (C.lowerRoot_mem_iwahori_of_affine_bound hp E ha haD)
  intro i j hij hne
  change (blockEmbed (pairEmbedding p p.rev hp.ne) (lowerRootTwo a)).val i j ≠ 0 at hne
  change (C.unitary.localData w).discreteValuation
    ((blockEmbed (pairEmbedding p p.rev hp.ne) (lowerRootTwo a)).val i j) ≤ _
  rw [blockEmbed_lowerRoot_val, Matrix.add_apply, Matrix.one_apply_ne hij, zero_add] at hne ⊢
  have hend : i = p.rev ∧ j = p := by
    by_contra hn
    exact hne (Matrix.single_apply_of_ne _ _ _ _ _ (fun h => hn ⟨h.1.symm, h.2.symm⟩))
  rw [hend.1, hend.2, Matrix.single_apply_same]
  exact ha.trans (WithZero.exp_le_exp.mpr (neg_le_neg horder))

include E in
/-- An affine reflection has the compression relations when its endpoint root
parameters lift and the block contains the reciprocal lower factors. -/
theorem affineIwahoriReflection_mem_of_lift (π : Sˣ)
    (hπ : ∀ v, (C.unitary.localData v).discreteValuation (C.scalar (π : S) v) =
      WithZero.exp (-1 : ℤ)) (hfirst : ∀ i, p ≤ i)
    (hs : affineSwapTwo (C.componentUnit π w) ∈ D)
    (hrec : ∀ a : C.unitary.B w, lowerRootTwo a ∈ D → lowerRootTwo
      (((C.componentUnit π w : C.unitary.B w)⁻¹ *
        (C.componentUnit π w : C.unitary.B w)⁻¹ * a)⁻¹) ∈ D)
    (hlift : ∀ l ∈ C.iwahori ⊓ C.oppositeRadical, ∃ a : C.unitary.B w,
      lowerRootTwo a ∈ D ∧
      (C.unitary.localData w).discreteValuation a ≤ WithZero.exp (-1 : ℤ) ∧
      (C.unitary.localData w).discreteValuation ((C.toPi l w).val p.rev p - a) ≤
        WithZero.exp (-2 : ℤ)) :
    C.affineIwahoriReflection π w hp ∈ C.iwahoriReflections π := by
  let U : Set C.G := {u | ∃ (a : C.unitary.B w) (haD : lowerRootTwo a ∈ D),
    (C.unitary.localData w).discreteValuation a ≤ WithZero.exp (-1 : ℤ) ∧ u = E.hom ⟨_, haD⟩}
  refine C.mem_iwahoriReflections_of_rootPieces π
    (C.affineIwahoriReflection_mem_monomialSubgroup π w hp)
    (C.affineIwahoriReflection_mul_self π w hp) U ?_ ?_ ?_
  · intro g hg
    obtain ⟨a, haD, r, ha, hg', hr⟩ :=
      C.affineIwahori_decomp_of_endpoint_lift hp E π hπ hfirst hlift hg
    exact ⟨E.hom ⟨_, haD⟩, ⟨a, haD, ha, rfl⟩, r, hg', hr⟩
  · rintro u ⟨a, haD, ha, rfl⟩
    exact C.affineIwahori_twoCell_of_lowerRoot hp E π (hπ w) ha haD hs (hrec a haD)
  · rintro m ⟨q, e, hq, he, hm⟩
    let q' := C.affineIwahoriPerm w p
    let e' := C.affineIwahoriExponent w p
    by_cases h : C.monomialOrder q e w p.rev p ≤ 1
    · left
      rintro u ⟨a, haD, ha, rfl⟩
      exact C.monomial_conj_lowerRoot_mem hp E π hπ hq he hm h haD ha
    right
    rintro u ⟨a, haD, ha, rfl⟩
    have hq' := C.isMirrorFamily_affineIwahoriPerm w p
    have he' := C.isMirrorExponent_affineIwahoriExponent w hp.ne
    have hm' : C.toPi (m * C.affineIwahoriReflection π w hp) =
        C.monomialPi π (q * q') (fun v i => e v (q' v i) + e' v i) := by
      rw [map_mul, hm, C.toPi_affineIwahoriReflection, C.monomialPi_mul]
    apply C.monomial_conj_lowerRoot_mem hp E π hπ (hq.mul C hq') (he.mul C he' hq') hm' _ haD ha
    have hsum := C.monomialOrder_add_reverse q e w hp.ne'
    rw [C.monomialOrder_mul]
    simp only [affineIwahoriPerm, affineIwahoriExponent, true_or, ite_true, hp.ne', hp.ne,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    omega

end Reduction

theorem affineIwahoriReflection_mem_paired [LinearOrder C.unitary.W]
    (π : Sˣ) (hπ : ∀ v, (C.unitary.localData v).discreteValuation (C.scalar (π : S) v) =
      WithZero.exp (-1 : ℤ)) (w : C.unitary.PairedIndex)
    {p : Fin n} (hp : p < p.rev) (hfirst : ∀ i, p ≤ i) :
    C.affineIwahoriReflection π w hp ∈ C.iwahoriReflections π := by
  apply C.affineIwahoriReflection_mem_of_lift hp
    (C.pairedIwahoriBlock (pairEmbedding p p.rev hp.ne) w ⊤) π hπ hfirst trivial (fun _ _ => trivial)
  intro l hl
  have hb := ((C.mem_iwahori_iff_bounds l).mp hl.1).1 w p.rev p
  refine ⟨(C.toPi l w).val p.rev p, trivial, ?_, ?_⟩
  · simpa only [iwahoriOrder, ite_eq_left hp] using hb
  · simp

theorem affineIwahoriReflection_mem_fixed [LinearOrder C.unitary.W]
    (π : Sˣ) (hπ : ∀ v, (C.unitary.localData v).discreteValuation (C.scalar (π : S) v) =
      WithZero.exp (-1 : ℤ)) (w : C.unitary.FixedIndex)
    {p : Fin n} (hp : p < p.rev) (hfirst : ∀ i, p ≤ i) :
    C.affineIwahoriReflection π w hp ∈ C.iwahoriReflections π := by
  let c := C.unitary.fixedConj w w.property
  let ι := pairEmbedding p p.rev hp.ne
  have hrev : ∀ i : Fin 2, ι i.rev = (ι i).rev := by
    intro i
    fin_cases i
    · rfl
    · change p = p.rev.rev
      rw [Fin.rev_rev]
  have hπc : c (C.componentUnit π w : C.unitary.B w) = C.componentUnit π w := by
    simpa only [C.val_componentUnit] using C.fixedConj_scalar w w.property (π : S)
  apply C.affineIwahoriReflection_mem_of_lift hp (C.fixedIwahoriBlock ι w hrev) π hπ hfirst
  · exact affineSwapTwo_mem_unitaryTwo c hπc
  · intro a ha
    have hac : c a = -a := by
      have h := congrArg (fun A : GL (Fin 2) (C.unitary.B w) => A.val 1 0)
        ((mem_unitaryBlock c (lowerRootTwo a)).mp ha)
      change (revTwist c (lowerRootTwo a)).val 1 0 = (lowerRootTwo a).val 1 0 at h
      rw [revTwist_entry, lowerRootTwo_inv_val, lowerRootTwo_val] at h
      simpa [Fin.rev] using congrArg Neg.neg h
    apply lowerRootTwo_mem_unitaryTwo c
    simp only [map_inv₀, map_mul, hπc, hac, mul_neg, inv_neg]
  · intro l hl
    let v := (C.unitary.localData w).discreteValuation
    let b := (C.toPi l w).val p.rev p
    have hlin : C.toPi l w ∈ lowerUnipotent n (C.unitary.B w) :=
      (Subgroup.mem_pi _).mp ((C.mem_oppositeRadical_iff l).mp hl.2) w trivial
    have hlf := C.revTwist_toPi_fixed (C.twistPi_toPi_of_mem_oppositeRadical hl.2) w
    have hstrict (i j : Fin n) (hji : j < i) :
        v ((C.toPi l w).val i j) ≤ WithZero.exp (-1 : ℤ) := by
      simpa only [iwahoriOrder, ite_eq_left hji] using ((C.mem_iwahori_iff_bounds l).mp hl.1).1 w i j
    have hc := C.unitary.continuous_fixedConj w w.property
    have hc' := C.unitary.continuous_fixedConj_symm w w.property
    have hinv : Function.Involutive c := C.unitary.fixedConj_fixedConj w w.property
    obtain ⟨η, hη, hηc⟩ := exists_integral_trace_one c hinv hc hc' (C.unitary.unramified w w.property)
    obtain ⟨a, hac, ha⟩ := exists_skew_close c hinv hη hηc
      (lower_endpoint_trace_le c hc hc' hfirst hp hlin hlf hstrict)
    refine ⟨a, lowerRootTwo_mem_unitaryTwo c hac, ?_, ha⟩
    have hb : v b ≤ WithZero.exp (-1 : ℤ) := hstrict _ _ hp
    have hδ : v (a - b) ≤ WithZero.exp (-1 : ℤ) := by
      rw [← neg_sub b a, Valuation.map_neg]
      exact ha.trans (WithZero.exp_le_exp.mpr (by decide))
    have he : a = b + (a - b) := by ring
    conv_lhs => rw [he]
    exact (v.map_add _ _).trans (max_le hb hδ)

end Langlands.BaseChange.Unitary.SimilitudeModel
