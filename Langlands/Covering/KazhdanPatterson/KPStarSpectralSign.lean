import Langlands.Covering.KazhdanPatterson.KPStarSpectralProducts

/-! # Multiplication of spectral polynomials in the star sign -/

noncomputable section

namespace Langlands.KazhdanPatterson.BlockStar

open _root_.Polynomial LocalClassField LocalField UniqueFactorizationMonoid Classical

variable {F : Type} [Field F] [CharZero F] {P Q p q : F[X]}

private theorem nz_map {α K : Type} [Field K] {s : Multiset α} {f : α → K}
    (h : (s.map f).prod ≠ 0) {i : α} (hi : i ∈ s) : f i ≠ 0 :=
  fun he => h (Multiset.prod_eq_zero_iff.mpr (Multiset.mem_map.mpr ⟨i, hi, he⟩))

theorem map_nz {α K : Type} [Field K] {s : Multiset α} {f : α → K}
    (h : ∀ i ∈ s, f i ≠ 0) : (s.map f).prod ≠ 0 := by
  apply Multiset.prod_ne_zero
  intro he
  obtain ⟨i, hi, h0⟩ := Multiset.mem_map.mp he
  exact h i hi h0

/-- The nonvanishing needed for the spectral formula, tested over an algebraic closure. -/
structure Good (P : F[X]) : Prop where
  monic : P.Monic
  entries : ∀ a ∈ P.aroots (AlgebraicClosure F), a ≠ 0 ∧ shift P a ≠ 0

omit [CharZero F] in
theorem Good.symm (h : Good (P*Q)) : Good (Q*P) := mul_comm P Q ▸ h

omit [CharZero F] in
theorem Good.left (h : Good (P*Q)) (hp : P.Monic) (hq : Q.Monic) : Good P := by
  refine ⟨hp, fun a ha => ?_⟩
  have he := h.entries a (by rw [aroots_mul h.monic.ne_zero]; exact Multiset.mem_add.mpr (Or.inl ha))
  rw [shift_mul hp hq] at he
  exact ⟨he.1, left_ne_zero_of_mul he.2⟩

private theorem Good.root (h : Good P) (hm : p ∈ normalizedFactors P) [hi : Fact (Irreducible p)] :
    AdjoinRoot.root p ≠ 0 ∧ shift P (AdjoinRoot.root p) ≠ 0 := by
  let : FiniteDimensional F (AdjoinRoot p) := (AdjoinRoot.powerBasis hi.out.ne_zero).finite
  let τ : AdjoinRoot p →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  have hd := ((Polynomial.mem_normalizedFactors_iff h.monic.ne_zero).mp hm).2.2
  have he := h.entries (τ (AdjoinRoot.root p)) (mem_aroots.mpr ⟨h.monic.ne_zero,
    by obtain ⟨r, hr⟩ := hd; rw [hr, map_mul, AdjoinRoot.aeval_algHom_eq_zero, zero_mul]⟩)
  have hh : τ (shift P (AdjoinRoot.root p)) = shift P (τ (AdjoinRoot.root p)) := by
    simp only [shift, map_mul, map_pow, map_neg, map_one, ← aeval_algHom_apply]
  rw [← hh] at he
  exact ⟨fun hz => he.1 (by rw [hz, map_zero]), fun hz => he.2 (by rw [hz, map_zero])⟩

private theorem Good.mixed (h : Good (P*Q)) (hp : P.Monic) (hq : Q.Monic)
    (hm : p ∈ normalizedFactors P) (hn : q ∈ normalizedFactors Q) [Fact (Irreducible p)] :
    shift q (AdjoinRoot.root p) ≠ 0 := by
  have he := (h.root (p := p) (by
    rw [normalizedFactors_mul hp.ne_zero hq.ne_zero]; exact Multiset.mem_add.mpr (Or.inl hm))).2
  rw [shift_mul hp hq, shift_prod hq] at he
  exact nz_map (right_ne_zero_of_mul he) hn

private theorem Good.root_ne (h : Good P) (hm : p ∈ normalizedFactors P) : rootNorm p ≠ 0 := by
  have hi := (prime_of_normalized_factor _ hm).irreducible
  let : Fact (Irreducible p) := ⟨hi⟩
  let : FiniteDimensional F (AdjoinRoot p) := (AdjoinRoot.powerBasis hi.ne_zero).finite
  rw [rootNorm, dite_eq_left hi]
  exact Algebra.norm_ne_zero_iff.mpr (h.root hm).1

private theorem Good.sum_ne (h : Good (P*Q)) (hp : P.Monic) (hq : Q.Monic)
    (hm : p ∈ normalizedFactors P) (hn : q ∈ normalizedFactors Q) : sumNorm p q ≠ 0 := by
  have hi := (prime_of_normalized_factor _ hm).irreducible
  let : Fact (Irreducible p) := ⟨hi⟩
  let : FiniteDimensional F (AdjoinRoot p) := (AdjoinRoot.powerBasis hi.ne_zero).finite
  rw [sumNorm, dite_eq_left hi]
  exact Algebra.norm_ne_zero_iff.mpr (h.mixed hp hq hm hn)

/-- Contribution of one irreducible factor to evaluation of the other polynomial. -/
def mixed (p q : F[X]) : ℤˣ :=
  if hi : Irreducible p then
    haveI : Fact (Irreducible p) := ⟨hi⟩
    symbol (AdjoinRoot.root p) (shift q (AdjoinRoot.root p))
  else 1

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem symbol_multiset {α : Type} (s : Multiset α) (a : F) (b : α → F) (ha : a ≠ 0)
    (hb : ∀ i ∈ s, b i ≠ 0) : symbol a (s.map b).prod = (s.map fun i => symbol a (b i)).prod := by
  induction s using Multiset.induction with
  | empty => simp [symbol, show ∃ x y : F, x^2 - a*y^2 = 1 from ⟨1, 0, by simp⟩]
  | cons i s ih =>
    have h := fun j (hj : j ∈ s) => hb j (Multiset.mem_cons_of_mem hj)
    rw [Multiset.map_cons, Multiset.prod_cons, symbol_mul _ _ _ ha (hb i (by simp)) (map_nz h),
      ih h, Multiset.map_cons, Multiset.prod_cons]

private theorem mixed_pair (h : Good (P*Q)) (hp : P.Monic) (hq : Q.Monic)
    (hm : p ∈ normalizedFactors P) (hn : q ∈ normalizedFactors Q) :
    mixed p q * mixed q p * symbol (-1 : F) (sumNorm p q) = symbol (rootNorm p) (rootNorm q) := by
  obtain ⟨hi, hpm, -⟩ := (Polynomial.mem_normalizedFactors_iff hp.ne_zero).mp hm
  obtain ⟨hj, hqm, -⟩ := (Polynomial.mem_normalizedFactors_iff hq.ne_zero).mp hn
  let : Fact (Irreducible p) := ⟨hi⟩
  let : Fact (Irreducible q) := ⟨hj⟩
  let : FiniteDimensional F (AdjoinRoot p) := (AdjoinRoot.powerBasis hi.ne_zero).finite
  let : FiniteDimensional F (AdjoinRoot q) := (AdjoinRoot.powerBasis hj.ne_zero).finite
  simp only [mixed, rootNorm, sumNorm, dite_eq_left hi, dite_eq_left hj]
  exact tensor_symbol _ _ p q (charpoly_root hpm) (charpoly_root hqm)
    ((h.left hp hq).root hm).1 ((h.symm.left hq hp).root hn).1
    (h.mixed hp hq hm hn) (h.symm.mixed hq hp hn hm)

private theorem factor (h : Good P) (hm : p ∈ normalizedFactors P) [hi : Fact (Irreducible p)] :
    kpStarSignFactor P.natDegree P p = symbol (AdjoinRoot.root p)
      (shift P (AdjoinRoot.root p) / (2 * AdjoinRoot.root p)) := by
  let : FiniteDimensional F (AdjoinRoot p) := (AdjoinRoot.powerBasis hi.out.ne_zero).finite
  let := FiniteExtension.normedField F (AdjoinRoot p)
  let := FiniteExtension.valuativeRel F (AdjoinRoot p)
  have := FiniteExtension.isLocalField F (AdjoinRoot p)
  have := charZero_of_injective_algebraMap (algebraMap F (AdjoinRoot p)).injective
  obtain ⟨ha, hy⟩ := h.root hm
  have hz := div_ne_zero hy (mul_ne_zero two_ne_zero ha)
  rw [kpStarSignFactor, dite_eq_left hi.out]
  exact (dite_eq_left ⟨ha, hz⟩).trans (symbol_units (Units.mk0 _ ha) (Units.mk0 _ hz)).symm

private theorem factor_mul (h : Good (P*Q)) (hp : P.Monic) (hq : Q.Monic)
    (hm : p ∈ normalizedFactors P) :
    kpStarSignFactor (P*Q).natDegree (P*Q) p = kpStarSignFactor P.natDegree P p *
      ((normalizedFactors Q).map (mixed p)).prod := by
  have hi := (prime_of_normalized_factor _ hm).irreducible
  let : Fact (Irreducible p) := ⟨hi⟩
  let : FiniteDimensional F (AdjoinRoot p) := (AdjoinRoot.powerBasis hi.ne_zero).finite
  let := FiniteExtension.normedField F (AdjoinRoot p)
  let := FiniteExtension.valuativeRel F (AdjoinRoot p)
  have := FiniteExtension.isLocalField F (AdjoinRoot p)
  have := charZero_of_injective_algebraMap (algebraMap F (AdjoinRoot p)).injective
  have hm' : p ∈ normalizedFactors (P*Q) := by
    rw [normalizedFactors_mul hp.ne_zero hq.ne_zero]; exact Multiset.mem_add.mpr (Or.inl hm)
  obtain ⟨ha, hy⟩ := (h.left hp hq).root hm
  have hn := fun q (hq' : q ∈ normalizedFactors Q) => h.mixed hp hq hm hq'
  rw [factor h hm', factor (h.left hp hq) hm, shift_mul hp hq, mul_div_right_comm,
    shift_prod hq, symbol_mul _ _ _ ha (div_ne_zero hy (mul_ne_zero two_ne_zero ha)) (map_nz hn),
    symbol_multiset _ _ _ ha hn]
  congr 1
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun q _ => by rw [mixed, dite_eq_left hi])

/-- The part of the sign contributed by the spectral fields. -/
def factors (P : F[X]) := ((normalizedFactors P).map (kpStarSignFactor P.natDegree P)).prod

private def mixedProd (P Q : F[X]) := ((normalizedFactors P).map fun p =>
  ((normalizedFactors Q).map (mixed p)).prod).prod

private theorem factors_mul (h : Good (P*Q)) (hp : P.Monic) (hq : Q.Monic) :
    factors (P*Q) = factors P * mixedProd P Q * (factors Q * mixedProd Q P) := by
  unfold factors mixedProd
  rw [normalizedFactors_mul hp.ne_zero hq.ne_zero, Multiset.map_add, Multiset.prod_add,
    ← Multiset.prod_map_mul, ← Multiset.prod_map_mul]
  refine congrArg₂ (· * ·) (congrArg Multiset.prod (Multiset.map_congr rfl fun p hm =>
    factor_mul h hp hq hm)) ?_
  rw [mul_comm P Q]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun q hn => factor_mul h.symm hq hp hn)

private theorem mixedProd_eq (h : Good (P*Q)) (hp : P.Monic) (hq : Q.Monic) :
    mixedProd P Q * mixedProd Q P * symbol (-1 : F) (cross P Q) =
      symbol (detRoots P) (detRoots Q) := by
  have ha := fun p (hm : p ∈ normalizedFactors P) => (h.left hp hq).root_ne hm
  have hb := fun q (hn : q ∈ normalizedFactors Q) => (h.symm.left hq hp).root_ne hn
  have hs := fun p (hm : p ∈ normalizedFactors P) =>
    map_nz fun q (hn : q ∈ normalizedFactors Q) => h.sum_ne hp hq hm hn
  unfold mixedProd cross detRoots
  rw [symbol_comm (map_nz ha) (map_nz hb), symbol_multiset _ _ _ (map_nz hb) ha,
    symbol_multiset _ _ _ (by simp) hs, Multiset.prod_map_prod_map (normalizedFactors Q),
    ← Multiset.prod_map_mul, ← Multiset.prod_map_mul]
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro p hm
  rw [symbol_comm (map_nz hb) (ha p hm), symbol_multiset _ _ _ (ha p hm) hb,
    symbol_multiset _ _ _ (by simp) (fun q hn => h.sum_ne hp hq hm hn),
    ← Multiset.prod_map_mul, ← Multiset.prod_map_mul]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun q hn => mixed_pair h hp hq hm hn)

/-- The three quantities attached to a block. The root-sum product is compared
in an algebraic closure, while the symbol is computed over the base field. -/
structure Spectral (P : F[X]) (d : Fˣ) (u : ℤˣ) : Prop where
  monic : P.Monic
  det : detRoots P = (d : F)
  sign : ∃ R : F, R ≠ 0 ∧ algebraMap F (AlgebraicClosure F) R =
    pairs (· + ·) add_comm (P.aroots (AlgebraicClosure F)) ∧ u = factors P * symbol (-1 : F) R

theorem Spectral.unique {d e : Fˣ} {u v : ℤˣ} (h : Spectral P d u) (k : Spectral P e v) : u = v := by
  obtain ⟨R, -, hR, rfl⟩ := h.sign
  obtain ⟨S, -, hS, rfl⟩ := k.sign
  rw [(algebraMap F (AlgebraicClosure F)).injective (hR.trans hS.symm)]

theorem Spectral.mul {d e : Fˣ} {u v : ℤˣ} (h : Spectral P d u) (k : Spectral Q e v)
    (hg : Good (P*Q)) : Spectral (P*Q) (d*e) (u*v*hilbertSymbol F d e) := by
  have hp := h.monic
  have hq := k.monic
  refine ⟨hp.mul hq, ?_, ?_⟩
  · rw [detRoots, normalizedFactors_mul hp.ne_zero hq.ne_zero, Multiset.map_add, Multiset.prod_add]
    exact congrArg₂ (· * ·) h.det k.det
  obtain ⟨R, hr, hR, rfl⟩ := h.sign
  obtain ⟨S, hs, hS, rfl⟩ := k.sign
  have hc : cross P Q ≠ 0 := map_nz fun _ hm => map_nz fun _ hn => hg.sum_ne hp hq hm hn
  refine ⟨R*S*cross P Q, mul_ne_zero (mul_ne_zero hr hs) hc, ?_, ?_⟩
  · rw [map_mul, map_mul, hR, hS, map_cross hp hq, aroots_mul hg.monic.ne_zero, pairs_add]
  · have hm := mixedProd_eq hg hp hq
    rw [h.det, k.det, symbol_units] at hm
    rw [← hm, factors_mul hg hp hq, symbol_mul _ _ _ (by simp) (mul_ne_zero hr hs) hc,
      symbol_mul _ _ _ (by simp) hr hs]
    ac_rfl

theorem Spectral.one : Spectral (1 : F[X]) 1 1 := by
  refine ⟨monic_one, by simp [detRoots], 1, one_ne_zero, ?_, ?_⟩
  · rw [aroots_def, Polynomial.map_one, roots_one, map_one]
    rfl
  · simp [factors, symbol]
    exact ⟨1, 0, by simp⟩

theorem spectral_prod {ι : Type} (s : Finset ι) (P : ι → F[X]) (d : ι → Fˣ) (u : ι → ℤˣ)
    (h : ∀ i, Spectral (P i) (d i) (u i)) (hg : Good (∏ i ∈ s, P i)) :
    Spectral (∏ i ∈ s, P i) (∏ i ∈ s, d i) ((∏ i ∈ s, u i) *
      pairs (fun a b : Fˣ => hilbertSymbol F a b) hilbertSymbol_comm (s.val.map d)) := by
  induction s using Finset.induction_on with
  | empty => simpa [pairs, Multiset.recOn_0] using (Spectral.one (F := F))
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi] at hg
    have hs : (∏ j ∈ s, P j).Monic := monic_prod_of_monic _ _ fun j _ => (h j).monic
    have ht := (h i).mul (ih (hg.symm.left hs (h i).monic)) hg
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.prod_insert hi,
      Finset.insert_val_of_notMem hi, Multiset.map_cons, pairs_cons, Multiset.map_map]
    rw [map_prod, Finset.prod_eq_multiset_prod s (fun j => hilbertSymbol F (d i) (d j))] at ht
    convert ht using 1
    dsimp only [Function.comp_def]
    ac_rfl

end Langlands.KazhdanPatterson.BlockStar
