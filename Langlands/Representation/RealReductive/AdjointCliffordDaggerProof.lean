import Langlands.Representation.RealReductive.AdjointCliffordDaggerStatement
import Langlands.Representation.RealReductive.IwasawaHeightFlow
import Langlands.LinearAlgebra.CliffordEvenCentralizer
import Langlands.LinearAlgebra.QuadraticWittExtension

/-! # The trace-positive involution of the adjoint Clifford algebra -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Shimura CliffordAlgebra QuadraticMap Langlands.QuadraticForm

universe u v

section Clifford

variable {V : Type u} [AddCommGroup V] [Module ℝ V] (Q : QuadraticForm ℝ V)

private theorem liftDagger (J : V →ₗ[ℝ] V) (hs : ∀ x, Q (J x) = Q x)
    (hi : Function.Involutive J) :
    ∃ d : AlgebraInvolution ℝ (CliffordAlgebra Q), ∀ x, d (ι Q x) = ι Q (J x) := by
  let j : Q →qᵢ Q := ⟨J, hs⟩
  let D := reverse.comp (CliffordAlgebra.map j).toLinearMap
  have hι (x : V) : D (ι Q x) = ι Q (J x) := by
    change reverse (CliffordAlgebra.map j (ι Q x)) = _
    rw [map_apply_ι, reverse_ι]
    rfl
  have hm (x y) : D (x * y) = D y * D x := by
    simp only [D, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, reverse.map_mul]
  have hone : D 1 = 1 := by simp [D]
  refine ⟨⟨D, hone, hm, ?_⟩, hι⟩
  intro x
  induction x using CliffordAlgebra.induction with
  | algebraMap r => rw [Algebra.algebraMap_eq_smul_one, map_smul, hone, map_smul, hone]
  | ι x => rw [hι, hι, hi x]
  | mul x y hx hy => rw [hm, hm, hx, hy]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

variable {I : Type v} (b : Module.Basis I ℝ V) (d : AlgebraInvolution ℝ (CliffordAlgebra Q))
  (hd : ∀ i, ∃ r : ℝ, d (ι Q (b i)) = r • ι Q (b i) ∧ 0 < r * Q (b i))

include hd in
private theorem dagger_product (l : List I) :
    let x := (l.map (fun i => ι Q (b i))).prod
    ∃ a : ℝ, 0 < a ∧ d x * x = a • (1 : CliffordAlgebra Q) := by
  dsimp only
  induction l with
  | nil => exact ⟨1, one_pos, by simp⟩
  | cons i l ih =>
    obtain ⟨r, hr, hp⟩ := hd i
    obtain ⟨a, ha, he⟩ := ih
    refine ⟨r * Q (b i) * a, mul_pos hp ha, ?_⟩
    rw [List.map_cons, List.prod_cons, d.apply_mul, hr, mul_assoc, smul_mul_assoc,
      ← mul_assoc (ι Q (b i)), ι_sq_scalar, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, ← mul_smul, mul_smul_comm, he, ← mul_smul]

private theorem trace_equiv {A : Type u} [Ring A] [Algebra ℝ A] (e : A ≃ₐ[ℝ] A) (z : A) :
    regularTrace A (e z) = regularTrace A z := by
  have he : e.toLinearEquiv.conj (LinearMap.mulLeft ℝ z) = LinearMap.mulLeft ℝ (e z) := by
    ext x
    change e (z * e.symm x) = e z * x
    rw [map_mul, e.apply_symm_apply]
  rw [regularTrace_apply, ← he, LinearMap.trace_conj']
  rfl

variable [LinearOrder I] (ho : ∀ i j, i ≠ j → polar Q (b i) (b j) = 0)

include hd ho in
private theorem sign_equiv (i : I) :
    ∃ e : CliffordAlgebra Q ≃ₐ[ℝ] CliffordAlgebra Q, ∀ s : Finset I,
      let x := cliffordOrthogonalBasis Q b s
      let a := if i ∈ s then (-1 : ℝ) else 1
      e x = a • x ∧ e (d x) = a • d x := by
  obtain ⟨r, _, hp⟩ := hd i
  have hn := right_ne_zero_of_mul (ne_of_gt hp)
  let f := reflection Q (b i) hn
  let e := equivOfIsometry f
  have he (j : I) : e (ι Q (b j)) = (if j = i then (-1 : ℝ) else 1) • ι Q (b j) := by
    have hm : e (ι Q (b j)) = ι Q (reflection Q (b i) hn (b j)) := map_apply_ι f.toIsometry (b j)
    rw [hm]
    rw [reflection_apply]
    by_cases h : j = i
    · subst j
      rw [polar_self, nsmul_eq_mul, Nat.cast_ofNat, mul_div_assoc, div_self hn,
        mul_one, two_smul, ite_eq_left rfl, neg_one_smul, ← map_neg]
      congr 1
      abel
    · rw [ho j i h, zero_div, zero_smul, sub_zero, ite_eq_right h, one_smul]
  have hl (l : List I) :
      let x := (l.map (fun j => ι Q (b j))).prod
      e x = ((-1 : ℝ) ^ l.count i) • x ∧ e (d x) = ((-1 : ℝ) ^ l.count i) • d x := by
    dsimp only
    induction l with
    | nil => simp
    | cons j l ih =>
      obtain ⟨c, hc, _⟩ := hd j
      rw [List.map_cons, List.prod_cons, d.apply_mul, hc, map_mul, map_mul, he,
        ih.1, ih.2, map_smul, he, smul_comm c, smul_mul_smul_comm, smul_mul_smul_comm]
      by_cases h : j = i
      · subst j
        simp [pow_succ, mul_comm]
      · simp [h]
  refine ⟨e, fun s => ?_⟩
  have hcount : s.sort.count i = if i ∈ s then 1 else 0 := by
    by_cases hi : i ∈ s
    · rw [ite_eq_left hi]
      exact List.count_eq_one_of_mem (Finset.sort_nodup s (· ≤ ·)) ((Finset.mem_sort (· ≤ ·)).mpr hi)
    · rw [ite_eq_right hi]
      exact List.count_eq_zero_of_not_mem (fun hh => hi ((Finset.mem_sort (· ≤ ·)).mp hh))
  have h := hl s.sort
  rw [hcount] at h
  by_cases hi : i ∈ s <;> simpa only [cliffordOrthogonalBasis_apply Q b ho, hi,
    ite_true, ite_false, pow_one, pow_zero] using h

include hd ho in
private theorem offDiagonal (s t : Finset I) (hst : s ≠ t) :
    let E := cliffordOrthogonalBasis Q b
    regularTrace _ (d (E s) * E t) = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ s ↔ i ∈ t) := by
    by_contra! h
    exact hst (Finset.ext h)
  obtain ⟨e, he⟩ := sign_equiv Q b d hd ho i
  let E := cliffordOrthogonalBasis Q b
  have hn : e (d (E s) * E t) = -(d (E s) * E t) := by
    rw [map_mul, (he s).2, (he t).1]
    by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [hs, ht, E] at hi ⊢
  have hz := trace_equiv e (d (E s) * E t)
  rw [hn, map_neg] at hz
  exact eq_zero_of_neg_eq hz

include hd ho in
private theorem clifford_positive [Fintype I] : d.IsPositive := by
  classical
  let E := cliffordOrthogonalBasis Q b
  let p := regularTrace (CliffordAlgebra Q)
  let : Module.Finite ℝ (CliffordAlgebra Q) := Module.Finite.of_basis E
  have h1 : 0 < p 1 := by
    have hl : LinearMap.mulLeft ℝ (1 : CliffordAlgebra Q) = LinearMap.id := by
      ext x
      exact one_mul x
    rw [show p 1 = _ from regularTrace_apply _, hl, LinearMap.trace_id, Module.finrank_eq_card_basis E]
    positivity
  have hpos (s : Finset I) : 0 < p (d (E s) * E s) := by
    obtain ⟨a, ha, he⟩ := dagger_product Q b d hd s.sort
    simp only [E, cliffordOrthogonalBasis_apply Q b ho, he, map_smul, smul_eq_mul]
    exact mul_pos ha h1
  let diagonal (s : Finset I) := p (d (E s) * E s)
  have hpair (s t : Finset I) : p (d (E s) * E t) = if s = t then diagonal s else 0 := by
    split
    · subst t
      rfl
    · exact offDiagonal Q b d hd ho s t ‹_›
  intro x hx
  change 0 < p (d x * x)
  have hsum : p (d x * x) = ∑ s, (E.repr x s * E.repr x s) * diagonal s := by
    calc
      _ = p (d (∑ s, E.repr x s • E s) * (∑ t, E.repr x t • E t)) := by rw [E.sum_repr]
      _ = ∑ s, ∑ t, (E.repr x s * E.repr x t) * p (d (E s) * E t) := by
        simp only [map_sum, Finset.sum_mul, Finset.mul_sum, map_smul, smul_mul_smul_comm, smul_eq_mul]
        exact Finset.sum_comm
      _ = _ := by simp [hpair]
  rw [hsum]
  apply Finset.sum_pos' (fun s _ => mul_nonneg (mul_self_nonneg _) (hpos s).le)
  obtain ⟨s, hs⟩ : ∃ s, E.repr x s ≠ 0 := by
    by_contra! h
    apply hx
    simpa [h] using (E.sum_repr x).symm
  exact ⟨s, Finset.mem_univ _, mul_pos (mul_self_pos.mpr hs) (hpos s)⟩

end Clifford

section Decomposition

variable {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (Q : QuadraticForm ℝ V)

private theorem orthogonal_subspace (W : Submodule ℝ V) :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ W)) ℝ W,
      ∀ i j, i ≠ j → polar Q (b i : V) (b j : V) = 0 := by
  let B := LinearMap.BilinForm.restrict Q.polarBilin W
  have h : LinearMap.IsSymm B := ⟨fun x y => polar_comm Q (x : V) (y : V)⟩
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis h
  exact ⟨b, fun i j hij => hb hij⟩

private theorem positive_lift (J : V →ₗ[ℝ] V) (hs : ∀ x, Q (J x) = Q x)
    (hi : Function.Involutive J) (K P : Submodule ℝ V) (hc : IsCompl K P)
    (hk : ∀ x ∈ K, J x = -x) (hp : ∀ x ∈ P, J x = x)
    (hpos : ∀ x, x ≠ 0 → ∀ r : ℝ, J x = r • x → 0 < r * Q x) :
    ∃ d : AlgebraInvolution ℝ (CliffordAlgebra Q), d.IsPositive ∧
      ∀ x, d (ι Q x) = ι Q (J x) := by
  obtain ⟨d, hd⟩ := liftDagger Q J hs hi
  refine ⟨d, ?_, hd⟩
  have hcross (x : K) (y : P) : polar Q (x : V) (y : V) = 0 := by
    have he : polar Q (J x) (J y) = polar Q (x : V) (y : V) := by
      simp only [polar, ← map_add J, hs]
    rw [hk _ x.property, hp _ y.property, polar_neg_left] at he
    exact eq_zero_of_neg_eq he
  obtain ⟨k, hko⟩ := orthogonal_subspace Q K
  obtain ⟨p, hpo⟩ := orthogonal_subspace Q P
  let b := (k.prod p).map (Submodule.prodEquivOfIsCompl K P hc)
  have hl (i) : b (Sum.inl i) = (k i : V) := by
    simp [b]
  have hr (j) : b (Sum.inr j) = (p j : V) := by
    simp [b]
  classical
  let : LinearOrder (Fin (Module.finrank ℝ K) ⊕ Fin (Module.finrank ℝ P)) :=
    linearOrderOfSTO WellOrderingRel
  apply clifford_positive Q b d
  · intro i
    obtain ⟨r, hr'⟩ : ∃ r : ℝ, J (b i) = r • b i := by
      cases i with
      | inl a => exact ⟨-1, by rw [hl, hk _ (k a).property, neg_one_smul]⟩
      | inr a => exact ⟨1, by rw [hr, hp _ (p a).property, one_smul]⟩
    exact ⟨r, by rw [hd, hr', map_smul], hpos _ (b.ne_zero i) r hr'⟩
  · rintro (i | j) (i' | j') h
    · rw [hl, hl]
      exact hko i i' (fun he => h (congrArg Sum.inl he))
    · rw [hl, hr]
      exact hcross _ _
    · rw [hr, hl, polar_comm]
      exact hcross _ _
    · rw [hr, hr]
      exact hpo j j' (fun he => h (congrArg Sum.inr he))

end Decomposition

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The dagger on the Lie algebra extends to a positive anti-involution of its Clifford algebra. -/
theorem adjointCliffordDagger
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) : AdjointCliffordDaggerStatement R := by
  let Q := R.lieAlgebraTraceForm.toQuadraticMap
  apply positive_lift Q R.daggerLie _ _ _ _ R.isCompl_realKAlgebra_pSpace
  · intro X hX
    exact Subtype.ext (R.mem_realKAlgebra.mp hX)
  · intro X hX
    exact Subtype.ext (R.mem_pSpace.mp hX)
  · intro X hX r hr
    have h : 0 < R.lieAlgebraTraceForm (R.daggerLie X) X := by
      rw [R.lieAlgebraTraceForm_apply, R.coe_daggerLie]
      exact R.dagger_isPositive (X : A) (fun h => hX (Subtype.ext h))
    rw [hr, map_smul, LinearMap.smul_apply, smul_eq_mul] at h
    exact h
  · intro X
    change R.lieAlgebraTraceForm (R.daggerLie X) (R.daggerLie X) = R.lieAlgebraTraceForm X X
    rw [R.lieAlgebraTraceForm_apply, R.lieAlgebraTraceForm_apply, R.coe_daggerLie,
      ← R.dagger.apply_mul, R.regularTrace_dagger]
  · intro X
    exact Subtype.ext (R.dagger.apply_apply _)

end Langlands.RealReductive
