import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedStrictTransfer
import Langlands.Representation.NormalizedIntertwining.Archimedean.RestrictionRegular

/-!
# Uniqueness of values of normalized and restricted families

Two normalized presentations whose normalizing factors agree for all choices of Langlands
parameters have the same cleared numerators, and a family restricted along a holomorphic
parameter map has, at a point where one reference presentation is regular, only the value of
that reference presentation. See the paired Markdown.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Analysis.SeveralComplex

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

/-! ### Finite products of entire functions -/

/-- A finite product of differentiable functions, as a function of the variable. -/
theorem differentiable_finset_prod_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {κ : Type*} (u : Finset κ) {f : κ → E → ℂ} (h : ∀ j ∈ u, Differentiable ℂ (f j)) :
    Differentiable ℂ fun x => ∏ j ∈ u, f j x := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact differentiable_const 1
  | insert a u ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A finite product of entire functions on `ℂ^ι`, each nonzero somewhere, is nonzero
somewhere. -/
theorem exists_prod_ne_zero {ι κ : Type} [Fintype ι] (s : Finset κ)
    (f : κ → (ι → ℂ) → ℂ) (hf : ∀ j ∈ s, Differentiable ℂ (f j))
    (hne : ∀ j ∈ s, ∃ t, f j t ≠ 0) : ∃ t, ∏ j ∈ s, f j t ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hs : ∃ t, ∏ j ∈ s, f j t ≠ 0 :=
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
        (fun j hj => hne j (Finset.mem_insert_of_mem hj))
    have hds : Differentiable ℂ (fun t => ∏ j ∈ s, f j t) :=
      differentiable_finset_prod_apply s fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hd1 := dense_ne_zero_of_differentiable hfa (hne a (Finset.mem_insert_self a s))
    have hd2 := dense_ne_zero_of_differentiable hds hs
    obtain ⟨t, ht1, ht2⟩ :=
      (hd1.inter_of_isOpen_left hd2 (isOpen_ne_fun hfa.continuous continuous_const)).nonempty
    exact ⟨t, by rw [Finset.prod_insert ha]; exact mul_ne_zero ht1 ht2⟩

variable [MeasurableSpace F] (S : ParameterSystem F)

/-- The numerator of the normalizing factor is nonzero somewhere. -/
theorem exists_normalizingNumerator_ne_zero_of_entire {m : ℕ} (σ : Equiv.Perm (Fin m))
    (ds : Fin m → List S.Param) : ∃ t, normalizingNumerator S σ ds t ≠ 0 := by
  unfold normalizingNumerator
  refine exists_prod_ne_zero _ _ (fun ij _ => ?_) (fun ij hij => ?_)
  · exact (S.pairL (ds ij.1) ((ds ij.2).map S.dual)).entire.comp
      (((differentiable_const (1 : ℂ)).add (differentiable_apply ij.1)).sub
        (differentiable_apply ij.2))
  · obtain ⟨z, hz⟩ := (S.pairL (ds ij.1) ((ds ij.2).map S.dual)).nonzero
    have hlt : ij.1 < ij.2 := (Finset.mem_filter.mp hij).2.1
    refine ⟨Pi.single ij.1 (z - 1), ?_⟩
    have h1 : (Pi.single ij.1 (z - 1) : Fin m → ℂ) ij.1 = z - 1 := Pi.single_eq_same _ _
    have h2 : (Pi.single ij.1 (z - 1) : Fin m → ℂ) ij.2 = 0 :=
      Pi.single_eq_of_ne hlt.ne' _
    simp only [h1, h2, sub_zero, add_sub_cancel]
    exact hz

/-- Normalizing factors do not change when the Langlands parameters of the blocks are
reordered, if the pair factors of the system do not depend on the order of the blocks. -/
theorem normalizingFactors_eq_of_perm {m : ℕ} (σ : Equiv.Perm (Fin m)) (a : Fˣ)
    (hL : ∀ xs xs' ys ys' : List S.Param, xs.Perm xs' → ys.Perm ys' →
      S.pairL xs ys = S.pairL xs' ys')
    (hE : ∀ xs xs' ys ys' : List S.Param, xs.Perm xs' → ys.Perm ys' →
      ∀ z, S.pairEpsilon xs ys a z = S.pairEpsilon xs' ys' a z)
    {ds ds' : Fin m → List S.Param} (h : ∀ i, (ds i).Perm (ds' i)) :
    normalizingNumerator S σ ds = normalizingNumerator S σ ds' ∧
      normalizingDenominator S σ ds a = normalizingDenominator S σ ds' a := by
  constructor
  · funext t
    unfold normalizingNumerator
    refine Finset.prod_congr rfl fun ij _ => ?_
    rw [hL _ _ _ _ (h ij.1) ((h ij.2).map S.dual)]
  · funext t
    unfold normalizingDenominator
    refine Finset.prod_congr rfl fun ij _ => ?_
    rw [hL _ _ _ _ (h ij.1) ((h ij.2).map S.dual), hE _ _ _ _ (h ij.1) ((h ij.2).map S.dual)]

omit [MeasurableSpace F] in
/-- Over `ℂ` the normalizing factors of irreducible admissible blocks do not depend on the
choice of Langlands parameters. -/
theorem complex_normalizingFactors_eq {π : Blocks ℂ B}
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible) (σ : Equiv.Perm (Fin B.length)) (a : ℂˣ) :
    ∀ ds ds', IsBlockParameters complexParameterSystem π ds →
      IsBlockParameters complexParameterSystem π ds' →
      normalizingNumerator complexParameterSystem σ ds =
          normalizingNumerator complexParameterSystem σ ds' ∧
        normalizingDenominator complexParameterSystem σ ds a =
          normalizingDenominator complexParameterSystem σ ds' a := by
  intro ds ds' hds hds'
  refine normalizingFactors_eq_of_perm complexParameterSystem σ a
    (fun xs xs' ys ys' hx hy => Langlands.LocalFactor.Archimedean.complexPairLFactor_perm hx hy)
    (fun xs xs' ys ys' hx hy z => ?_)
    fun i => complexLanglandsParameter_perm (hπ i) (hds i) (hds' i)
  change Langlands.LocalFactor.Archimedean.complexPairEpsilon xs ys a _ _ z =
    Langlands.LocalFactor.Archimedean.complexPairEpsilon xs' ys' a _ _ z
  rw [Langlands.LocalFactor.Archimedean.complexPairEpsilon_perm hx hy]

/-! ### Two normalized presentations -/

variable {π : Blocks F B} {σ : Equiv.Perm (Fin B.length)} {a : Fˣ}

/-- **Uniqueness of normalized presentations.** If the normalizing factors do not depend on the
choice of Langlands parameters of the blocks, two normalized presentations have the same
cleared numerators at every parameter. -/
theorem normalizedPresentation_cross_eq_of_factors_eq
    (hε : ∀ xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys a z : ℂ)))
    (huniq : ∀ ds ds', IsBlockParameters S π ds → IsBlockParameters S π ds' →
      normalizingNumerator S σ ds = normalizingNumerator S σ ds' ∧
        normalizingDenominator S σ ds a = normalizingDenominator S σ ds' a)
    {P Q : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    (hP : IsNormalizedPresentation S a σ π P) (hQ : IsNormalizedPresentation S a σ π Q) :
    ∀ t, Q.den t • P.num t = P.den t • Q.num t := by
  obtain ⟨ds, U, hds, hU, hPU⟩ := hP
  obtain ⟨ds', U', hds', hU', hQU'⟩ := hQ
  obtain ⟨hN, hD⟩ := huniq ds ds' hds hds'
  have hQU := normalization_cleared_eq_of_unnormalized hε hU' hU (P := Q) (ds := ds)
    (fun t => by rw [hN, hD]; exact hQU' t)
  have hNd := normalizingNumerator_differentiable (S := S) σ ds
  have key : ∀ t, U.den t • ((normalizingNumerator S σ ds t * Q.den t) • P.num t) =
      U.den t • ((normalizingNumerator S σ ds t * P.den t) • Q.num t) := by
    intro t
    calc U.den t • ((normalizingNumerator S σ ds t * Q.den t) • P.num t)
        = Q.den t • ((normalizingNumerator S σ ds t * U.den t) • P.num t) := by
          rw [smul_smul, smul_smul]; ring_nf
      _ = Q.den t • ((P.den t * normalizingDenominator S σ ds a t) • U.num t) := by
          rw [hPU t]
      _ = P.den t • ((Q.den t * normalizingDenominator S σ ds a t) • U.num t) := by
          rw [smul_smul, smul_smul]; ring_nf
      _ = P.den t • ((normalizingNumerator S σ ds t * U.den t) • Q.num t) := by
          rw [hQU t]
      _ = U.den t • ((normalizingNumerator S σ ds t * P.den t) • Q.num t) := by
          rw [smul_smul, smul_smul]; ring_nf
  have h2 := P.weighted_num_eq_of_den_smul_eq Q U (hNd.mul Q.den_differentiable)
    (hNd.mul P.den_differentiable) key
  refine P.weighted_num_eq_of_nonempty_open Q Q.den_differentiable P.den_differentiable
    (V := {t | normalizingNumerator S σ ds t ≠ 0})
    (isOpen_ne_fun hNd.continuous continuous_const)
    (exists_normalizingNumerator_ne_zero_of_entire S σ ds) ?_
  intro t ht
  apply smul_right_injective _ ht
  change normalizingNumerator S σ ds t • (Q.den t • P.num t) =
    normalizingNumerator S σ ds t • (P.den t • Q.num t)
  rw [smul_smul, smul_smul]
  exact h2 t

/-! ### Values of a restricted family -/

variable {ι κ : Type} [Fintype ι] [Fintype κ] {B' : BlockShape N} {π' : Blocks F B'}
  {θ : (ι → ℂ) → Fin B.length → ℂ} {θ' : (ι → ℂ) → Fin B'.length → ℂ}

omit [MeasurableSpace F] in
/-- **Values of a restricted family.** Let `P₀` be a presentation whose cleared numerators agree
with those of every presentation with property `IsP`. At a point `t` with `P₀` regular at
`θ₀ t`, every value at `t` of the family restricted along `θ₀` is the value of `P₀` at
`θ₀ t`. -/
theorem restrictedPresentation_value_eq {IsP : MeromorphicFamily π π' θ θ' → Prop}
    {θ₀ : (κ → ℂ) → ι → ℂ} (hθ₀ : Differentiable ℂ θ₀) (P₀ : MeromorphicFamily π π' θ θ')
    (hcross : ∀ P', IsP P' → ∀ s, P'.den s • P₀.num s = P₀.den s • P'.num s)
    {t : κ → ℂ} (hreg : P₀.den (θ₀ t) ≠ 0) {A : InducedMap π (θ (θ₀ t)) π' (θ' (θ₀ t))}
    (hA : IsValueAt (IsRestrictedPresentation IsP θ₀) t A) : A = P₀.value (θ₀ t) := by
  obtain ⟨Q, ⟨P', hP', -, hdense, hrel⟩, hQt, rfl⟩ := hA
  let R := P₀.pullback θ₀ hθ₀ ⟨t, hreg⟩
  have hP'd : Differentiable ℂ fun u => P'.den (θ₀ u) := P'.den_differentiable.comp hθ₀
  have hclaim : ∀ u, R.den u • Q.num u = Q.den u • R.num u := by
    refine Q.weighted_num_eq_of_nonempty_open R R.den_differentiable Q.den_differentiable
      (V := {u | P'.den (θ₀ u) ≠ 0}) (isOpen_ne_fun hP'd.continuous continuous_const)
      hdense.nonempty ?_
    intro u hu
    apply smul_right_injective _ hu
    change P'.den (θ₀ u) • (P₀.den (θ₀ u) • Q.num u) =
      P'.den (θ₀ u) • (Q.den u • P₀.num (θ₀ u))
    rw [smul_comm, hrel u, smul_comm, ← hcross P' hP' (θ₀ u), smul_comm]
  have ht := hclaim t
  change P₀.den (θ₀ t) • Q.num t = Q.den t • P₀.num (θ₀ t) at ht
  change (Q.den t)⁻¹ • Q.num t = (P₀.den (θ₀ t))⁻¹ • P₀.num (θ₀ t)
  have hQ0 : Q.den t ≠ 0 := hQt
  rw [inv_smul_eq_iff₀ hQ0, smul_comm, ← ht, inv_smul_smul₀ hreg]

end Langlands.NormalizedIntertwining.Archimedean
