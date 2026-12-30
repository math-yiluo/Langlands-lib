import Langlands.Endoscopy.GlobalPacket.AdjointSelection

/-! # Identifying the adjoint character on block representatives -/

noncomputable section
set_option autoImplicit false
open scoped Classical NumberField Matrix
namespace Langlands.Endoscopy.GlobalPacket
open Langlands.Global Packet Parameter Generic Langlands.Stabilization.StandardModel
open ParameterImage Adjoint
universe u f w p q v t r

private theorem short_weight {d e : ℕ} (h : d ≤ e) (ho : Odd (d + e)) :
    Fintype.card {x : Fin d × Fin e // weight d x.1 + weight e x.2 = 1} = d := by
  obtain ⟨m, hm⟩ := ho
  let f : {x : Fin d × Fin e // weight d x.1 + weight e x.2 = 1} → Fin d :=
    fun x => x.val.1
  suffices Function.Bijective f by
    exact (Fintype.card_congr (Equiv.ofBijective f this)).trans (Fintype.card_fin d)
  constructor
  · rintro ⟨⟨i,j⟩, ha⟩ ⟨⟨i',j'⟩, hb⟩ (hij : i = i')
    subst i'
    simp only [weight] at ha hb
    have : j = j' := Fin.ext (by omega)
    subst j'
    rfl
  · intro i
    refine ⟨⟨(i, ⟨m - 1 - i.val, by omega⟩), ?_⟩, rfl⟩
    simp only [weight]
    omega

private theorem weight_count {I : Type*} [Fintype I] {n : I → ℕ} {d e : ℕ}
    (hd : ¬ Even d) (he : Even e) (hn : ∀ i, 0 < n i ∧ Even (n i))
    (h : TensorWeights n d e) : Fintype.card I = min d e := by
  obtain ⟨b, hb⟩ := h
  let f : {x : Σ i, Fin (n i) // weight (n x.1) x.2 = 1} → I := fun x => x.val.1
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨i,j⟩, ha⟩ ⟨⟨i',j'⟩, hb'⟩ (hij : i = i')
      subst i'
      simp only [weight] at ha hb'
      have : j = j' := Fin.ext (by omega)
      subst j'
      rfl
    · intro i
      obtain ⟨hi, m, hm⟩ := hn i
      refine ⟨⟨⟨i, ⟨m - 1, by omega⟩⟩, ?_⟩, rfl⟩
      simp only [weight]
      omega
  have ho : Odd (d + e) := (Nat.not_even_iff_odd.mp hd).add_even he
  calc
    _ = Fintype.card {x : Σ i, Fin (n i) // weight (n x.1) x.2 = 1} :=
      (Fintype.card_congr (Equiv.ofBijective f hf)).symm
    _ = Fintype.card {x : Fin d × Fin e // weight d x.1 + weight e x.2 = 1} := by
      apply Fintype.card_congr
      exact Equiv.subtypeEquiv b (fun x => by rw [hb])
    _ = _ := by
      rcases le_total d e with hde | hed
      · exact (short_weight hde ho).trans (min_eq_left hde).symm
      refine Eq.trans ?_ ((short_weight hed (by rwa [add_comm])).trans (min_eq_right hed).symm)
      apply Fintype.card_congr
      exact Equiv.subtypeEquiv (Equiv.prodComm _ _) (fun x => by simp [add_comm])

variable {W : Type w} [Group W] {L : MatrixLGroup W} {P : Type p} [Group P]
  {ψ : ParameterImage L P} {T : ψ.AdjointBasis}
  {E : Type u} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)]
  {c : E ≃+* E} {s : Blocks c} (M : Model s T)

private theorem corner {x : A s.Index} {g : ψ.centralizer} (hg : M.Lift x g)
    (i j : s.Index) (X : Mat L.n) :
    g.val.val * (M.proj i * X * M.proj j) * (g.val⁻¹).val =
      parityCharacter (x i + x j) • (M.proj i * X * M.proj j) := by
  rw [← mul_assoc, ← mul_assoc, (hg i).1, mul_assoc _ (M.proj j), (hg j).2,
    smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, AddChar.map_add_eq_mul]

private theorem diagonal_lam {x : A s.Index} {g : ψ.centralizer} (hg : M.Lift x g)
    (k : Fin T.count) : ((T.factor k).lam g).val =
      Matrix.diagonal (fun i => parityCharacter
        (x (M.cell ⟨k,i⟩).1 + x (M.cell ⟨k,i⟩).2)) := by
  let j : Fin (T.factor k).m := ⟨0, (T.factor k).m.pos⟩
  let b : Fin (T.factor k).n := ⟨0, (T.factor k).n.pos⟩
  have hi : LinearIndependent ℂ (fun a => T.vec k (a,j,b)) := by
    apply T.independent.comp (fun a => ⟨k, (a,j,b)⟩)
    intro a d h
    simpa using h
  ext a i
  apply Fintype.linearIndependent_iffₛ.mp hi
    (fun u => ((T.factor k).lam g).val u i)
    (fun u => Matrix.diagonal (fun d => parityCharacter
      (x (M.cell ⟨k,d⟩).1 + x (M.cell ⟨k,d⟩).2)) u i) ?_ a
  rw [← T.centralizer_action]
  simp only [Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  obtain ⟨X,Y,h⟩ := M.support ⟨k,i⟩ j b
  change T.vec k (i,j,b) = _ at h
  rw [h, mul_add, add_mul, corner M hg, corner M hg, add_comm (x (M.cell ⟨k,i⟩).2), smul_add]

private theorem mixed_ne {i j : s.Index} (h : Mixed i j) : i ≠ j := by
  rintro rfl
  exact h.1 h.2

variable {F : Type f} [Field F] [NumberField F] (R : RootNumbers T F)
  {C : PairFactors s} (h : C.Signs)

private def edge (C : PairFactors s) (x : A s.Index) (i j : s.Index) : ZMod 2 :=
  if Mixed i j then (x i + x j) * C.bit i j else 0

private def Aligned (C : PairFactors s) : Prop :=
  ∀ a : Column T, Mixed (M.cell a).1 (M.cell a).2 →
    SymplecticFactor (T.factor a.1).mu ∧ R.root a.1 = C.root (M.cell a).1 (M.cell a).2

include h in
private theorem column_sign (matchRoot : Aligned M R C) (x : A s.Index) (a : Column T) :
    (if a.1 ∈ R.minus then parityCharacter (x (M.cell a).1 + x (M.cell a).2) else 1) =
      parityCharacter (edge C x (M.cell a).1 (M.cell a).2) := by
  have ha : a.1 ∈ R.minus ↔ (SymplecticFactor (T.factor a.1).mu ∧ R.root a.1 = -1) ∧
      Mixed (M.cell a).1 (M.cell a).2 := by
    simp only [RootNumbers.minus, RootNumbers.selected, Finset.mem_filter, Finset.mem_univ,
      true_and, M.plane, M.parity a]
  by_cases hm : Mixed (M.cell a).1 (M.cell a).2
  · obtain ⟨hs,hr⟩ := matchRoot a hm
    have hn := mixed_ne hm
    rcases sq_eq_one_iff.mp (h.square _ _ hn) with he | he <;>
      simp [ha, hs, hr, edge, hm, PairFactors.bit, hn, he, show (-1 : ℂ) ≠ 1 by norm_num,
        show (1 : ℂ) ≠ -1 by norm_num]
  · simp [ha, hm, edge]

include h in
private theorem value_sum (matchRoot : Aligned M R C) {x : A s.Index} {g : ψ.centralizer}
    (hg : M.Lift x g) : R.value g =
      parityCharacter (∑ a : Column T, edge C x (M.cell a).1 (M.cell a).2) := by
  rw [R.reduced, PairFactors.Signs.parity_sum, Fintype.prod_sigma]
  rw [show R.minus = Finset.univ.filter (· ∈ R.minus) by ext; simp, Finset.prod_filter]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [diagonal_lam M hg, Matrix.det_diagonal]
  by_cases hk : k ∈ R.minus
  · rw [ite_eq_left hk]
    refine Finset.prod_congr rfl fun i _ => ?_
    simpa only [hk, ite_true] using column_sign M R h matchRoot x ⟨k,i⟩
  · rw [ite_eq_right hk]
    symm
    refine Finset.prod_eq_one fun i _ => ?_
    simpa only [hk, ite_false] using (column_sign M R h matchRoot x ⟨k,i⟩).symm

private theorem cell_sum (C : PairFactors s) (x : A s.Index) (i j : s.Index) :
    (∑ a : {a : Column T // M.cell a = (i,j)}, edge C x (M.cell a.val).1 (M.cell a.val).2) =
      if Mixed i j then (x i + x j) * C.weight i j else 0 := by
  have hs : ∀ a : {a : Column T // M.cell a = (i,j)}, M.cell a.val = (i,j) := fun a => a.property
  simp only [hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  by_cases hm : Mixed i j
  · have hn : ∀ a : {a : Column T // M.cell a = (i,j)},
        0 < (T.factor a.val.1).n.val ∧ Even (T.factor a.val.1).n.val := by
      intro a
      refine ⟨(T.factor a.val.1).n.pos, (M.parity a.val).mpr ?_⟩
      rw [hs a]
      exact hm
    rw [weight_count hm.1 hm.2 hn (M.weights i j hm), edge, ite_eq_left hm, ite_eq_left hm,
      PairFactors.weight, mul_comm, mul_assoc]
  · simp [edge, hm]

private theorem edge_sum (C : PairFactors s) (x : A s.Index) :
    (∑ a : Column T, edge C x (M.cell a).1 (M.cell a).2) =
      ∑ i, ∑ j, if Mixed i j then (x i + x j) * C.weight i j else 0 := by
  rw [← Fintype.sum_fiberwise M.cell, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => cell_sum M C x i j

variable {A₁ : AdditiveData E} (B : SourcePairs.{u,q} A₁ s)

private theorem like_weight (orth : Orthogonal B) (i j : s.Index)
    (he : Even (i.val.n : ℕ) ↔ Even (j.val.n : ℕ)) : B.factors.weight i j = 0 := by
  by_cases hij : i = j
  · simp [PairFactors.weight, PairFactors.bit, hij]
  by_cases hi : Even (i.val.n : ℕ)
  · have hm : Even (min (i.val.n : ℕ) (j.val.n : ℕ)) := by
      rcases le_total (i.val.n : ℕ) (j.val.n : ℕ) with hle | hle
      · rwa [min_eq_left hle]
      · rw [min_eq_right hle]; exact he.mp hi
    obtain ⟨n,hn⟩ := hm
    rw [PairFactors.weight, hn, Nat.cast_add, CharTwo.add_self_eq_zero, mul_zero]
  · have hp := (B.root hij).trans (orth i j hij hi (mt he.mpr hi))
    simp [PairFactors.weight, PairFactors.bit, hp]

private theorem form_sum (law : B.Laws) (orth : Orthogonal B) (x : A s.Index) :
    B.factors.form x = ∑ i, ∑ j, if Mixed i j then
      (x i + x j) * B.factors.weight i j else 0 := by
  let a (i j : s.Index) := if Mixed i j then x i * B.factors.weight i j else 0
  let b (i j : s.Index) := if Mixed i j then x j * B.factors.weight i j else 0
  have h₁ (i j : s.Index) : x i * B.factors.weight i j = a i j + b j i := by
    dsimp only [a, b, Mixed]
    rw [(B.signs law).weight_symm j i]
    by_cases hi : Even (i.val.n : ℕ) <;> by_cases hj : Even (j.val.n : ℕ)
    · rw [like_weight B orth i j (iff_of_true hi hj)]; simp
    · simp [hi,hj]
    · simp [hi,hj]
    · rw [like_weight B orth i j (iff_of_false hi hj)]; simp
  have h₂ (i j : s.Index) : (if Mixed i j then
      (x i + x j) * B.factors.weight i j else 0) = a i j + b i j := by
    by_cases hm : Mixed i j <;> simp [a,b,hm,add_mul]
  change (∑ i, x i * ∑ j, B.factors.weight i j) = _
  simp only [Finset.mul_sum, h₁, h₂, Finset.sum_add_distrib]
  exact congrArg (_ + ·) Finset.sum_comm

private theorem compare_lifts (law : B.Laws) (orth : Orthogonal B)
    (matchRoot : Aligned M R B.factors) : Comparison.{u,f,w,p,v,t,r} M R (B.signs law) := by
  have he (x : A s.Index) (g : ψ.centralizer) (hg : M.Lift x g) :
      R.value g = (B.signs law).epsilon (s.family.centralRelations.mkQ x) := by
    rw [value_sum M R (B.signs law) matchRoot hg, (B.signs law).epsilon_mk,
      edge_sum M B.factors, form_sum B law orth]
  constructor
  · intro x g hg
    exact ⟨he x g hg, (R.epsilon_proj g).trans
      ((he x g hg).trans ((B.signs law).epsilon_formula x))⟩
  intro K _ Irr D Q π
  have ht (legal : A s.Index → Prop) (hp : M.Presents legal) :
      SourceTest M R D π legal ↔ ∀ x, legal x → Test (R := B.factors) D π x := by
    constructor
    · intro hs x hx
      obtain ⟨g,hg⟩ := hp.1 x hx
      rw [test_iff D π (B.signs law), ← he x g hg, ← R.epsilon_proj]
      exact hs x hx g hg
    · intro hs x hx g hg
      rw [R.epsilon_proj, he x g hg]
      exact (test_iff D π (B.signs law) x).mp (hs x hx)
  constructor
  · intro hp
    rw [ht _ hp, selected_iff]
    simp
  · intro hp
    have hplus : SourceTest M R D π (fun x => x ∈ s.family.plus) ↔
        ∀ x : s.family.plus, Test (R := B.factors) D π x.val := by
      rw [ht _ hp]
      exact ⟨fun a x => a x.val x.property, fun a x hx => a ⟨x,hx⟩⟩
    exact ⟨hplus.trans (selectedSp_iff D π (B.signs law)).symm,
      selectedSp_full D π (B.signs law), fun hz =>
        ⟨hplus.trans (selectedEven_iff D π (B.signs law) hz).symm,
          selectedEven_iff_rowTest D π (B.signs law) hz⟩⟩

open Langlands.Global.FunctionalEquationComparison

omit [CompactSpace (AdeleQuotient E)] in
private theorem over_places [Algebra F E] {f l : Place F → ℂ} {b : Place E → ℂ}
    (n : ℕ) (hf : Function.HasFiniteMulSupport f) (hl : Function.HasFiniteMulSupport l)
    (hb : Function.HasFiniteMulSupport b) (hl₁ : (∏ᶠ v, l v) = 1)
    (he : ∀ v, f v = l v ^ n * ∏ w ∈ placesAbove v, b w) :
    (∏ᶠ v, f v) = ∏ᶠ w, b w := by
  let p : Place E → Place F := restrictPlace
  let S := (hf.toFinset ∪ hl.toFinset) ∪ hb.toFinset.image p
  let U := S.biUnion (placesAbove (E := E))
  have hU (w : Place E) : w ∈ U ↔ p w ∈ S := by
    simp [U, mem_placesAbove, p]
  have hs₁ : Function.mulSupport f ⊆ (S : Set _) := by
    intro v hv
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (hf.mem_toFinset.mpr hv))
  have hs₂ : Function.mulSupport l ⊆ (S : Set _) := by
    intro v hv
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (hl.mem_toFinset.mpr hv))
  have hs₃ : Function.mulSupport b ⊆ (U : Set _) := by
    intro w hw
    exact (hU w).mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem p (hb.mem_toFinset.mpr hw)))
  rw [finprod_eq_prod_of_mulSupport_subset _ hs₂] at hl₁
  rw [finprod_eq_prod_of_mulSupport_subset _ hs₁, finprod_eq_prod_of_mulSupport_subset _ hs₃,
    ← Finset.prod_fiberwise_of_maps_to (g := p) (t := S) (fun w hw => (hU w).mp hw)]
  simp only [he, Finset.prod_mul_distrib, Finset.prod_pow, hl₁, one_pow, one_mul]
  refine Finset.prod_congr rfl fun v hv => ?_
  have heq : placesAbove (E := E) v = U.filter (fun w => p w = v) := by
    ext w
    rw [mem_placesAbove, Finset.mem_filter, hU]
    exact ⟨fun h => ⟨(show p w = v from h).symm ▸ hv, h⟩, And.right⟩
  rw [heq]

private theorem three : ThreeTest.{u,f} := by
  intro F _ _ E _ _ _ d hd χ root hu hc hf h₁ h₃ hr
  dsimp only
  have hi : root χ⁻¹ = 1 := by rw [← hc, hr, h₁]
  have hi₂ : (χ ^ 2)⁻¹ = χ⁻¹ ^ 2 := by rw [inv_pow]
  have ht : χ * (χ ^ 2)⁻¹ = χ⁻¹ := by
    rw [hi₂, sq, ← mul_assoc χ, mul_inv_cancel, one_mul]
  have hc₂ : χ * HeckeCharacter.comap d.conj.toRingEquiv (χ ^ 2) = χ⁻¹ := by
    rw [HeckeCharacter.comap_pow, hc, ← hi₂, ht]
  have hinv : HeckeCharacter.comap d.conj.toRingEquiv (χ ^ 2)⁻¹ = ((χ ^ 2)⁻¹)⁻¹ := by
    rw [HeckeCharacter.comap_inv, HeckeCharacter.comap_pow, hc, ← hi₂]
  have twist (α β : HeckeCharacter E) : (α * (χ ^ 2)⁻¹) *
      HeckeCharacter.comap d.conj.toRingEquiv (β * (χ ^ 2)⁻¹) =
      α * HeckeCharacter.comap d.conj.toRingEquiv β := by
    rw [HeckeCharacter.comap_mul, hinv, mul_mul_mul_comm α (χ ^ 2)⁻¹, mul_inv_cancel, mul_one]
  refine ⟨by norm_num [Unitary.Datum.parity, hd], ?_, hinv, ?_, ht, mul_inv_cancel _, twist,
    hc₂, by rw [hc₂, hi], by rw [twist, hc₂, hi], ?_, ?_⟩
  · intro a
    change ‖((((χ ^ 2) a)⁻¹ : ℂˣ) : ℂ)‖ = 1
    simp [ContinuousMonoidHom.pow_apply, hu a]
  · intro a
    change ((χ ^ 2) (AdelicFunctoriality.ideleClassInclusion a))⁻¹ = 1
    rw [hf, inv_one]
  · rw [← pow_succ', h₃]
  · rw [ht, mul_inv_cancel, mul_one, hi]

/-- The adjoint and block signs agree on lifts for the ordinary and unitary data. -/
theorem adjointSelection : AdjointSelectionStatement.{u,f,w,p,q,v,t,r} := by
  refine ⟨?_, ?_, three⟩
  · intro E _ _ _ W _ L P _ ψ T s A₁ B law M R U rect compat orth
    apply compare_lifts M R B law orth
    intro a ha
    obtain ⟨hs,hl⟩ := compat _ _ ha _ (rect a ha)
    exact ⟨hs, finprod_congr hl⟩
  · intro F _ _ E _ _ _ _ W _ L P _ ψ T d s A₀ A₁ B law M R U rect compat orth
    apply compare_lifts M R B law orth
    intro a ha
    obtain ⟨_, l, hl, hl₁, _, hc⟩ := compat
    obtain ⟨hs,he⟩ := hc _ _ ha _ (rect a ha)
    exact ⟨hs, over_places _ (R.finite a.1) hl (B.factors.finite _ _ (mixed_ne ha)) hl₁ he⟩

end Langlands.Endoscopy.GlobalPacket
