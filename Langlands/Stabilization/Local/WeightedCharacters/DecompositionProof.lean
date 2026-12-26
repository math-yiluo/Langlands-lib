import Langlands.Stabilization.Local.WeightedCharacters.Decomposition
import Langlands.Stabilization.Local.WeightedCharacters.UnramifiedProof
import Langlands.LinearAlgebra.GMFamilySplittingMeasures
import Langlands.LinearAlgebra.GMFamilyGramVolume

/-! # Associativity of unramified descent -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open Langlands.GMFamily Langlands.Stabilization.Local.Weighted
open Filter

universe u v w x

section Volume

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U W Y : Submodule ℝ E}

theorem factor_comm (U W Y : Submodule ℝ E) :
    measureFactor U W Y = measureFactor W U Y := by
  unfold measureFactor
  rw [add_comm (Module.finrank ℝ U)]
  split
  · rw [← gramVolume_reindex (Equiv.sumComm _ _) (Sum.elim
      (fun i => ((stdOrthonormalBasis ℝ W i : W) : E))
      (fun j => ((stdOrthonormalBasis ℝ U j : U) : E)))]
    congr 1
    funext i
    cases i <;> rfl
  · rfl

private theorem join_volume {I J : Type} [Fintype I] [Fintype J] {b : I → E} {c : J → E}
    (hb : LinearIndependent ℝ b) (hc : LinearIndependent ℝ c)
    (hu : Submodule.span ℝ (Set.range b) = U) (hw : Submodule.span ℝ (Set.range c) = W)
    (hd : Disjoint U W) :
    LinearIndependent ℝ (Sum.elim b c) ∧
    Submodule.span ℝ (Set.range (Sum.elim b c)) = U ⊔ W ∧
    gramVolume (Sum.elim b c) = measureFactor U W (U ⊔ W) * gramVolume b * gramVolume c := by
  subst U W
  refine ⟨hb.sum_type hc hd, by rw [Set.Sum.elim_range, Submodule.span_union], ?_⟩
  let B := Module.Basis.span hb
  let C := Module.Basis.span hc
  have hm := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℝ (Set.range b))
    (Submodule.span ℝ (Set.range c))
  rw [hd.eq_bot, finrank_bot, add_zero] at hm
  have hv := gramVolume_sum_eq_measureFactor B C hm.symm
  have eb : (fun i => (B i : E)) = b := funext (Module.Basis.coe_span_apply _)
  have ec : (fun i => (C i : E)) = c := funext (Module.Basis.coe_span_apply _)
  rw [← gramVolume_subtype _ B, ← gramVolume_subtype _ C, eb, ec] at hv
  exact hv

private theorem basis_family (U : Submodule ℝ E) :
    ∃ b : Fin (Module.finrank ℝ U) → E, LinearIndependent ℝ b ∧
      Submodule.span ℝ (Set.range b) = U := by
  let b := (stdOrthonormalBasis ℝ U).toBasis
  refine ⟨U.subtype ∘ b, b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr U.injective_subtype), ?_⟩
  rw [Set.range_comp, Submodule.span_image, Module.Basis.span_eq, Submodule.map_top,
    Submodule.range_subtype]

theorem measureFactor_assoc (hd : Disjoint U W) (ht : Disjoint (U ⊔ W) Y) :
    measureFactor U W (U ⊔ W) * measureFactor (U ⊔ W) Y (U ⊔ W ⊔ Y) =
    measureFactor W Y (W ⊔ Y) * measureFactor U (W ⊔ Y) (U ⊔ (W ⊔ Y)) := by
  obtain ⟨b, hb, hu⟩ := basis_family U
  obtain ⟨c, hc, hw⟩ := basis_family W
  obtain ⟨d, hd', hy⟩ := basis_family Y
  obtain ⟨hbc, hbc', vbc⟩ := join_volume hb hc hu hw hd
  obtain ⟨hcd, hcd', vcd⟩ := join_volume hc hd' hw hy (ht.mono_left le_sup_right)
  have h₁ := (join_volume hbc hd' hbc' hy ht).2.2
  have h₂ := (join_volume hb hcd hu hcd' (hd.disjoint_sup_right_of_disjoint_sup_left ht)).2.2
  have he : gramVolume (Sum.elim (Sum.elim b c) d) = gramVolume (Sum.elim b (Sum.elim c d)) := by
    rw [← gramVolume_reindex (Equiv.sumAssoc _ _ _) (Sum.elim b (Sum.elim c d))]
    congr 1
    funext i
    rcases i with (i | j) | k <;> rfl
  rw [h₁, h₂, vbc, vcd] at he
  have hn := mul_pos (mul_pos ((gramVolume_pos_iff b).mpr hb) ((gramVolume_pos_iff c).mpr hc))
    ((gramVolume_pos_iff d).mpr hd')
  apply mul_right_cancel₀ hn.ne'
  linear_combination he

end Volume

namespace UnramifiedSystem

variable {Z : Type} [CommGroup Z] {T : Subgroup Z}
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Λ : Type v} [SemilatticeSup Λ] (S : UnramifiedSystem T E Λ)

def flipPair (h : S.FullPairs) (l : Λ) : ↥(S.pairs l) → ↥(S.pairs l) :=
  fun b => ⟨(b.val.2, b.val.1), (h.2 l _ _).mpr
    ⟨(sup_comm _ _).trans ((h.2 l _ _).mp b.property).1, ((h.2 l _ _).mp b.property).2.symm⟩⟩

abbrev LeftTriples (l : Λ) := Σ b : ↥(S.pairs l), ↥(S.pairs b.val.1)
abbrev RightTriples (l : Λ) := Σ b : ↥(S.pairs l), ↥(S.pairs b.val.2)

def rotate (h : S.FullPairs) (l : Λ) : S.LeftTriples l → S.RightTriples l := by
  rintro ⟨⟨⟨ij, k⟩, ha⟩, ⟨⟨i, j⟩, hb⟩⟩
  obtain ⟨hl, ht⟩ := (h.2 l ij k).mp ha
  obtain ⟨he, hd⟩ := (h.2 ij i j).mp hb
  rw [← he, h.1] at ht
  refine ⟨⟨(i, j ⊔ k), (h.2 l _ _).mpr ⟨?_, ?_⟩⟩,
    ⟨(j, k), (h.2 (j ⊔ k) _ _).mpr ⟨rfl, ht.mono_left le_sup_right⟩⟩⟩
  · rw [← sup_assoc, he, hl]
  · rw [h.1]
    exact hd.disjoint_sup_right_of_disjoint_sup_left ht

def unrotate (h : S.FullPairs) (l : Λ) : S.RightTriples l → S.LeftTriples l := by
  rintro ⟨⟨⟨i, jk⟩, ha⟩, ⟨⟨j, k⟩, hb⟩⟩
  obtain ⟨hl, ht⟩ := (h.2 l i jk).mp ha
  obtain ⟨he, hd⟩ := (h.2 jk j k).mp hb
  rw [← he, h.1] at ht
  refine ⟨⟨(i ⊔ j, k), (h.2 l _ _).mpr ⟨?_, ?_⟩⟩,
    ⟨(i, j), (h.2 (i ⊔ j) _ _).mpr ⟨rfl, ht.mono_right le_sup_left⟩⟩⟩
  · rw [sup_assoc, he, hl]
  · rw [h.1]
    exact hd.disjoint_sup_left_of_disjoint_sup_right ht

def regroup (h : S.FullPairs) (l : Λ) : S.LeftTriples l ≃ S.RightTriples l where
  toFun := S.rotate h l
  invFun := S.unrotate h l
  left_inv := by
    rintro ⟨⟨⟨ij, k⟩, ha⟩, ⟨⟨i, j⟩, hb⟩⟩
    have he := ((h.2 ij i j).mp hb).1
    subst ij
    rfl
  right_inv := by
    rintro ⟨⟨⟨i, jk⟩, ha⟩, ⟨⟨j, k⟩, hb⟩⟩
    have he := ((h.2 jk j k).mp hb).1
    subst jk
    rfl

variable [FiniteDimensional ℝ E]

theorem ordinaryStep_comm (h : S.FullPairs) (f g : Λ → ℂ) :
    S.ordinaryStep f g = S.ordinaryStep g f := by
  funext l
  let e : ↥(S.pairs l) ≃ ↥(S.pairs l) :=
    ⟨S.flipPair h l, S.flipPair h l, fun _ => rfl, fun _ => rfl⟩
  refine Fintype.sum_equiv e _ _ ?_
  rintro ⟨⟨i, j⟩, hb⟩
  change (measureFactor (S.relative i) (S.relative j) (S.relative l) : ℂ) * f i * g j =
    (measureFactor (S.relative j) (S.relative i) (S.relative l) : ℂ) * g j * f i
  rw [factor_comm, mul_right_comm]

theorem ordinaryStep_assoc (h : S.FullPairs) (f g k : Λ → ℂ) :
    S.ordinaryStep (S.ordinaryStep f g) k = S.ordinaryStep f (S.ordinaryStep g k) := by
  funext l
  unfold ordinaryStep
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [← Fintype.sum_sigma', ← Fintype.sum_sigma']
  refine Fintype.sum_equiv (S.regroup h l) _ _ ?_
  rintro ⟨⟨⟨ij, t⟩, ha⟩, ⟨⟨i, j⟩, hb⟩⟩
  obtain ⟨hl, ht⟩ := (h.2 l ij t).mp ha
  obtain ⟨he, hd⟩ := (h.2 ij i j).mp hb
  subst ij l
  rw [h.1] at ht
  change (measureFactor (S.relative (i ⊔ j)) (S.relative t) (S.relative (i ⊔ j ⊔ t)) : ℂ) *
      ((measureFactor (S.relative i) (S.relative j) (S.relative (i ⊔ j)) : ℂ) * f i * g j) * k t =
    (measureFactor (S.relative i) (S.relative (j ⊔ t)) (S.relative (i ⊔ j ⊔ t)) : ℂ) * f i *
      ((measureFactor (S.relative j) (S.relative t) (S.relative (j ⊔ t)) : ℂ) * g j * k t)
  have hc := congrArg Complex.ofReal (measureFactor_assoc hd ht)
  simp only [h.1, Complex.ofReal_mul, sup_assoc] at hc ⊢
  linear_combination f i * g j * k t * hc

end UnramifiedSystem

theorem WeightTree.eval_perm {I : Type w} {X : Type v} (a b : WeightTree I)
    (hab : a.leaves.Perm b.leaves) (eval : WeightTree I → X) (combine : X → X → X)
    (hcomm : ∀ f g, combine f g = combine g f)
    (hassoc : ∀ f g k, combine (combine f g) k = combine f (combine g k))
    (hjoin : ∀ t u, eval (.join t u) = combine (eval t) (eval u)) : eval a = eval b := by
  let add := fun (f : X) (y : Option X) => some (y.elim f (combine f))
  let step := fun i => add (eval (.single i))
  have : LeftCommutative step := by
    constructor
    intro i j y
    cases y with
    | none => exact congrArg some (hcomm _ _)
    | some g =>
      change some (combine (eval (.single i)) (combine (eval (.single j)) g)) =
        some (combine (eval (.single j)) (combine (eval (.single i)) g))
      rw [← hassoc, hcomm (eval (.single i)), hassoc]
  have fold (t : WeightTree I) (y : Option X) :
      t.leaves.foldr step y = add (eval t) y := by
    induction t generalizing y with
    | single => rfl
    | join t u ht hu =>
      rw [WeightTree.leaves, List.foldr_append, hu, ht, hjoin]
      cases y with
      | none => rfl
      | some g => exact congrArg some (hassoc _ _ _).symm
  have he := hab.foldr_eq (f := step) none
  rw [fold, fold] at he
  exact Option.some.inj he

private theorem ordinary_perm {Z : Type} [CommGroup Z] {T : Subgroup Z}
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Λ : Type v} [SemilatticeSup Λ] (S : UnramifiedSystem T E Λ) (h : S.FullPairs)
    {I : Type w} (a b : WeightTree I) (hab : a.leaves.Perm b.leaves) (r : I → Λ → ℂ) :
    S.ordinary r a = S.ordinary r b := by
  exact WeightTree.eval_perm a b hab (S.ordinary r) S.ordinaryStep (S.ordinaryStep_comm h)
    (S.ordinaryStep_assoc h) (fun _ _ => rfl)

theorem decomposition_independent : DecompositionStatement.{u,v,w,x} := by
  intro Z _ T E _ _ _ Λ _ _ S h
  refine ⟨S.ordinaryStep_comm h, S.ordinaryStep_assoc h, ?_⟩
  intro I a b hab
  refine ⟨ordinary_perm S h a b hab, ?_⟩
  intro hc Ω F r s hs
  exact ((unramifiedDescent S hc).2 F r s hs).2 a b |>.mp
    (Eventually.of_forall fun z => ordinary_perm S h a b hab (r z))

end Langlands.Stabilization.Local.WeightedCharacters
