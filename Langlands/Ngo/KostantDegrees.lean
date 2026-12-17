import Langlands.Ngo.KostantWeights
import Langlands.Ngo.PrincipalHeightProof
import Langlands.Ngo.PrincipalDecomposition
import Langlands.Ngo.ToralRootPrimeProof
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! # Matching invariant degrees with the weights of the principal slice -/

noncomputable section
open MvPolynomial
open scoped TensorProduct
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie
universe u v w z
namespace Langlands.Ngo.Kostant

set_option backward.isDefEq.respectTransparency false

section Toral

variable {k : Type u} [Field k] {κ : Type v} [Finite κ]
  {X : Type w} {Y : Type z} [AddCommGroup X] [AddCommGroup Y]
  [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
  {P : RootDatum κ X Y} [P.IsReduced]

omit [Module.Free ℤ X] [Module.Finite ℤ X] in
lemma homogeneous_linear (B : Module.Basis (Fin (Module.finrank ℤ X)) ℤ X) (a : X) :
    IsHomogeneous (toralCoordinates k B (toralLinear k a)) 1 := by
  unfold toralLinear
  rw [← (B.baseChange k).sum_repr (1 ⊗ₜ[ℤ] a), map_sum, map_sum]
  apply IsHomogeneous.sum
  intro i _
  rw [map_smul, map_smul]
  apply (homogeneousSubmodule _ _ _).smul_mem
  rw [Module.Basis.baseChange_apply]
  change IsHomogeneous (toralCoordinates k B (toralLinear k (B i))) 1
  rw [toralCoordinates_linear]
  apply isHomogeneous_X

/-- The discriminant counts all roots, with both signs. -/
theorem degree_count (jac : ToralJacobianStatement.{u,v,w,z}) (b : P.Base)
    (hc : GoodCharacteristic k b) (F : ToralGenerators k P)
    (B : Module.Basis (Fin (Module.finrank ℤ X)) ℤ X) :
    F.jacobian B ≠ 0 ∧ 2 * ∑ i, (F.degree i - 1) = Nat.card κ := by
  classical
  let := Fintype.ofFinite κ
  obtain ⟨c, eq⟩ := jac k κ X Y P b hc F B
  rw [rootDiscriminant_val, map_prod] at eq
  have nz : F.jacobian B ^ 2 ≠ 0 := by
    rw [eq]
    refine mul_ne_zero (C_ne_zero.mpr c.ne_zero) (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
    exact (map_ne_zero_iff _ (toralCoordinates k B).injective).mpr
      (((toralRootPrime k κ X Y P b hc).1 i).ne_zero)
  refine ⟨fun h => nz (by simp [h]), ?_⟩
  have hJ : IsHomogeneous (F.jacobian B) (∑ i, (F.degree i - 1)) :=
    jacobian_homogeneous (F.homogeneous B)
  have hD := IsHomogeneous.prod Finset.univ
    (fun i => toralCoordinates k B (toralLinear k (P.root i)))
    (fun _ => 1) (fun i _ => homogeneous_linear B (P.root i))
  rw [Nat.mul_comm]
  refine (hJ.pow 2).inj_right ?_ nz
  rw [eq]
  simpa [Nat.card_eq_fintype_card] using hD.C_mul (c : k)

end Toral

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] (p : SplitPinning G)

lemma principalGrade_vanishes (n : ℕ) (hn : coxeterBound p.base < n) :
    principalGrade p (n : ℤ) = ⊥ := by
  let := Fintype.ofFinite p.rootIndex
  rw [principalGrade, ite_eq_right (by omega)]
  refine bot_unique (iSup₂_le fun a ha => ?_)
  have hb : (p.base.height a + 1).toNat ≤ coxeterBound p.base :=
    Finset.le_sup (f := fun j => (p.base.height j + 1).toNat) (Finset.mem_univ _)
  omega

private lemma positive_grade_count {N : ℕ} (hN : coxeterBound p.base < N) :
    2 * (∑ n ∈ Finset.range N, Module.finrank k (principalGrade p ↑(n+1 : ℕ))) =
      Nat.card p.rootIndex := by
  classical
  let := Fintype.ofFinite p.rootIndex
  let neg (a : p.rootIndex) := p.rootDatum.reflectionPerm a a
  have inv : Function.Involutive neg := by
    intro a
    apply p.rootDatum.root.injective
    have h (x) : p.rootDatum.root (neg x) = -p.rootDatum.root x := by
      unfold neg
      rw [p.rootDatum.root_reflectionPerm, p.rootDatum.reflection_apply_self]
    rw [h, h, neg_neg]
  let e : Equiv.Perm p.rootIndex := ⟨neg, neg, inv, inv⟩
  let count (a : p.rootIndex) := ∑ n ∈ Finset.range N,
    if p.base.height a = ((n+1 : ℕ) : ℤ) then 1 else 0
  have cf (a : p.rootIndex) : count a = if 0 < p.base.height a then 1 else 0 := by
    have hb : (p.base.height a + 1).toNat ≤ coxeterBound p.base :=
      Finset.le_sup (f := fun j => (p.base.height j + 1).toNat) (Finset.mem_univ _)
    unfold count
    split
    · rw [Finset.sum_eq_single_of_mem (p.base.height a - 1).toNat
        (Finset.mem_range.mpr (by omega)) (fun i _ hi => ite_eq_right (by omega))]
      exact ite_eq_left (by omega)
    · exact Finset.sum_eq_zero fun n _ => ite_eq_right (by omega)
  have sum : (∑ n ∈ Finset.range N, Module.finrank k (principalGrade p ↑(n+1 : ℕ))) =
      ∑ a, count a := by
    unfold count
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [finrank_principalGrade p _ (by omega), Nat.card_eq_fintype_card,
      Fintype.card_subtype, Finset.sum_boole, Nat.cast_id]
  rw [sum, two_mul]
  calc
    _ = ∑ a, (count (e a) + count a) := by rw [Finset.sum_add_distrib, Equiv.sum_comp]
    _ = ∑ _a : p.rootIndex, (1 : ℕ) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      have h : p.base.height (e a) = -p.base.height a := p.base.height_reflectionPerm_self a
      rw [cf, cf, h]
      have := p.base.height_ne_zero a
      split_ifs <;> omega
    _ = _ := by simp [Nat.card_eq_fintype_card]

private lemma telescope (r c : ℕ → ℕ) (e : ∀ n, c n + r (n+1) = r n) (N : ℕ) :
    (∑ n ∈ Finset.range N, c n) + r N = r 0 ∧
    (∑ n ∈ Finset.range N, n * c n) + N * r N = ∑ n ∈ Finset.range N, r (n+1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have h := congrArg (n * ·) (e n)
    rw [Nat.mul_add] at h
    simp only [Finset.sum_range_succ, Nat.succ_mul]
    have := e n
    constructor <;> omega

private lemma graded_basis {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (C : Submodule k V) (c : ℕ → Submodule k V) (N l : ℕ)
    (hs : C = ⨆ n, c n) (hb : ∀ n, N ≤ n → c n = ⊥)
    (hc : (∑ n ∈ Finset.range N, Module.finrank k (c n)) = l)
    (hl : Module.finrank k C = l) :
    ∃ (b : Module.Basis (Fin l) k C) (h : Fin l → ℕ), (∀ i, (b i : V) ∈ c (h i)) ∧
      ∑ i, h i = ∑ n ∈ Finset.range N, n * Module.finrank k (c n) := by
  classical
  let I := Σ n : Fin N, Fin (Module.finrank k (c n))
  let B (n : Fin N) := Module.finBasis k (c n)
  have cl (n : ℕ) : c n ≤ C := hs.symm ▸ le_iSup c n
  let b (i : I) : C := ⟨B i.1 i.2, cl _ (B i.1 i.2).property⟩
  have card : Fintype.card I = l := by
    unfold I
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact (Fin.sum_univ_eq_sum_range (fun n => Module.finrank k (c n)) N).trans hc
  have hspan : ⊤ ≤ Submodule.span k (Set.range b) := by
    apply (Submodule.map_le_map_iff_of_injective C.injective_subtype _ _).mp
    rw [Submodule.map_subtype_top, Submodule.map_span]
    refine hs.le.trans (iSup_le fun n => ?_)
    by_cases hn : n < N
    · let j : Fin N := ⟨n, hn⟩
      conv_lhs => rw [← (c n).map_subtype_top, ← (B j).span_eq, Submodule.map_span]
      apply Submodule.span_mono
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨b ⟨j,i⟩, ⟨⟨j,i⟩, rfl⟩, rfl⟩
    · rw [hb n (by omega)]
      exact bot_le
  let e : I ≃ Fin l := Fintype.equivFinOfCardEq card
  let B' := basisOfTopLeSpanOfCardEqFinrank b hspan (card.trans hl.symm)
  refine ⟨B'.reindex e, fun i => (e.symm i).1.val, fun i => ?_, ?_⟩
  · rw [Module.Basis.reindex_apply]
    unfold B'
    rw [coe_basisOfTopLeSpanOfCardEqFinrank]
    exact (B (e.symm i).1 (e.symm i).2).property
  · rw [Equiv.sum_comp e.symm (fun i : I => i.1.val), Fintype.sum_sigma]
    simpa [Nat.mul_comm] using Fin.sum_univ_eq_sum_range (fun n => n * Module.finrank k (c n)) N

set_option maxHeartbeats 800000 in
/-- The degrees of a homogeneous basis of the principal centralizer count the positive roots. -/
theorem centralizer_basis (borel : PrincipalBorelStatement.{u}) (hc : GoodCharacteristic k p.base) :
    ∃ (b : Module.Basis (Fin (Module.finrank ℤ (characterLattice p.torus))) k
      (principalCentralizer p)) (h : Fin (Module.finrank ℤ (characterLattice p.torus)) → ℕ),
      (∀ i, (b i).val ∈ principalGrade p ↑(h i)) ∧ 2 * ∑ i, h i = Nat.card p.rootIndex := by
  let : Smooth G.X.hom := p.isConnectedReductive.smooth
  let : FiniteDimensional k (Additive (lieKernel G k)) := Lie.finiteDimensional_lieKernel G
  let N := coxeterBound p.base + 1
  have hb : coxeterBound p.base < N := Nat.lt_succ_self _
  let d (n : ℤ) := Module.finrank k (principalGrade p n)
  let r (n : ℕ) := d n
  let c (n : ℕ) := principalCentralizerGrade p n
  obtain ⟨_, _, _, hs, hl, _, hd⟩ := borel k G p hc
  have he (n : ℕ) : Module.finrank k (c n) + r (n+1) = r n := by
    unfold r
    rw [Nat.cast_add, Nat.cast_one]
    exact (hd n (by omega)).2.2
  obtain ⟨h₀,h₁⟩ := telescope r _ he N
  have hr : r N = 0 := by simp [r, d, principalGrade_vanishes p N hb]
  rw [hr, add_zero] at h₀
  rw [hr, mul_zero, add_zero] at h₁
  have hzero (n) (hn : N ≤ n) : c n = ⊥ := by
    simp only [c, principalCentralizerGrade, principalGrade_vanishes p n (hb.trans_le hn), bot_inf_eq]
  obtain ⟨b,h,hm,hw⟩ := graded_basis (principalCentralizer p) c N _ hs hzero
    (h₀.trans (by unfold r; rw [Nat.cast_zero]; exact finrank_principalGrade_zero p)) hl
  refine ⟨b, h, fun i => (hm i).1, ?_⟩
  rw [hw, h₁]
  exact positive_grade_count p hb

end Langlands.Ngo.Kostant
