import Langlands.Algebra.ExteriorContraction
import Langlands.Algebra.ExteriorSocleProof

/-! # Lifting through products by contraction operators -/

noncomputable section

universe u v w z

namespace Langlands.Algebra

open Module ExteriorAlgebra Set.powersetCard

namespace ExteriorContraction

variable {F V I M : Type*} [Field F] [AddCommGroup V] [Module F V]
  [LinearOrder I] (b : Basis I F V) [AddCommGroup M] [Module F M]
  [Module (ExteriorAlgebra F V) M]

lemma singleton (i : I) : b.ExteriorAlgebra {i} = ι F (b i) := by
  rw [basis_apply_ofCard b (Finset.card_singleton i), ιMulti_family, ιMulti_succ_apply,
    ιMulti_zero_apply, mul_one, Function.comp_apply]
  have h := (mem_range_ofFinEmbEquiv_symm_iff_mem (ofCard (Finset.card_singleton i)) _).mp
    (Set.mem_range_self (f := (ofFinEmbEquiv.symm (ofCard (Finset.card_singleton i)))) 0)
  rw [show ofFinEmbEquiv.symm (ofCard (Finset.card_singleton i)) 0 = i from
    Finset.mem_singleton.mp h]

lemma lift (D : I → M →ₗ[F] M)
    (h : ∀ i j x, D i (ι F (b j) • x) + ι F (b j) • D i x = if i = j then x else 0)
    (s : Finset I) (x : M) (hx : ∀ i ∈ s, ι F (b i) • x = 0) :
    ∃ y, b.ExteriorAlgebra s • y = x := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
    refine ⟨x, ?_⟩
    rw [basis_apply_ofCard b Finset.card_empty, ιMulti_family, ιMulti_zero_apply, one_smul]
  | @insert i s hi ih =>
    have hix : ι F (b i) • D i x = x := by
      simpa [hx i (Finset.mem_insert_self _ _)] using h i i x
    have hd (j : I) (hj : j ∈ s) : ι F (b j) • D i x = 0 := by
      have hn : i ≠ j := fun e => hi (e.symm ▸ hj)
      simpa [hx j (Finset.mem_insert_of_mem hj), hn] using h i j x
    obtain ⟨y, hy⟩ := ih (D i x) hd
    let a := ofCard (Finset.card_singleton i)
    let c := ofCard (s := s) rfl
    have dis : Disjoint a.val c.val := Finset.disjoint_singleton_left.mpr hi
    have eq : (disjUnion dis).val = insert i s := by
      rw [coe_disjUnion, Finset.disjUnion_eq_union]
      exact Finset.singleton_union _ _
    have hm := basis_mul_of_disjoint b a c dis
    rw [eq, Units.smul_def] at hm
    refine ⟨((permOfDisjoint dis).sign : ℤ) • y, ?_⟩
    rw [smul_comm, ← smul_assoc, ← hm, mul_smul]
    change b.ExteriorAlgebra {i} • b.ExteriorAlgebra s • y = x
    rw [hy, singleton, hix]

lemma free [IsScalarTower F (ExteriorAlgebra F V) M] [Module.Finite F M] [Fintype I]
    (D : I → M →ₗ[F] M)
    (h : ∀ i j x, D i (ι F (b j) • x) + ι F (b j) • D i x = if i = j then x else 0) :
    Module.Free (ExteriorAlgebra F V) M := by
  apply exteriorSocle F V I b M
  intro x hx
  apply lift b D h
  intro i _
  rw [← singleton]
  exact hx _ (Finset.singleton_nonempty i)

lemma rank_one {E R : Type*} [Ring E] [Algebra F E] [Ring R] [Algebra F R]
    [Module.Finite F E] [Module.Finite F R] [Module E R] [IsScalarTower F E R]
    [Module.Free E R] (f : E →ₐ[F] R) (hf : ∀ a x, a • x = f a * x)
    (t : E) (ht : f t ≠ 0) (h : ∀ x, ∃ c : F, f t * x = c • f t) :
    Function.Bijective f := by
  classical
  let J := Module.Free.ChooseBasisIndex E R
  let B : Basis J E R := Module.Free.chooseBasis E R
  have hne : t ≠ 0 := fun e => ht (by rw [e, map_zero])
  have co (j : J) (a : E) : B.repr (a • B j) j = a := by
    rw [map_smul, Finsupp.smul_apply, B.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  obtain ⟨i, hi⟩ : ∃ i, B.repr (f t) i ≠ 0 := by
    by_contra! hz
    apply ht
    apply B.repr.injective
    ext j
    rw [map_zero, hz, Finsupp.zero_apply]
  have uniq (j : J) : j = i := by
    by_contra hn
    obtain ⟨c, hc⟩ := h (B j)
    rw [← hf] at hc
    have hc' : c ≠ 0 := by
      intro e
      rw [e, zero_smul] at hc
      exact hne (by rw [← co j t, hc, map_zero, Finsupp.zero_apply])
    have hz := congrArg (fun x => B.repr x i) hc
    change B.repr (t • B j) i = B.repr (c • f t) i at hz
    rw [map_smul, Finsupp.smul_apply, B.repr_self_apply, ite_eq_right hn, smul_zero,
      LinearMapClass.map_smul_of_tower B.repr c, Finsupp.smul_apply] at hz
    exact (smul_ne_zero hc' hi) hz.symm
  let g : E →ₗ[F] R :=
    { toFun := fun a => a • B i
      map_add' := by intros; rw [add_smul]
      map_smul' := by intros; exact smul_assoc _ _ _ }
  have gi : Function.Injective g := by
    intro a a' e
    exact (co i a).symm.trans ((congrArg (fun x => B.repr x i) e).trans (co i a'))
  have gs : Function.Surjective g := by
    intro x
    refine ⟨B.repr x i, B.repr.injective ?_⟩
    ext j
    rw [uniq j]
    exact co i _
  have fi : Function.Injective f := by
    intro a a' e
    apply gi
    change a • B i = a' • B i
    rw [hf, hf, e]
  exact ⟨fi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (LinearEquiv.ofBijective g ⟨gi, gs⟩).finrank_eq (f := f.toLinearMap)).mp fi⟩

end ExteriorContraction

theorem exteriorContraction : ExteriorContractionStatement.{u,v,w,z} := by
  intro F _ V _ _ I _ _ b
  refine ⟨fun _ _ _ _ _ _ => ExteriorContraction.free b, ?_⟩
  intro R _ _ _ f D h ht
  let : Module (ExteriorAlgebra F V) R := Module.compHom R f.toRingHom
  have : IsScalarTower F (ExteriorAlgebra F V) R :=
    ⟨fun c a x => by
      change f (c • a) * x = c • (f a * x)
      rw [map_smul, smul_mul_assoc]⟩
  have := ExteriorContraction.free b D h
  have : Module.Finite F (ExteriorAlgebra F V) := Module.Finite.of_basis b.ExteriorAlgebra
  obtain ⟨t, ht, hr⟩ := ht
  exact ExteriorContraction.rank_one f (fun _ _ => rfl) t ht hr

end Langlands.Algebra
