import Langlands.Representation.Filtration.CentralEigenspaceSplitting

/-!
# Eigenvalues of a central element on the two ends of an exact sequence

Let `A` be a representation with a finite filtration on whose graded pieces a central element
`z` acts by scalars `d i`. This module proves:

* a polynomial in `z` that kills a representation also kills its subrepresentations and
  quotients, so every eigenvalue, and every generalized eigenvalue, of `z` on a subquotient of
  `A` is a root of `∏ i, (X - d i)`; a generalized eigenvalue is an eigenvalue;
* if the scalar `d i` differs from all other `d j`, the `d i`-eigenspace of `z` in `A` embeds
  into the `i`th graded piece;
* if moreover that piece is irreducible, then for an injective intertwiner `A₁ → A` and a
  surjective intertwiner `A → A₂` with zero composite, the eigenvalue `d i` of `z` cannot occur
  on both `A₁` and `A₂`.

The scalars need not be pairwise distinct, unlike in `CentralEigenspaceSplitting`.
-/

noncomputable section

open Polynomial

namespace Langlands.CentralEigenspaceSplitting

universe uK uG uV uW uX

section Linear

variable {k : Type uK} [Field k] {G : Type uG} [Monoid G]
  {V : Type uV} [AddCommGroup V] [Module k V] {W : Type uW} [AddCommGroup W] [Module k W]
  {ρ : Representation k G V} {τ : Representation k G W}

/-- A polynomial in `z` killing the target of an injective intertwiner kills its source. -/
theorem aeval_eq_zero_of_injective (f : τ.IntertwiningMap ρ) (hf : Function.Injective f)
    (z : G) (p : k[X]) (hp : aeval (ρ z) p = 0) : aeval (τ z) p = 0 := by
  ext v
  apply hf
  rw [intertwining_aeval f z p v, hp, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

/-- A polynomial in `z` killing the source of a surjective intertwiner kills its target. -/
theorem aeval_eq_zero_of_surjective (f : ρ.IntertwiningMap τ) (hf : Function.Surjective f)
    (z : G) (p : k[X]) (hp : aeval (ρ z) p = 0) : aeval (τ z) p = 0 := by
  ext w
  obtain ⟨v, rfl⟩ := hf w
  rw [← intertwining_aeval f z p v, hp, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

/-- A generalized eigenvalue of `z` is a root of every polynomial killing the action of `z`. -/
theorem eval_eq_zero_of_genEigenvector (z : G) (p : k[X]) (hp : aeval (ρ z) p = 0) (a : k)
    (m : ℕ) {v : V} (hv : v ≠ 0) (h : ((ρ z - a • 1) ^ m) v = 0) : p.eval a = 0 := by
  by_contra hpa
  have key : ∀ (m : ℕ) (v : V), ((ρ z - a • 1) ^ m) v = 0 → v = 0 := by
    intro m
    induction m with
    | zero =>
      intro v h
      simpa using h
    | succ m ih =>
      intro v h
      rw [pow_succ, Module.End.mul_apply] at h
      have h1 : ρ z v = a • v := by
        have := ih _ h
        rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero] at this
        exact this
      have h2 := Module.End.aeval_apply_of_mem_apply_eq_smul (p := p) h1
      rw [hp, LinearMap.zero_apply] at h2
      exact (smul_eq_zero.mp h2.symm).resolve_left hpa
  exact hv (key m v h)

/-- A nonzero generalized eigenvector of an endomorphism gives an eigenvector for the same
scalar. -/
theorem exists_eigenvector_of_genEigenvector (T : Module.End k V) (a : k) (m : ℕ) {v : V}
    (hv : v ≠ 0) (h : ((T - a • 1) ^ m) v = 0) : ∃ w : V, w ≠ 0 ∧ T w = a • w := by
  have hgen : T.HasGenEigenvalue a m := by
    rw [Module.End.hasGenEigenvalue_iff]
    exact (Submodule.ne_bot_iff _).mpr
      ⟨v, Module.End.mem_genEigenspace_nat.mpr (LinearMap.mem_ker.mpr h), hv⟩
  obtain ⟨w, hw⟩ := (Module.End.hasEigenvalue_of_hasGenEigenvalue hgen).exists_hasEigenvector
  exact ⟨w, hw.2, hw.apply_eq_smul⟩

end Linear

section Filtration

variable {k : Type uK} [Field k] {G : Type uG} [Monoid G] {A : Rep.{uV} k G} {n : ℕ}
  (s : ObjectRepFiltration A n) (z : G) (hz : ∀ g, z * g = g * z) (d : Fin n → k)
  (hgr : ∀ i v, (s.gradedRepresentation i).ρ z v = d i • v)

/-- An interval product of the factors `X - d j` does not vanish at a scalar `d i` that differs
from all other scalars, when `i` lies outside the interval. -/
theorem eval_intervalPoly_ne_zero_of_ne (i : Fin n) (hd : ∀ j, j ≠ i → d j ≠ d i) {a b : ℕ}
    (h : ¬ (a ≤ i.val ∧ i.val < b)) :
    (intervalPoly d a b).eval (d i) ≠ 0 := by
  unfold intervalPoly
  rw [eval_prod, Finset.prod_ne_zero_iff]
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  rw [eval_sub, eval_X, eval_C, sub_ne_zero]
  intro hij
  by_cases hji : j = i
  · subst hji
    exact h hj
  · exact hd j hji hij.symm

include hgr in
/-- The `d i`-eigenspace lies in every step beyond the `i`th. -/
theorem eigenSubrep_le_of_ne (i : Fin n) (hd : ∀ j, j ≠ i → d j ≠ d i) (b : Fin (n + 1))
    (hb : i.val < b.val) :
    eigenSubrep A.ρ z hz (d i) ≤ s.subrepresentation b := by
  intro v hv
  have hv' : A.ρ z v = d i • v := mem_eigenSubrep.mp hv
  have h := aeval_intervalPoly_mem s z d hgr (Fin.last n) b (Fin.le_last b) v
    (by rw [s.subrepresentation_last]; exact mem_top v)
  rw [Fin.val_last, Module.End.aeval_apply_of_mem_apply_eq_smul hv'] at h
  have hne := eval_intervalPoly_ne_zero_of_ne d i hd (a := b) (b := n) (by omega)
  have := (s.subrepresentation b).toSubmodule.smul_mem
    ((eval (d i) (intervalPoly d b n))⁻¹) h
  rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at this

include hgr in
/-- The `d i`-eigenspace meets the steps up to the `i`th trivially. -/
theorem eigenSubrep_inf_eq_bot_of_ne (i : Fin n) (hd : ∀ j, j ≠ i → d j ≠ d i)
    (b : Fin (n + 1)) (hb : b.val ≤ i.val) :
    eigenSubrep A.ρ z hz (d i) ⊓ s.subrepresentation b = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  obtain ⟨hv, hvb⟩ := Submodule.mem_inf.mp hv
  have hv' : A.ρ z v = d i • v := mem_eigenSubrep.mp hv
  have h := aeval_intervalPoly_mem s z d hgr b 0 (Fin.zero_le _) v hvb
  rw [s.subrepresentation_zero, Module.End.aeval_apply_of_mem_apply_eq_smul hv'] at h
  have hne := eval_intervalPoly_ne_zero_of_ne d i hd (a := 0) (b := b) (by omega)
  exact mem_bot_iff.mpr ((smul_eq_zero.mp (mem_bot_iff.mp h)).resolve_left hne)

/-- The graded projection restricted to the eigenspace of a scalar occurring only in the `i`th
graded piece. -/
def eigenToGradedOfNe (i : Fin n) (hd : ∀ j, j ≠ i → d j ≠ d i) :
    (eigenSubrep A.ρ z hz (d i)).toRepresentation.IntertwiningMap
      (s.gradedRepresentation i).ρ where
  toLinearMap := (s.gradedProjection i).hom.toLinearMap ∘ₗ
    Submodule.inclusion (eigenSubrep_le_of_ne s z hz d hgr i hd i.succ (by simp))
  isIntertwining' g := by
    ext v
    exact Rep.hom_comm_apply (s.gradedProjection i) g
      (Submodule.inclusion (eigenSubrep_le_of_ne s z hz d hgr i hd i.succ (by simp)) v)

theorem eigenToGradedOfNe_injective (i : Fin n) (hd : ∀ j, j ≠ i → d j ≠ d i) :
    Function.Injective (eigenToGradedOfNe s z hz d hgr i hd) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  change (s.gradedProjection i).hom
    (Submodule.inclusion (eigenSubrep_le_of_ne s z hz d hgr i hd i.succ (by simp)) v) = 0 at hv
  rw [gradedProjection_eq_zero_iff] at hv
  have hmem : (v : A) ∈ eigenSubrep A.ρ z hz (d i) ⊓ s.subrepresentation i.castSucc :=
    Submodule.mem_inf.mpr ⟨v.2, hv⟩
  rw [eigenSubrep_inf_eq_bot_of_ne s z hz d hgr i hd i.castSucc le_rfl] at hmem
  exact Subtype.ext (mem_bot_iff.mp hmem)

include hz hgr in
/-- Let `f : A₁ → A` be injective and `g : A → A₂` surjective with `g ∘ f = 0`. A scalar `d i`
occurring only in the irreducible `i`th graded piece of `A` is not an eigenvalue of `z` on both
`A₁` and `A₂`. -/
theorem not_eigenvalue_sub_and_quotient (i : Fin n) (hd : ∀ j, j ≠ i → d j ≠ d i)
    (hirr : (s.gradedRepresentation i).ρ.IsIrreducible)
    {V₁ : Type uW} [AddCommGroup V₁] [Module k V₁] {V₂ : Type uX} [AddCommGroup V₂]
    [Module k V₂] (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    (f : ρ₁.IntertwiningMap A.ρ) (hf : Function.Injective f)
    (g : A.ρ.IntertwiningMap ρ₂) (hg : Function.Surjective g)
    (hgf : ∀ u, g (f u) = 0)
    {v₁ : V₁} (hv₁ : v₁ ≠ 0) (h₁ : ρ₁ z v₁ = d i • v₁)
    {v₂ : V₂} (hv₂ : v₂ ≠ 0) (h₂ : ρ₂ z v₂ = d i • v₂) : False := by
  classical
  let E := eigenSubrep A.ρ z hz (d i)
  let φ := eigenToGradedOfNe s z hz d hgr i hd
  have hφ : Function.Injective φ := eigenToGradedOfNe_injective s z hz d hgr i hd
  -- The image of the eigenvector of `A₁` is an eigenvector in `A`.
  have hw₁ : f v₁ ∈ E := by
    apply mem_eigenSubrep.mpr
    rw [← Representation.IntertwiningMap.isIntertwining, h₁, map_smul]
  have hw₁ne : f v₁ ≠ 0 := fun h => hv₁ (hf (h.trans (map_zero f).symm))
  -- A preimage of the eigenvector of `A₂`, projected into the eigenspace.
  obtain ⟨u, rfl⟩ := hg v₂
  let q : k[X] := ∏ j ∈ Finset.univ.erase i, (X - C (d j))
  have hq : (X - C (d i)) * q = ∏ j, (X - C (d j)) :=
    Finset.mul_prod_erase Finset.univ (fun j => X - C (d j)) (Finset.mem_univ i)
  have hqi : q.eval (d i) ≠ 0 := by
    rw [eval_prod, Finset.prod_ne_zero_iff]
    intro j hj
    rw [eval_sub, eval_X, eval_C, sub_ne_zero]
    exact fun h => hd j (Finset.ne_of_mem_erase hj) h.symm
  let w₂ := aeval (A.ρ z) q u
  have hw₂ : w₂ ∈ E := by
    apply mem_eigenSubrep.mpr
    have h0 : aeval (A.ρ z) ((X - C (d i)) * q) u = 0 := by
      rw [hq, aeval_prod_eq_zero s z d hgr]
      rfl
    rw [map_mul, Module.End.mul_apply, aeval_sub, aeval_X, aeval_C, LinearMap.sub_apply,
      sub_eq_zero, Module.algebraMap_end_apply] at h0
    exact h0
  have hgw₂ : g w₂ = q.eval (d i) • g u := by
    change g (aeval (A.ρ z) q u) = _
    rw [intertwining_aeval g z q u, Module.End.aeval_apply_of_mem_apply_eq_smul h₂]
  have hw₂S : ¬ ∃ t, f t = w₂ := by
    rintro ⟨t, ht⟩
    have hz0 : g w₂ = 0 := by
      rw [← ht]
      exact hgf t
    rw [hgw₂] at hz0
    exact hv₂ ((smul_eq_zero.mp hz0).resolve_left hqi)
  -- The part of the eigenspace inside the range of `f`, mapped into the graded piece.
  let R : Subrepresentation (s.gradedRepresentation i).ρ :=
    { toSubmodule :=
        ((LinearMap.range f.toLinearMap).comap E.toSubmodule.subtype).map φ.toLinearMap
      apply_mem_toSubmodule := by
        intro x p hp
        obtain ⟨e, he, rfl⟩ := Submodule.mem_map.mp hp
        refine Submodule.mem_map.mpr ⟨E.toRepresentation x e, ?_, ?_⟩
        · obtain ⟨t, ht⟩ := LinearMap.mem_range.mp (Submodule.mem_comap.mp he)
          refine Submodule.mem_comap.mpr (LinearMap.mem_range.mpr ⟨ρ₁ x t, ?_⟩)
          change f (ρ₁ x t) = A.ρ x (e : A)
          rw [Representation.IntertwiningMap.isIntertwining]
          exact congrArg (A.ρ x) ht
        · exact Representation.IntertwiningMap.isIntertwining _ _ φ x e }
  have hRne : R ≠ ⊥ := by
    intro hR
    have hmem : φ ⟨f v₁, hw₁⟩ ∈ R :=
      Submodule.mem_map.mpr ⟨⟨f v₁, hw₁⟩,
        Submodule.mem_comap.mpr (LinearMap.mem_range.mpr ⟨v₁, rfl⟩), rfl⟩
    rw [hR] at hmem
    have h0 := hφ ((mem_bot_iff.mp hmem).trans (map_zero φ).symm)
    exact hw₁ne (congrArg Subtype.val h0)
  have : (s.gradedRepresentation i).ρ.IsIrreducible := hirr
  have hRtop : R = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top R).resolve_left hRne
  have hmem : φ ⟨w₂, hw₂⟩ ∈ R := by
    rw [hRtop]
    exact mem_top _
  obtain ⟨e, he, hφe⟩ := Submodule.mem_map.mp hmem
  have he' : e = ⟨w₂, hw₂⟩ := hφ hφe
  obtain ⟨t, ht⟩ := LinearMap.mem_range.mp (Submodule.mem_comap.mp he)
  exact hw₂S ⟨t, by rw [he'] at ht; exact ht⟩

end Filtration

end Langlands.CentralEigenspaceSplitting
