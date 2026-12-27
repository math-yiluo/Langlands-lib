import Langlands.Endoscopy.CoTempered.ComponentRationalBruhat
import Langlands.Representation.Aubert.General.CorrectedGradedContraction

/-! # The outside action on rational simple reflections -/

noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Langlands.Endoscopy.CoTempered.ComponentEuler.FixedWeyl.Rational
open Langlands.Aubert.Twisted Langlands.Endoscopy.Classification
open GroupScheme Aubert.General Aubert.General.RationalPointFamily Group.RelativeWeylIndexing
universe u v

section Quotient
open Group.RelativeWeyl
variable {G : Type u} [Group G] (T : Subgroup G) (f : G ≃* G)

private theorem quotientAction (h : T.map f.toMonoidHom = T) :
    ∃ θ : MulAut (Group.RelativeWeyl.Weyl T), ∀ n : Group.RelativeWeyl.normalizer T,
      ∃ n' : Group.RelativeWeyl.normalizer T,
        n'.val = f n.val ∧ QuotientGroup.mk n' = θ (QuotientGroup.mk n) := by
  let N := Group.RelativeWeyl.normalizer T
  have hN : N.map f.toMonoidHom = N := (Subgroup.map_equiv_normalizer_eq T f).trans (by rw [h])
  let e := (f.subgroupMap N).trans (MulEquiv.subgroupCongr hN)
  have he : ∀ x : N, (e x).val = f x.val := fun _ => rfl
  have hD : (denominator T).map e.toMonoidHom = denominator T := by
    ext n
    obtain ⟨x, rfl⟩ := e.surjective n
    rw [Subgroup.mem_map_equiv, e.symm_apply_apply]
    change x.val ∈ Subgroup.centralizer (T : Set G) ↔
      (e x).val ∈ Subgroup.centralizer (T : Set G)
    rw [he, Subgroup.mem_centralizer_iff, Subgroup.mem_centralizer_iff]
    constructor
    · intro hx y hy
      obtain ⟨z, hz, rfl⟩ : ∃ z ∈ T, f z = y := (show y ∈ T.map f.toMonoidHom from h.symm ▸ hy)
      rw [← map_mul, ← map_mul, hx z hz]
    · intro hx y hy
      apply f.injective
      rw [map_mul, map_mul]
      exact hx (f y) (show f y ∈ T by rw [← h]; exact ⟨y, hy, rfl⟩)
  exact ⟨QuotientGroup.congr _ _ e hD, fun n => ⟨e n, he n, rfl⟩⟩
end Quotient

section Coxeter
variable {B : Type u} {W : Type v} [Group W] {Mx : CoxeterMatrix B}
  (cs : CoxeterSystem Mx W) (a : Equiv.Perm B) (θ : MulAut W)

private theorem singleton_cases {i : B} {w : W} (hw : w ∈ standardSubgroup cs {i}) :
    w = 1 ∨ w = cs.simple i := by
  induction hw using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    exact Or.inr (congrArg cs.simple (Finset.mem_singleton.mp hj))
  | one => exact .inl rfl
  | mul x y _ _ hx hy =>
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [cs.simple_mul_simple_self]
  | inv x _ hx => rcases hx with rfl | rfl <;> simp [cs.inv_simple]

private theorem length_le (hs : ∀ i, θ (cs.simple i) = cs.simple (a i)) (w : W) :
    cs.length (θ w) ≤ cs.length w := by
  obtain ⟨l, hl, rfl⟩ := cs.exists_isReduced w
  have hm : ∀ r : List B, θ (cs.wordProd r) = cs.wordProd (r.map a) := by
    intro r
    induction r with
    | nil => simp
    | cons x xs ih => rw [List.map_cons, cs.wordProd_cons, cs.wordProd_cons, map_mul, hs, ih]
  rw [hm, hl.eq]
  simpa only [List.length_map] using cs.length_wordProd_le (l.map a)

theorem length_eq (hs : ∀ i, θ (cs.simple i) = cs.simple (a i)) (w : W) :
    cs.length (θ w) = cs.length w := by
  refine (length_le cs a θ hs w).antisymm ?_
  have hi : ∀ i, θ.symm (cs.simple i) = cs.simple (a.symm i) := by
    intro i
    apply θ.injective
    rw [θ.apply_symm_apply, hs, a.apply_symm_apply]
  simpa only [θ.symm_apply_apply] using length_le cs a.symm θ.symm hi (θ w)

variable [Fintype B] [LinearOrder B]

theorem retained_twice (I : Finset B) : retainedRoots (retainedRoots I) = I := compl_compl I

theorem map_retained (I : Finset B) :
    (retainedRoots I).map a.toEmbedding = retainedRoots (I.map a.toEmbedding) := by
  ext i
  obtain ⟨j, rfl⟩ := a.surjective i
  change a.toEmbedding j ∈ Iᶜ.map a.toEmbedding ↔ a.toEmbedding j ∈ (I.map a.toEmbedding)ᶜ
  rw [Finset.mem_map', Finset.mem_compl, Finset.mem_compl, Finset.mem_map']
end Coxeter

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {L : LocalGroup.{u}}
    [LocallyCompactSpace L.identity.toSubgroup] [NonarchimedeanGroup L.identity.toSubgroup]
    {D : IndexTwo L.identity.toSubgroup} (R : RationalRealization F L.identity.toSubgroup)
    (C : IndexTwo.TerminalData D R.chart.Roots)
    (J : Finset R.chart.Roots) (θ : MulAut (Weyl R.chart.i))

/-- The chart split torus is preserved by the outside action. -/
def StableTorus : Prop :=
  (torusPoints R.chart.i).map ((R.equiv.toMulEquiv.trans C.action.θ.toMulEquiv).trans
    R.equiv.toMulEquiv.symm) = torusPoints R.chart.i

theorem exists_acts (h : StableTorus R C) : ∃ θ, Acts R C θ := by
  obtain ⟨θ, hθ⟩ := quotientAction _ _ h
  refine ⟨θ, fun n => ?_⟩
  obtain ⟨n', hn, hq⟩ := hθ n
  refine ⟨n', ?_, hq⟩
  rw [hn]
  exact R.equiv.apply_symm_apply _

variable (m : R.Matches C.family) (h : Acts R C θ)

include m in
theorem mem_levi (I : Finset R.chart.Roots) (x : R.chart.X) :
    x ∈ levi R.chart.i R.chart.ν I ↔ R.equiv x ∈ C.M (retainedRoots I) := by
  have hm := m.levi (retainedRoots I) x
  change x ∈ levi R.chart.i R.chart.ν (retainedRoots (retainedRoots I)) ↔ _ at hm
  rwa [retained_twice] at hm

include m h in
theorem simple (i : R.chart.Roots) :
    θ ((system R).simple i) = (system R).simple (C.action.a i) := by
  have hw := canonicalLeviWeylIdentification R.chart.reductive R.chart.i R.chart.maximal
    R.chart.ν R.chart.generic
  have hi : (system R).simple i ∈ standardSubgroup (system R) {i} :=
    simple_mem_standardSubgroup _ (Finset.mem_singleton_self _)
  rw [← hw, mem_inclusion_range_iff] at hi
  obtain ⟨n, hn, hnq⟩ := hi
  obtain ⟨n', he, hq⟩ := h n
  have hn' := (C.action.levi _ _).mp ((mem_levi R C m _ _).mp hn)
  rw [← he, map_retained, Finset.map_singleton] at hn'
  have ht : θ ((system R).simple i) ∈ standardSubgroup (system R) {C.action.a i} := by
    rw [← hw, mem_inclusion_range_iff]
    exact ⟨n', (mem_levi R C m _ _).mpr hn', hq.trans (congrArg θ hnq)⟩
  refine (singleton_cases _ ht).resolve_left ?_
  intro hb
  have heq := θ.injective (hb.trans (map_one θ).symm)
  have hc := congrArg (system R).length heq
  simp only [CoxeterSystem.length_simple, CoxeterSystem.length_one, Nat.one_ne_zero] at hc

include m h in
theorem diagram (hJ : J.map C.action.a.toEmbedding = J) : Diagram (system R) J C.action.a θ :=
  ⟨C.square, simple R C θ m h, length_eq _ _ _ (simple R C θ m h), hJ⟩

end Langlands.Endoscopy.CoTempered.ComponentEuler.FixedWeyl.Rational
