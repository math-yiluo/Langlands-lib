import Langlands.Endoscopy.Tempered.WeakPlaces
import Langlands.Endoscopy.Tempered.WeakAssemblyProof

/-! # Assembling determinants and the two finite-place tests -/

noncomputable section
open scoped Classical NumberField
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered.WeakGlobalization
open Langlands.Global NumberField Parameter Parameter.GlobalGL Parameter.LocalKind
  Real.RestrictedTrace Real.Unitary Real.ArthurPlace

universe i k u w t
variable {I : Type i} [Fintype I] {W : Type w} [Group W] [TopologicalSpace W]
  {D : LocalData I W} {C : CuspidalData.{u}} {A : D.Simple C}

private theorem one_parent {B : Type*} {Y : Type*} (F : B → Multiset Y)
    (s : Multiset B) (hn : s.Nodup) (h : ∀ b ∈ s, (F b).card ≤ 1)
    (unique : ∀ b ∈ s, ∀ d ∈ s, F b ≠ 0 → F d ≠ 0 → b = d) : (s.bind F).card ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons b s ih =>
    obtain ⟨hn,hs⟩ := Multiset.nodup_cons.mp hn
    rw [Multiset.cons_bind]
    by_cases hb : F b = 0
    · rw [hb, zero_add]
      exact ih hs (fun a ha => h a (Multiset.mem_cons_of_mem ha))
        (fun a ha d hd => unique a (Multiset.mem_cons_of_mem ha) d (Multiset.mem_cons_of_mem hd))
    have he : s.bind F = 0 := by
      apply Multiset.eq_zero_of_forall_notMem
      intro x hx
      obtain ⟨d,hd,hx⟩ := Multiset.mem_bind.mp hx
      have hne : F d ≠ 0 := by
        intro e
        simp [e] at hx
      have e := unique b (Multiset.mem_cons_self _ _) d (Multiset.mem_cons_of_mem hd) hb hne
      exact hn (e.symm ▸ hd)
    rw [he,add_zero]
    exact h b (Multiset.mem_cons_self _ _)

private theorem sparse {K : Type k} [Field K] [NumberField K] {v : Prime K}
    (B : OrdinaryAt.{i,k,u,w,t} A v) (h : A.Assembled) :
    Sparse (expand B.entries (localize B.f (once (C := C) A.param))) := by
  let F (b : Block C.Class) := (expand B.entries (localize B.f {b})).filter Ramified
  have hid : (expand B.entries (localize B.f (once (C := C) A.param))).filter Ramified =
      A.param.dedup.bind F := by
    simp only [F, once, expand, localize, Multiset.map_singleton, Multiset.singleton_bind,
      Multiset.bind_map, Multiset.filter_bind]
  rw [Sparse,hid]
  have only (i : I) (hi : F (A.entry i) ≠ 0) : some i = B.exception := by
    by_contra he
    apply hi
    apply Multiset.eq_zero_of_forall_notMem
    intro χ hm
    obtain ⟨hm,hr⟩ := Multiset.mem_filter.mp hm
    exact B.outside i he χ hm hr
  apply one_parent F _ (Multiset.nodup_dedup _)
  · intro b hb
    obtain ⟨i,rfl⟩ := (h.support b).mp (Multiset.mem_dedup.mp hb)
    exact B.single i
  · intro b hb d hd
    obtain ⟨i,rfl⟩ := (h.support b).mp (Multiset.mem_dedup.mp hb)
    obtain ⟨j,rfl⟩ := (h.support d).mp (Multiset.mem_dedup.mp hd)
    intro hi hj
    exact congrArg A.entry (Option.some.inj ((only i hi).trans (only j hj).symm))

private theorem parent {V : Type t} [Group V] [TopologicalSpace V]
    (f : Components C nonarchimedean V) (h : A.Assembled)
    {b : Block (LocalLabel nonarchimedean V)} (hb : b ∈ localize f A.param) :
    ∃ i, b ∈ localize f {A.entry i} := by
  obtain ⟨d,hd,rfl⟩ := Multiset.mem_map.mp hb
  obtain ⟨i,rfl⟩ := (h.support d).mp hd
  exact ⟨i,Multiset.mem_map.mpr ⟨_,Multiset.mem_singleton_self _,rfl⟩⟩

private theorem central {P : Setting.{k,u}} [CompactSpace (AdeleQuotient P.E)]
    {A : D.Simple P.C} (H : Places.{i,k,u,w,t} P A) (g : W) :
    H.determinant.finiteComponent H.w₀ (H.ab g) =
    ∏ i, Matrix.GeneralLinearGroup.det (lWeil (D.rep i).val g) ^ D.mult i := by
  let ev : HeckeCharacter P.E →* ℂˣ :=
    { toFun := fun χ => χ.finiteComponent H.w₀ (H.ab g)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  change ev (∏ i, H.omega i ^ D.mult i) = _
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [map_pow]
  exact congrArg (· ^ D.mult i) (H.det i g)

theorem weakPlaces : WeakPlacesStatement.{i,k,u,w,t} := by
  intro I _ W _ _ D P _ A H
  have h : A.Assembled := weakAssembly D A
  refine ⟨central H, ?_, ?_, ?_, ?_⟩
  · intro ha
    rw [Places.determinant, ← Finset.prod_pow]
    apply Finset.prod_eq_one
    intro i _
    rw [← pow_mul, mul_comm, pow_mul, H.quadratic ha i]
    exact @one_pow (HeckeCharacter P.E) _ (D.mult i)
  · intro ha ht
    apply Finset.prod_eq_one
    intro i _
    by_cases hi : D.sign i = true
    · rw [H.alternating ha i hi]
      exact @one_pow (HeckeCharacter P.E) _ (D.mult i)
    obtain ⟨d,hd⟩ := D.parity i (ht.symm ▸ hi)
    rw [hd, ← two_mul, pow_mul, H.quadratic ha i]
    exact @one_pow (HeckeCharacter P.E) _ d
  · intro ha v hv
    refine ⟨?_, sparse (H.diagonal ha v hv) h⟩
    intro b hb
    obtain ⟨i,hi⟩ := parent _ h hb
    exact (H.diagonal ha v hv).diagonal i b hi
  · intro hm v hv
    refine ⟨(H.unitary hm).free v hv, ?_⟩
    intro w hw
    refine ⟨h.generic, ?_⟩
    intro b hb
    obtain ⟨i,hi⟩ := parent _ h hb
    exact (((H.unitary hm).places v hv w hw).spherical i).2 b hi

end Langlands.Endoscopy.Tempered.WeakGlobalization
