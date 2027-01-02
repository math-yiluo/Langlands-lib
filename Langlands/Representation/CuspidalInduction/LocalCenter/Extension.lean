import Langlands.Representation.CuspidalInduction.LocalCenter.Incidence
import Langlands.Representation.Induction.OpenAdjunction

/-! Incidence above open subgroups. -/
noncomputable section
namespace CuspidalInduction.LocalCenter
open CategoryTheory Langlands Langlands.SmoothRep Langlands.Parahoric.Coefficients
open Langlands.Compact Langlands.Induction
universe uk u
variable {κ : Type uk} [Field κ] {G : Type u} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {H J : Subgroup G} {M : S κ H} {N : S κ J} {e : Sel κ H}

/-- Compact induction along an inclusion in a common ambient group. -/
def induce (h : H ≤ J) (M : S κ H) : S κ J :=
  (smoothCompactInduction κ (H.subgroupOf J)).obj
    (SmoothRep.of (M.representation.comp (Subgroup.subgroupOfEquivOfLe h).toMonoidHom)
      (isSmooth_comp _ ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
        M.isSmooth))

theorem induction_unit (h : H ≤ J) (op : IsOpen (H : Set G)) (M : S κ H) :
    ∃ f : M ⟶ restr h (induce h M), Function.Injective (hom f) ∧
      ∀ (N : S κ J) (g : M ⟶ restr h N), ∃ r : induce h M ⟶ N,
        ∀ x : M, hom r (hom f x) = hom g x := by
  let U := H.subgroupOf J
  have o : IsOpen (U : Set J) := op.preimage continuous_subtype_val
  let σ : Representation κ (H.subgroupOf J) M := M.representation.comp (Subgroup.subgroupOfEquivOfLe h).toMonoidHom
  have s : IsSmooth σ := isSmooth_comp _
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _) M.isSmooth
  let a := unitMap U o σ s
  let f : M ⟶ restr h (induce h M) := ofHom {
    toLinearMap := a.toLinearMap
    isIntertwining' i := a.isIntertwining' ((Subgroup.subgroupOfEquivOfLe h).symm i) }
  refine ⟨f,?_,?_⟩
  · intro x y eq
    change a x = a y at eq
    simpa only [a, unitMap_apply, eval_unitFunction_one] using
      congrArg (fun p => eval U σ p.1 1) eq
  intro N g
  let b : σ.IntertwiningMap (N.representation.comp U.subtype) := {
    toLinearMap := (hom g).toLinearMap
    isIntertwining' i := (hom g).isIntertwining' (Subgroup.subgroupOfEquivOfLe h i) }
  exact ⟨ofHom (cosetSum U o N.representation σ b),cosetSum_comp_unitMap U o N.representation σ s b⟩

variable [CompactSpace J]

theorem Sel.exists_up (h : H ≤ J) (op : IsOpen (H : Set G))
    (uJ : InvertibleProOrder κ J) (m : e.keep M) :
    ∃ N, (e.up h).keep N ∧ Appears M (restr h N) := by
  obtain ⟨f,inj,_⟩ := induction_unit h op M
  let _ := Blocks.nontrivial (e.simple m)
  obtain ⟨x,nz⟩ := exists_ne (0 : M)
  obtain ⟨T,i,_,r,ne⟩ := separate uJ (induce h M) (x := hom f x)
    ((map_ne_zero_iff (hom f) inj).mpr nz)
  have a : Appears M (restr h T) := ⟨f ≫ restrMap h r,x,ne⟩
  exact ⟨T,⟨i,M,m,a⟩,a⟩

theorem finite_detect (uJ : InvertibleProOrder κ J) (U : S κ J) (x : U) :
    ∃ A : Set (S κ J), A.Finite ∧ ∀ (N : S κ J), N.IsIrreducible → ∀ r : U ⟶ N,
      hom r x ≠ 0 → ∃ T ∈ A, Nonempty (T ≅ N) := by
  let W : Submodule κ U := {
    carrier := {y | ∃ A : Set (S κ J), A.Finite ∧ ∀ (N : S κ J), N.IsIrreducible → ∀ r : U ⟶ N,
      hom r y ≠ 0 → ∃ T ∈ A, Nonempty (T ≅ N)}
    zero_mem' := ⟨∅,Set.finite_empty,fun _ _ r nz => (nz (map_zero _)).elim⟩
    add_mem' := by
      rintro a b ⟨A,ha,fa⟩ ⟨B,hb,fb⟩
      refine ⟨A ∪ B,ha.union hb,fun N i r nz => ?_⟩
      by_cases n : hom r a = 0
      · obtain ⟨T,t,e⟩ := fb N i r (by simpa only [map_add,n,zero_add] using nz)
        exact ⟨T,Or.inr t,e⟩
      obtain ⟨T,t,e⟩ := fa N i r n
      exact ⟨T,Or.inl t,e⟩
    smul_mem' := by
      rintro c a ⟨A,ha,fa⟩
      exact ⟨A,ha,fun N i r nz => fa N i r fun eq => nz (by rw [map_smul,eq,smul_zero])⟩ }
  refine Components.test U uJ W ?_ x
  intro T t f y
  exact ⟨{T},Set.finite_singleton T,fun N i r nz =>
    ⟨T,rfl,Appears.iso ⟨f ≫ r,y,nz⟩ t i⟩⟩

theorem finite_above (h : H ≤ J) (op : IsOpen (H : Set G))
    (uJ : InvertibleProOrder κ J) (i : M.IsIrreducible) :
    ∃ A : Set (S κ J), A.Finite ∧ ∀ (N : S κ J), N.IsIrreducible → Appears M (restr h N) →
      ∃ T ∈ A, Nonempty (T ≅ N) := by
  obtain ⟨f,_,ext⟩ := induction_unit h op M
  let _ := Blocks.nontrivial i
  obtain ⟨x,nz⟩ := exists_ne (0 : M)
  obtain ⟨A,ha,w⟩ := finite_detect uJ (induce h M) (hom f x)
  refine ⟨A,ha,fun N j a => ?_⟩
  obtain ⟨g,inj⟩ := a.injective i
  obtain ⟨r,hr⟩ := ext N g
  exact w N j r ((hr x).symm ▸ (map_ne_zero_iff (hom g) inj).mpr nz)

theorem Sel.Finite.up (b : e.Finite) (h : H ≤ J) (op : IsOpen (H : Set G))
    (uJ : InvertibleProOrder κ J) : (e.up h).Finite := by
  obtain ⟨A,ha,w⟩ := b
  let B := {M ∈ A | M.IsIrreducible}
  have hb : B.Finite := ha.subset fun _ m => m.1
  choose U hu p using fun M : B => finite_above h op uJ M.property.2
  let _ := hb.fintype
  refine ⟨⋃ M, U M,Set.finite_iUnion hu,?_⟩
  rintro N ⟨j,M,m,g,x,nz⟩
  obtain ⟨T,t,⟨l⟩⟩ := w m
  let D : B := ⟨T,t,isIrreducible_of_iso l.symm (e.simple m)⟩
  have a : Appears D.val (restr h N) := by
    refine ⟨l.hom ≫ g,hom l.inv x,?_⟩
    change hom (l.inv ≫ l.hom ≫ g) x ≠ 0
    rwa [Iso.inv_hom_id_assoc]
  obtain ⟨P,hp,d⟩ := p D N j a
  exact ⟨P,Set.mem_iUnion.mpr ⟨D,hp⟩,d⟩

end CuspidalInduction.LocalCenter
