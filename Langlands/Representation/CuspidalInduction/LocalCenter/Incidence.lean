import Langlands.Representation.CuspidalInduction.LocalCenter.Transport
import Langlands.Representation.CuspidalInduction.Blocks

/-! Simple constituents and restriction of natural projectors. -/
noncomputable section
namespace CuspidalInduction.LocalCenter
open CategoryTheory Langlands Langlands.SmoothRep Langlands.Parahoric.Coefficients
open Langlands.Compact
universe uk u
variable {κ : Type uk} [Field κ] {G : Type u} [Group G] [TopologicalSpace G]
  {H J L : Subgroup G} {M : S κ H} {N : S κ J} {e : Sel κ H}

def restrMap (h : H ≤ J) {N P : S κ J} (f : N ⟶ P) : restr h N ⟶ restr h P :=
  ofHom { toLinearMap := (hom f).toLinearMap
          isIntertwining' a := (hom f).isIntertwining' (Subgroup.inclusion h a) }

theorem translate_conj (h : H ≤ J) (N : S κ J) (j : J) (c : MovesGroup (j : G) H H) :
    Conj c (restr h N) (restr h N) (translateBy N.representation j) := by
  intro i (x : N)
  change N.representation j (N.representation (Subgroup.inclusion h i) x) =
    N.representation (j * Subgroup.inclusion h i * j⁻¹) (N.representation j x)
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, inv_mul_cancel_right]

theorem Appears.injective {K : Type u} [Group K] [TopologicalSpace K] {T U : S κ K}
    (a : Appears T U) (i : T.IsIrreducible) : ∃ f : T ⟶ U, Function.Injective (hom f) := by
  obtain ⟨f,x,nz⟩ := a
  let _ : T.representation.IsIrreducible := i
  exact ⟨f, (_root_.Representation.IsIrreducible.injective_or_eq_zero (hom f)).resolve_right
    fun he => nz (by rw [he]; rfl)⟩

theorem Sel.up_self (e : Sel κ H) : e.up le_rfl = e := by
  apply Sel.ext
  intro T
  constructor
  · rintro ⟨it,M,m,a⟩
    obtain ⟨f⟩ := Appears.iso (M := M) (N := T) a (e.simple m) it
    exact e.iso f m
  intro t
  let _ := Blocks.nontrivial (e.simple t)
  obtain ⟨x,hx⟩ := exists_ne (0 : T)
  exact ⟨e.simple t,T,t,𝟙 T,x,hx⟩

variable [IsTopologicalGroup G]

theorem separate {K : Type u} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] (uK : InvertibleProOrder κ K) (U : S κ K) {x : U} (hx : x ≠ 0) :
    ∃ T : S κ K, T.IsIrreducible ∧ Appears T U ∧ ∃ r : U ⟶ T, hom r x ≠ 0 := by
  let R := MonoidAlgebra κ K
  let _ : IsSemisimpleModule R U.representation.asModule :=
    SmoothMaschke.isSemisimpleModule uK U.representation U.isSmooth
  let W := Submodule.span R ({x} : Set U.representation.asModule)
  have nw : W ≠ ⊥ := fun he => hx ((Submodule.mem_bot R (M := U.representation.asModule)).mp
    (he ▸ (show (x : U.representation.asModule) ∈ W from Submodule.subset_span (Set.mem_singleton _))))
  obtain ⟨A,ha,le⟩ := (eq_bot_or_exists_atom_le W).resolve_left nw
  let d := _root_.Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := U.representation)
  let T := U.subrepresentation (d.symm A)
  have it := Components.simple_piece U _ ((d.symm.isAtom_iff A).mpr ha)
  let f := SmoothRep.subtype U (d.symm A)
  obtain ⟨r,hr⟩ := extend_map uK f (fun _ _ a => Subtype.ext a) (𝟙 _)
  let _ := Blocks.nontrivial it
  obtain ⟨y,ny⟩ := exists_ne (0 : T)
  refine ⟨T,it,⟨f,y,fun eq => ny (Subtype.ext eq)⟩,r,fun eq => ny ?_⟩
  let g := _root_.Representation.IntertwiningMap.equivLinearMapAsModule _ _ (hom r)
  have hl : W ≤ LinearMap.ker g := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr eq)
  exact (hr y).symm.trans (show hom r (hom f y) = 0 from hl (le y.property))

theorem Sel.up_trans [CompactSpace J] (e : Sel κ H) (h : H ≤ J) (k : J ≤ L)
    (uJ : InvertibleProOrder κ J) : (e.up h).up k = e.up (h.trans k) := by
  apply Sel.ext
  intro P
  constructor
  · rintro ⟨ip,N,⟨i,M,m,f,x,nz⟩,a⟩
    obtain ⟨g,inj⟩ := a.injective i
    exact ⟨ip,M,m,f ≫ restrMap h g,x,(map_ne_zero_iff (hom g) inj).mpr nz⟩
  rintro ⟨ip,M,m,f,x,nz⟩
  obtain ⟨N,i,a,r,ne⟩ := separate uJ (restr k P) (x := hom f x) nz
  exact ⟨ip,N,⟨i,M,m,f ≫ restrMap h r,x,ne⟩,a⟩

variable [CompactSpace H]

theorem Sel.Invariant.commutes (v : e.Invariant J) (h : H ≤ J)
    (uH : InvertibleProOrder κ H) (N : S κ J) :
    CommutesWith N.representation (e.act uH (restr h N)) := by
  intro j x
  obtain ⟨c,m⟩ := v j j.property
  exact (m.act uH uH (translate_conj h N j c) x).symm

theorem Sel.act_restr_of_keep (h : H ≤ J) (uH : InvertibleProOrder κ H)
    (v : e.Invariant J) (a : (e.up h).keep N) (x : N) : e.act uH (restr h N) x = x := by
  obtain ⟨i,M,m,f,y,nz⟩ := a
  let _ : N.representation.IsIrreducible := i
  let g := Components.arrow (v.commutes h uH N)
  have ne : hom g ≠ 0 := by
    intro eq
    apply nz
    rw [← e.act_of_keep uH m f y]
    change hom g (hom f y) = 0
    rw [eq]
    rfl
  have inj := (_root_.Representation.IsIrreducible.injective_or_eq_zero (hom g)).resolve_right ne
  exact inj ((e.central uH (restr h N)).idem x)

theorem Sel.keep_up_iff (h : H ≤ J) (uH : InvertibleProOrder κ H) (v : e.Invariant J)
    (i : M.IsIrreducible) (j : N.IsIrreducible) (a : Appears M (restr h N)) :
    (e.up h).keep N ↔ e.keep M := by
  refine ⟨fun t => ?_,fun m => ⟨j,M,m,a⟩⟩
  obtain ⟨f,x,nz⟩ := a
  exact by_contra fun nm => nz ((act_restr_of_keep h uH v t (hom f x)).symm.trans
    (e.act_of_not_keep uH i nm f x))

theorem Sel.act_up [CompactSpace J] (h : H ≤ J) (uH : InvertibleProOrder κ H)
    (uJ : InvertibleProOrder κ J) (v : e.Invariant J) (N : S κ J) :
    (e.up h).act uJ N = e.act uH (restr h N) := by
  apply Components.ext N uJ
  intro T i f x
  change (e.up h).act uJ N (hom f x) = (e.selector uH).act _ (hom (restrMap h f) x)
  refine Eq.trans ?_ ((e.selector uH).compatible (restrMap h f) x)
  by_cases t : (e.up h).keep T
  · rw [(e.up h).act_of_keep uJ t]
    exact congrArg (hom f) (act_restr_of_keep h uH v t x).symm
  have hz : e.act uH (restr h T) = 0 := by
    apply Components.ext (restr h T) uH
    intro M im g y
    by_cases m : e.keep M
    · rw [e.act_of_keep uH m]
      exact by_contra fun ne => t ⟨i,M,m,g,y,ne⟩
    exact e.act_of_not_keep uH im m g y
  rw [(e.up h).act_of_not_keep uJ i t]
  change 0 = hom (restrMap h f) (e.act uH (restr h T) x)
  exact (congrArg (hom (restrMap h f)) (LinearMap.congr_fun hz x)).trans (map_zero _) |>.symm

theorem Sel.keep_up_iff_all (h : H ≤ J) (uH : InvertibleProOrder κ H) (v : e.Invariant J)
    (j : N.IsIrreducible) : (e.up h).keep N ↔
      ∀ M : S κ H, M.IsIrreducible → Appears M (restr h N) → e.keep M := by
  refine ⟨fun t M i a => (keep_up_iff h uH v i j a).mp t,fun all => ?_⟩
  let _ := Blocks.nontrivial j
  obtain ⟨x,nz⟩ := exists_ne (0 : N)
  obtain ⟨M,i,a,_⟩ := separate uH (restr h N) (x := x) nz
  exact ⟨j,M,all M i a,a⟩

end CuspidalInduction.LocalCenter
