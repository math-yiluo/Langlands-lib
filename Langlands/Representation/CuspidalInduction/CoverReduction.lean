import Langlands.Representation.CuspidalInduction.CoverChains
import Langlands.Representation.CuspidalInduction.CoverSingle
import Langlands.Representation.CuspidalInduction.IdentityCover

/-! Application of functorial descent to genuine representations.
The remaining iterative input is isolated in Chains, at the universe of
the smooth parahoric functors. No admissibility or depth premise remains. -/
noncomputable section
namespace CuspidalInduction.Cover
open Langlands Langlands.Cohomology
open scoped NNReal
universe k u v w t
variable {κ : Type k} [Field κ] {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] {E : Type v} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [T2Space E] {T : Type t} [TopologicalSpace T] [MulAction G T]
    (D : DepthGeometry G T) (pairs : Subgroup G → Subgroup G → Prop)
    {q : E →* G} (χ : q.ker →* κˣ) (ext : Extension q) {p : ℕ}

include ext in
theorem cover_reduction {Apt : Type*} (x : T)
    (hp : (p : κ) ≠ 0) (pro : ∀ y s, IsProPSubgroup p (D.K y s))
    (fg : ZCompact.AlmostFG (Subgroup.center G))
    {B : Subgroup G} (hB : IsOpen (B : Set G)) (localLift : SectionAt q (conjugates B))
    (contracts : ∀ P U, pairs P U → Contracts P U)
    (esc : Escape q (radicals pairs))
    (chart : Apt → T) (pair : ∀ y z : T, ∃ (g : G) (a b : Apt),
      y = g • chart a ∧ z = g • chart b)
    (generated : ∀ s, GeneratedOn (fun y => D.K y s) chart)
    {seg : T → T → Set T} (arcs : HasArcs seg)
    (small : Nontrivial T → Chains.{k,u,v,max v k,t} D pairs χ seg) :
    NaturalChoice D χ (fun A : SmoothRep.{k,v,w} κ E => GenuineCuspidal pairs χ A) := by
  let _ : Nonempty T := ⟨x⟩
  let _ := MulAction.compHom T q
  let C := fun A : SmoothRep.{k,v,w} κ E => GenuineCuspidal pairs χ A
  have adm (A) (h : C A) : IsAdmissible A.representation :=
    (cuspidal_support pairs D x contracts ext fg hB localLift esc A.isSmooth h.1 h.2.2 pro hp).1
  rcases subsingleton_or_nontrivial T with h|h
  · exact single_choice D x ext hp pro hB localLift C (fun _ c => c.1) (fun _ c => c.2.1) adm
  have starts (A) (h : C A) : ∃! i : Splittings D q, Occurring D A.representation i :=
    unique_start D ext A.isSmooth h.1 h.2.1 hp pro hB localLift chart pair generated
  obtain ⟨R,nat⟩ : Chains.{k,u,v,w,t} D pairs χ seg :=
    chains_of_models D pairs χ seg (small h)
  refine choice_of_projectors D ext C (fun _ c => c.1) (fun _ c => c.2.1) adm starts
    (fun i A c a => (R i A ⟨c,a⟩).last)
    (fun i A c a => (R i A ⟨c,a⟩).separated arcs)
    (fun i A c a => (R i A ⟨c,a⟩).nonzero _) ?_ ?_
  · intro i A c a y
    have f := (R i A ⟨c,a⟩).fixed y
    have eq := depth_level D ext c.2.1 a.2 (fun s j hj => a.1.2 ⟨j,hj⟩)
    rw [eq,level_eq] at f
    exact f
  intro i A B c d a b e y v
  let R₁ := R i A ⟨c,a⟩
  let R₂ := R i B ⟨d,b⟩
  have eq := nat i A B ⟨c,a⟩ ⟨d,b⟩ e (max (R₁.dim 0) (R₂.dim 0)) y v
  rw [(R₁.stable (le_max_left _ _)).2,(R₂.stable (le_max_right _ _)).2] at eq
  exact eq

end CuspidalInduction.Cover
