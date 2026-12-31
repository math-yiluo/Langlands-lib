import Langlands.Representation.CuspidalInduction.LevelTopology
import Langlands.Representation.CuspidalInduction.LevelDepth
import Langlands.Representation.CuspidalInduction.LeastSection

/-! The mixed filtration for one occurring splitting has the complete depth
geometry upstairs. Its strict cuts have invertible pro-order on both sides
of the starting depth. -/
noncomputable section
namespace CuspidalInduction.Cover
open Langlands Langlands.Compact Langlands.Cohomology
open scoped NNReal
variable {G E T κ : Type*} [Group G] [TopologicalSpace G] [Group E] [TopologicalSpace E]
    [TopologicalSpace T] [MulAction G T] [Field κ] (D : DepthGeometry G T)
    {q : E →* G} {r : ℝ≥0} (j : SectionAt q (fun x => D.K x r))

theorem level_constant (s : ℝ≥0) {x y : T} (h : D.K x s = D.K y s) :
    level D j x s = level D j y s := by
  ext e
  rw [level_mem,level_mem,h]

theorem finite_levels (s : ℝ≥0) : ((fun x => level D j x s) '' D.alcove).Finite := by
  let S := (fun x => D.K x s) '' D.alcove
  let _ : Finite S := D.finite s
  have point (a : S) : ∃ x, D.K x s = a.val := by
    obtain ⟨x,_,eq⟩ := a.property
    exact ⟨x,eq⟩
  choose f hf using point
  apply (Set.finite_range (fun a => level D j (f a) s)).subset
  rintro _ ⟨x,hx,rfl⟩
  let a : S := ⟨_,x,hx,rfl⟩
  exact ⟨a,level_constant D j s (hf a)⟩

theorem level_split (x : T) {s : ℝ≥0} (rs : r ≤ s) :
    level D j x s = ((j.lift x).comp (Subgroup.inclusion (D.antitone x rs))).range := by
  ext e
  rw [level_mem]
  constructor
  · rintro ⟨he,hm⟩
    refine ⟨⟨_,he⟩,?_⟩
    exact (j.unique (hm rs) (x := x) ⟨_,D.antitone x rs he⟩ rfl).symm
  rintro ⟨a,rfl⟩
  rw [MonoidHom.comp_apply,j.proj]
  exact ⟨a.property,fun _ => j.image_lift _⟩

variable [IsTopologicalGroup E] [T2Space E] (ext : Extension q)

def liftedDepth :
    letI := MulAction.compHom T q
    DepthGeometry E T := by
  let _ := MulAction.compHom T q
  exact {
    K := level D j
    J := closedLevel D j
    compact := level_compact D j ext
    isOpen := level_open D j ext
    fixes := fun x s _ he => D.fixes x s ((level_mem D j _ _ _).mp he).1
    conj := level_move D j
    weak := monotone_weak D j
    strict := strict_iff D j
    left := weak_plateau D j
    basis := level_basis D j ext
    nearby := level_near D j
    across := level_across D j
    alcove := D.alcove
    closed := D.closed
    meets := by
      intro x
      obtain ⟨g,hg⟩ := D.meets x
      obtain ⟨a,rfl⟩ := ext.onto g
      exact ⟨a,hg⟩
    finite := finite_levels D j }

variable [IsTopologicalGroup G] [T2Space G] {p : ℕ} {χ : q.ker →* κˣ}

include ext in
omit [IsTopologicalGroup E] [T2Space E] in
theorem level_units (hp : (p : κ) ≠ 0) (inj : Function.Injective χ)
    (x : T) (s : ℝ≥0) (pro : IsProPSubgroup p (D.K x s)) :
    InvertibleProOrder κ (level D j x s) := by
  by_cases h : r ≤ s
  · rw [level_split D j x h]
    exact section_proOrder pro hp _ ((j.cont x).comp (continuous_subtype_val.subtype_mk _))
  rw [level,ite_eq_right h]
  exact preimage_proOrder ext pro hp inj

end CuspidalInduction.Cover
