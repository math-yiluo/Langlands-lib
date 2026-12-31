import Langlands.Representation.CuspidalInduction.CoverChoice

/-! A singleton reduced building. Its sole occurring space is the whole
carrier. The range of the section is normal by equivariance. -/
noncomputable section
namespace CuspidalInduction.Cover
open Langlands Langlands.Cohomology
open scoped NNReal
universe k u v w t
variable {κ : Type k} [Field κ] {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] {E : Type v} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [T2Space E] {T : Type t} [TopologicalSpace T] [MulAction G T]
    [Subsingleton T] (D : DepthGeometry G T) {q : E →* G} {χ : q.ker →* κˣ}

omit [IsTopologicalGroup G] [T2Space G] [IsTopologicalGroup E] [T2Space E] in
theorem normal_section (i : Splittings D q) (x : T) (e : E) :
    (i.2.lift x).range.map (MulAut.conj e).toMonoidHom = (i.2.lift x).range := by
  have closed (u a : E) (ha : a ∈ (i.2.lift x).range) :
      u*a*u⁻¹ ∈ (i.2.lift x).range := by
    obtain ⟨b,rfl⟩ := ha
    have m := (D.conj (q u) x i.1 _).mp b.property
    rw [show q u • x = x from Subsingleton.elim _ _] at m
    exact ⟨⟨_,m⟩,i.2.equiv u x x b _ rfl⟩
  ext a
  constructor
  · rintro ⟨b,hb,rfl⟩
    exact closed e b hb
  intro ha
  exact ⟨_,closed e⁻¹ a ha,by change e * (e⁻¹*a*(e⁻¹)⁻¹) * e⁻¹ = a; simp [mul_assoc]⟩

theorem single_choice (x : T) (ext : Extension q) {p : ℕ} (hp : (p : κ) ≠ 0)
    (pro : ∀ y s, IsProPSubgroup p (D.K y s))
    {B : Subgroup G} (hB : IsOpen (B : Set G)) (localLift : SectionAt q (conjugates B))
    (C : SmoothRep.{k,v,w} κ E → Prop)
    (hi : ∀ A, C A → A.IsIrreducible) (gen : ∀ A, C A → Genuine χ A.representation)
    (adm : ∀ A, C A → IsAdmissible A.representation) :
    NaturalChoice D χ C := by
  let _ : Nonempty T := ⟨x⟩
  let _ := MulAction.compHom T q
  have start (A) (c : C A) : ∃! i : Splittings D q, Occurring D A.representation i := by
    apply unique_start D ext A.isSmooth (hi A c) (gen A c) hp pro hB localLift
      (fun _ : Unit => x) (fun _ _ => ⟨1,(),(),Subsingleton.elim _ _,Subsingleton.elim _ _⟩)
    exact fun r => ⟨D.K x r,fun _ => ⟨le_rfl,le_sup_left⟩⟩
  refine choice_of_projectors D ext C hi gen adm start (fun _ _ _ _ _ => LinearMap.id)
    ?_ ?_ ?_ (fun _ _ _ _ _ _ _ _ _ _ => rfl)
  · exact fun _ _ _ _ => ⟨fun _ _ _ => rfl,fun _ _ => rfl,
      fun _ _ h => (h (Subsingleton.elim _ _)).elim⟩
  · intro i A h _
    let _ : Nontrivial A := irreducible_nontrivial (hi A h)
    obtain ⟨v,hv⟩ := exists_ne (0 : A)
    exact ⟨x,fun e => hv (congrArg (fun f : Module.End κ A => f v) e)⟩
  intro i A h a y
  obtain ⟨z,hz⟩ := Appears.occurs.mp a.2
  have eq : z = y := Subsingleton.elim _ _
  subst z
  rw [fixed_all_of_normal (hi A h) (normal_section D i y) hz]
  exact le_top

end CuspidalInduction.Cover
