import Langlands.Representation.CuspidalInduction.FromGeometry
import Langlands.Representation.CuspidalInduction.CoverReduction
import Langlands.Representation.CuspidalInduction.LiftDepthGeometry

/-! Construct the entire refinement data from the geometry of the mixed
filtration. The kernel may have order divisible by the residual prime.
No injectivity of the kernel character is needed outside AtStart. -/
noncomputable section
namespace CuspidalInduction.Cover
open Langlands Langlands.Cohomology Langlands.Parahoric.Coefficients
open scoped NNReal
universe k u v w t
variable {κ : Type k} [Field κ]
    {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [T2Space E] [TotallyDisconnectedSpace E] {T : Type t} [TopologicalSpace T]

theorem refine_at [MulAction E T] [ContinuousConstSMul E T] [Nonempty T]
    (seg : T → T → Set T) (K : T → ℝ≥0 → Subgroup E) (M : Geometry E T)
    (e : M.K = K) (f : M.seg = seg)
    {R : Set (Subgroup E)} (laws : Laws κ M R)
    (C : S κ E → Prop) (irr : ∀ A, C A → A.IsIrreducible)
    (units : ∀ A, C A → ∀ x s, Compact.InvertibleProOrder κ (K x s))
    (cus : ∀ A, C A → Vanishes A.representation R)
    (adm : ∀ A, C A → IsAdmissible A.representation) :
    ∃ P : ∀ A, C A → Refinements A seg K,
      ∀ (A B : S κ E) h l (a : A.representation.Equiv B.representation) n x v,
        a.toLinearEquiv ((P A h).P n x v) = (P B l).P n x (a.toLinearEquiv v) := by
  subst K
  subst seg
  have min (A : S κ E) (h : C A) :
      IsLeast (depths A.representation M.K) (depth A.representation M.K) := by
    let _ := Blocks.nontrivial (irr A h)
    exact M.depth_min A.isSmooth
  have fin (A : S κ E) (h : C A) (x : T) :
      FiniteDimensional κ (fixedVectors A.representation (M.K x (depth A.representation M.K))) :=
    (adm A h).2 ⟨_,M.isOpen x _⟩
  exact ⟨fun A h => Phase.chain (units A h) laws A (cus A h) (min A h) (fin A h),
    fun A B h l => Phase.chain_natural (units A h) laws A (cus A h) (min A h) (fin A h)
      B (cus B l) (min B l) (fin B l)⟩

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [MulAction G T] [ContinuousConstSMul G T]
    (D : DepthGeometry G T) (pairs : Subgroup G → Subgroup G → Prop)
    {q : E →* G} (χ : q.ker →* κˣ) (ext : Extension q) {p : ℕ}

def Geometries (κ : Type k) [Field κ] (q : E →* G) (seg : T → T → Set T) : Prop :=
  letI := MulAction.compHom T q
  ∀ i : Splittings D q, ∃ M : Geometry E T, M.K = level D i.2 ∧ M.seg = seg ∧
    Laws κ M (canonicalRadicals pairs q)

include ext in
theorem cover_of_geometry {Apt : Type*} (x : T)
    (hp : (p : κ) ≠ 0) (pro : ∀ y s, IsProPSubgroup p (D.K y s))
    (fg : ZCompact.AlmostFG (Subgroup.center G))
    {B : Subgroup G} (hB : IsOpen (B : Set G)) (localLift : SectionAt q (conjugates B))
    (contracts : ∀ P U, pairs P U → Contracts P U)
    (esc : Escape q (radicals pairs))
    (chart : Apt → T) (pair : ∀ y z : T, ∃ (g : G) (a b : Apt),
      y = g • chart a ∧ z = g • chart b)
    (generated : ∀ s, GeneratedOn (fun y => D.K y s) chart)
    {seg : T → T → Set T} (arcs : HasArcs seg)
    (geo : Nontrivial T → Geometries D pairs κ q seg) :
    NaturalChoice D χ (fun A : SmoothRep.{k,v,w} κ E => GenuineCuspidal pairs χ A) := by
  apply cover_reduction D pairs χ ext x hp pro fg hB localLift contracts esc
    chart pair generated arcs
  intro nt
  let _ : Nonempty T := ⟨x⟩
  let _ := MulAction.compHom T q
  let _ : ContinuousConstSMul E T := ⟨fun e => continuous_const_smul (q e)⟩
  have one (i : Splittings D q) :
      ∃ P : ∀ A : S κ E, AtStart D pairs χ i A → Refinements A seg (level D i.2),
        ∀ (A B : S κ E) h l (a : A.representation.Equiv B.representation) n x v,
          a.toLinearEquiv ((P A h).P n x v) = (P B l).P n x (a.toLinearEquiv v) := by
    obtain ⟨M,e,f,laws⟩ := geo nt i
    exact refine_at seg _ M e f laws _ (fun _ h => h.1.1)
      (fun _ h y s => level_units D i.2 ext hp h.1.2.1.1 y s (pro y s))
      (fun _ h => h.1.2.2) (fun A h =>
        (cuspidal_support pairs D x contracts ext fg hB localLift esc A.isSmooth
          h.1.1 h.1.2.2 pro hp).1)
  choose P nat using one
  exact ⟨P,nat⟩

end CuspidalInduction.Cover
