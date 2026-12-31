import Langlands.Representation.CuspidalInduction.Atomic
import Langlands.Representation.CuspidalInduction.Refinement
import Langlands.Representation.CuspidalInduction.Stalk
import Langlands.Representation.CuspidalInduction.IsotypicAverage

/-! Purification at a fixed point and a fixed depth. Index by all
incident old top cells and all apartments through them. The indexing
type can be empty. Use the ordered averages on the actual stalks. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Langlands.Compact Filter Topology
universe u v w a
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [Module κ V]
    {π : Representation κ G V} {K : Subgroup G} {I : Type w}

theorem central_at_incident {X : Type a} [TopologicalSpace X] [MulAction G X]
    {P : X → Module.End κ V} (equiv : Equivariant π P)
    (J : X → Subgroup G) (old : ∀ x, Central (π.comp (J x).subtype) (P x))
    {x : X} {cell : Set X} {A : Module.End κ V}
    (incident : x ∈ closure cell) (constant : ∀ y ∈ cell, P y = A)
    (near : ∀ᶠ y in 𝓝 x, J y ≤ K ∧ K ≤ MulAction.stabilizer G y) :
    Central (π.comp K.subtype) A := by
  obtain ⟨y,hy,hj,hk⟩ := ((mem_closure_iff_frequently.mp incident).and_eventually near).exists
  rw [← constant y hy]
  apply Central.enlarge hj (old y)
  intro g v
  have h := equiv g.val y v
  rw [MulAction.mem_stabilizer_iff.mp (hk g.property)] at h
  exact h

theorem averaging_central [TopologicalSpace G] [IsTopologicalGroup G]
    (smooth : IsSmooth π) (A : CompactOpenData κ G) :
    Central (π.comp A.H.subtype) (A.avg smooth) := by
  refine ⟨?_,A.avg_idempotent smooth,?_⟩
  · intro g v
    exact (A.right smooth g.property v).trans (A.left smooth g.property v).symm
  intro T h v
  exact (LinearMap.congr_fun (A.central smooth T (fun g hg => h ⟨g,hg⟩)) v).symm

structure Layer (π : Representation κ G V) (K : Subgroup G) (I : Type w) where
  R : I → Module.End κ V
  D : I → Factors π
  same : ∀ i, (D i).K = K
  central : ∀ i, Central (π.comp K.subtype) (R i)

namespace Layer
variable (F : Layer π K I)

def term (i : I) : Submodule κ V := (F.D i).spaceOn (F.R i).range

def space : Submodule κ V := ⨆ i, F.term i

theorem stable_old (i : I) : Stable π (F.D i).K (F.R i).range := by
  rw [F.same]
  exact fun g hg => (F.central i).full.stable ⟨g,hg⟩

theorem le_old (i : I) : F.term i ≤ (F.R i).range := (F.D i).sub (F.stable_old i)

theorem full_term (i : I) : Full (π.comp K.subtype) (F.term i) := by
  have h : Full (π.comp (F.D i).K.subtype) (F.R i).range := by
    rw [F.same];exact (F.central i).full
  have a := (F.D i).full h
  rw [F.same] at a
  exact a

theorem full : Full (π.comp K.subtype) F.space := Full.sum F.full_term

theorem term_eq (i : I) : F.term i = (F.R i).range ⊓ (F.D i).space := by
  apply (F.D i).intersection
  rw [F.same]
  exact F.central i

theorem incl (i : I) : F.term i ≤ F.space := le_iSup F.term i

theorem below (A : Module.End κ V) (faces : ∀ i, ∀ v, A (F.R i v) = F.R i v) :
    F.space ≤ A.range := by
  refine iSup_le fun i => (F.le_old i).trans ?_
  rintro _ ⟨v,rfl⟩
  exact ⟨_,faces i v⟩

section
variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace K] [T2Space K]
    [TotallyDisconnectedSpace K] (hK : InvertibleProOrder κ K) (smooth : IsSmooth π)

def proj (smooth : IsSmooth π) : Module.End κ V :=
  F.full.projection hK (Factors.restricted K smooth).isSmooth

theorem isCentral : Central (π.comp K.subtype) (F.proj hK smooth) :=
  F.full.central hK (Factors.restricted K smooth).isSmooth

theorem range : (F.proj hK smooth).range = F.space :=
  F.full.range hK (Factors.restricted K smooth).isSmooth

theorem refines {A : Module.End κ V} (h : Central (π.comp K.subtype) A)
    (faces : ∀ i, ∀ v, A (F.R i v) = F.R i v) :
    (∀ v, F.proj hK smooth (A v) = F.proj hK smooth v) ∧ ∀ v, A (F.proj hK smooth v) = F.proj hK smooth v :=
  h.smaller (F.isCentral hK smooth) ((F.range hK smooth).le.trans (F.below A faces))

theorem finite {A : Module.End κ V} (fd : FiniteDimensional κ A.range)
    (faces : ∀ i, ∀ v, A (F.R i v) = F.R i v) :
    FiniteDimensional κ (F.proj hK smooth).range := by
  rw [F.range]
  exact FiniteDimensional.of_injective (Submodule.inclusion (F.below A faces))
    (Submodule.inclusion_injective _)

theorem occurrence (S : Subrepresentation (π.comp K.subtype)) (simple : IsAtom S) :
    S.toSubmodule ≤ (F.proj hK smooth).range ↔
      ∃ i, (∃ x ∈ S, F.R i x ≠ 0) ∧ S.toSubmodule ≤ (F.D i).space := by
  let _ : IsSemisimpleModule (MonoidAlgebra κ K) (_root_.Representation.asModule (π.comp K.subtype)) :=
    SmoothMaschke.isSemisimpleModule hK _ (Factors.restricted K smooth).isSmooth
  rw [F.range,space,Full.member F.full_term simple]
  exact exists_congr fun i => by rw [F.term_eq,le_inf_iff,(F.central i).detects simple]

end
end Layer
end CuspidalInduction
