import Langlands.Representation.CuspidalInduction.CompactHistory
import Langlands.Representation.CuspidalInduction.UnionRealization

noncomputable section
namespace CuspidalInduction.Cover
open Langlands
open scoped NNReal
universe k u v t w z
variable {κ : Type k} [Field κ] {G : Type u} [Group G] [TopologicalSpace G]
    {E : Type v} [Group E] [TopologicalSpace E] {q : E →* G}
    {T : Type t} [TopologicalSpace T] [MulAction G T] (D : DepthGeometry G T)
    {V : Type w} [AddCommGroup V] [Module κ V] {π : Representation κ E V}
    {W : Type z} [AddCommGroup W] [Module κ W] {σ : Representation κ E W}

theorem compact_appears (a : CompactEquiv π σ) {s : ℝ≥0}
    {j : SectionAt q (fun x => D.K x s)} (hj : Appears j π) : Appears j σ := by
  obtain ⟨x,hx⟩ := Appears.occurs.mp hj
  let _ : CompactSpace (D.K x s) := isCompact_iff_compactSpace.mp (D.compact x s)
  exact Appears.occurs.mpr ⟨x,a.occurs (isCompact_range (j.cont x)) hx⟩

theorem compact_occurring (a : CompactEquiv π σ) {i : Splittings D q}
    (hi : Occurring D π i) : Occurring D σ i := by
  have eq : splittingLevels D q π = splittingLevels D q σ := by
    ext r
    exact exists_congr fun j => ⟨compact_appears D a, compact_appears D a.symm⟩
  exact ⟨eq ▸ hi.1,compact_appears D a hi.2⟩

theorem DepthLaw.start (law : DepthLaw D.K q π) :
    ∃! i : Splittings D q, Occurring D π i := by
  obtain ⟨j,hj⟩ := law.1.1
  have least := law.1
  rw [levels_eq] at least
  refine ⟨⟨_,j.restrict⟩,⟨least,hj⟩,?_⟩
  rintro ⟨s,l⟩ ⟨m,hl⟩
  have eq : s = coverDepth D.K q π := m.unique least
  subst s
  apply congrArg (Sigma.mk _)
  apply (sections q _).injective
  exact law.2 _ _ _ ((occurs_iff _ _).mp hl) ((occurs_iff _ _).mp hj)

variable [IsTopologicalGroup E] {μ : Subgroup κˣ} (e : q.ker ≃* μ)
    {O : Set (T × Submodule κ V)}

theorem RealizesAt.genuine {r : ℝ≥0} {j : At D.K q r}
    (real : RealizesAt D (character e) π ⟨r,j.restrict⟩ O) :
    GenuineOrbit e D.K π j O := by
  let _ := MulAction.compHom T q
  obtain ⟨x,full,ho,U,nz,fix,dim,sm,irr,gen,bij,printed,orb⟩ := real
  refine ⟨x,full,ho,U,nz,fix,dim,sm,irr,?_,bij,printed,orb⟩
  intro ζ
  obtain ⟨hz,act⟩ := gen (e.symm ζ)
  refine ⟨hz,fun w => ?_⟩
  have a := act w
  change U.toRepresentation ⟨_,hz⟩ w = ((e (e.symm ζ)).val : κ) • w at a
  rwa [e.apply_symm_apply] at a

end CuspidalInduction.Cover
