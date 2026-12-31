import Langlands.Representation.CuspidalInduction.Terminal
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands
open scoped NNReal
universe u v w z
variable {G : Type u} [Group G] {X : Type v}
  {V : Type w} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
  {V' : Type z} [AddCommGroup V'] [Module κ V'] {π' : Representation κ G V'}

/-- Isomorphisms preserving the projectors carry their entire nonzero loci to one another. -/
theorem transport_locus (a : Representation.Equiv π π')
    {P : X → Module.End κ V} {Q : X → Module.End κ V'}
    (commutes : ∀ x v, a.toLinearEquiv (P x v) = Q x (a.toLinearEquiv v)) :
    transport a (locus P) = locus Q := by
  have ran (x : X) : (LinearMap.range (P x)).map a.toLinearEquiv.toLinearMap =
      LinearMap.range (Q x) := by
    ext v
    constructor
    · rintro ⟨_,⟨v,rfl⟩,rfl⟩
      exact ⟨a.toLinearEquiv v,(commutes x v).symm⟩
    · rintro ⟨u,rfl⟩
      obtain ⟨v,rfl⟩ := a.toLinearEquiv.surjective u
      exact ⟨_,⟨v,rfl⟩,commutes x v⟩
  have nz (x : X) : P x ≠ 0 ↔ Q x ≠ 0 := by
    constructor
    · intro hp hq
      apply hp
      ext v
      apply a.toLinearEquiv.injective
      simp [commutes,hq]
    · intro hq hp
      apply hq
      ext u
      obtain ⟨v,rfl⟩ := a.toLinearEquiv.surjective u
      rw [← commutes x v, hp]
      exact map_zero _
  ext p
  constructor
  · rintro ⟨⟨x,W⟩,⟨hn,he⟩,rfl⟩
    change W = LinearMap.range (P x) at he
    exact ⟨(nz x).mp hn, he ▸ ran x⟩
  · rintro ⟨hn,he⟩
    refine ⟨(p.1,LinearMap.range (P p.1)),⟨(nz p.1).mpr hn,rfl⟩,?_⟩
    exact Prod.ext rfl ((ran p.1).trans he.symm)

variable [TopologicalSpace G] [IsTopologicalGroup G] [MulAction G X]

/-- Only natural projectors, not natural support representatives, are needed. -/
theorem naturalChoice_of_projectors {K : X → ℝ≥0 → Subgroup G}
    (C : SmoothRep.{uk,u,w} κ G → Prop)
    (P : ∀ A : SmoothRep.{uk,u,w} κ G, C A → X → Module.End κ A)
    (hi : ∀ A, C A → A.IsIrreducible)
    (sep : ∀ A h, SeparatedFamily A.representation (P A h))
    (minimum : ∀ A, C A → IsLeast (depths A.representation K) (depth A.representation K))
    (nonzero : ∀ A h, ∃ x, P A h x ≠ 0)
    (openStab : ∀ x : X, IsOpen (MulAction.stabilizer G x : Set G))
    (fixed : ∀ A h x, LinearMap.range (P A h x) ≤
      fixedVectors A.representation (K x (depth A.representation K)))
    (adm : ∀ A, C A → ∀ x, FiniteDimensional κ
      (fixedVectors A.representation (K x (depth A.representation K))))
    (natural : ∀ A B h k (a : Representation.Equiv A.representation B.representation) x v,
      a.toLinearEquiv (P A h x v) = P B k x (a.toLinearEquiv v)) :
    NaturalChoice K C :=
  ⟨fun A h => locus (P A h),
    fun A h => (sep A h).realizes A.isSmooth (hi A h) (minimum A h)
      (nonzero A h) openStab (fixed A h) (adm A h),
    fun A B h k a => transport_locus a (natural A B h k a)⟩

end CuspidalInduction
