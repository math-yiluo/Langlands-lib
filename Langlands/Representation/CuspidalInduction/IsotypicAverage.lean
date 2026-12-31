import Langlands.Representation.CuspidalInduction.Copies
import Langlands.Representation.CuspidalInduction.Initial
/-! Isotypicity of the first projectors. The isotypic component is defined
by all copies of a fixed irreducible representation, in arbitrary universes. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands
universe u v w
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [Module κ V]
    {π : Representation κ G V} {W : Type w} [AddCommGroup W] [Module κ W]

namespace CompactOpenData
variable [TopologicalSpace G] [IsTopologicalGroup G] (A : CompactOpenData κ G)
    (hπ : IsSmooth π) (σ : Representation κ A.H W)

omit [IsTopologicalGroup G] in
theorem copies_fixed (triv : ∀ g w, σ g w = w) :
    copies π σ ≤ fixedVectors π A.H := by
  refine iSup_le fun f => ?_
  rintro _ ⟨w,rfl⟩ g
  change π.comp A.H.subtype g (f w) = f w
  rw [← Representation.IntertwiningMap.isIntertwining σ _ f g w, triv]

theorem copies_killed (irr : σ.IsIrreducible) (nt : ¬ ∀ g w, σ g w = w) :
    copies π σ ≤ LinearMap.ker (A.avg hπ) := by
  let _ : σ.IsIrreducible := irr
  refine iSup_le fun f => ?_
  let τ := Representation.trivial κ A.H V
  let T : σ.IntertwiningMap τ :=
    { toLinearMap := (A.avg hπ).comp f.toLinearMap
      isIntertwining' := by
        intro g
        apply LinearMap.ext
        intro w
        change A.avg hπ (f (σ g w)) = A.avg hπ (f w)
        rw [Representation.IntertwiningMap.isIntertwining σ _ f g w]
        exact A.right hπ g.property (f w) }
  have hz : T = 0 := by
    refine (Representation.IsIrreducible.injective_or_eq_zero T).resolve_left ?_
    intro hi
    exact nt fun g w => hi (Representation.IntertwiningMap.isIntertwining σ τ T g w)
  rintro _ ⟨w,rfl⟩
  change T w = 0
  rw [hz]
  rfl

theorem isotypic (irr : σ.IsIrreducible) :
    (∀ v ∈ copies π σ, A.avg hπ v = v) ∨
    (∀ v ∈ copies π σ, A.avg hπ v = 0) := by
  by_cases ht : ∀ g w, σ g w = w
  · exact Or.inl fun _ hv => A.onFixed hπ (A.copies_fixed σ ht hv)
  · exact Or.inr fun _ hv => A.copies_killed hπ σ irr ht hv

/-- This also proves centrality in End_H without taking a direct sum decomposition. -/
theorem central (T : Module.End κ V)
    (lin : ∀ g ∈ A.H, ∀ v, T (π g v) = π g (T v)) :
    T.comp (A.avg hπ) = (A.avg hπ).comp T := by
  apply LinearMap.ext
  intro v
  change T (A.avg hπ v) = A.avg hπ (T v)
  have ha : T (A.avg hπ v) ∈ fixedVectors π A.H := by
    intro g
    change π g.val (T (A.avg hπ v)) = _
    rw [← lin _ g.property, A.left hπ g.property]
  rw [← A.onFixed hπ ha]
  apply A.constant_on_orbit hπ ((A.avg hπ).comp T)
  intro g hg
  rw [LinearMap.comp_apply,lin g hg,A.right hπ hg]

end CompactOpenData
end CuspidalInduction
