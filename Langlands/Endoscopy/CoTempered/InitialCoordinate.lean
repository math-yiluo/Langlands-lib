import Langlands.Endoscopy.CoTempered.InitialPrefix

/-! # The new GL test in the presence of earlier factors -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification GeneralLinear SmoothRep MixedProductTensor
open InitialSites InitialPrefix
open _root_.CategoryTheory
open scoped Classical
universe u g r h

/-- Changing product charts while leaving the GL embedding fixed identifies
the occurrence test on the enlarged Levi with the prescribed residual tensors. -/
def InitialCoordinateStatement : Prop :=
  StarCuspidalSliceStatement.{u,g,r} → StarProductQuotientStatement.{u,g,r} →
  ∀ {G : Type h} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    {M R : Type g} [Group M] [TopologicalSpace M] [Group R] [TopologicalSpace R]
    [IsTopologicalGroup R] [T2Space R] [LocallyCompactSpace R] [TotallyDisconnectedSpace R]
    (e : M ≃ₜ* G × R) (ξ : SmoothRep.{0,h,r} ℂ G), ξ.IsAdmissible → ξ.IsIrreducible →
    ∀ {E : Type u} [Field E] (T : LocalFieldData E) (s : Site.{u,g,r} R T) (H : LocalGroup.{g}),
    letI := T.topology
    ∀ f : M ≃ₜ* GeneralLinear s.n E × H.X,
    (∀ a, e (f.symm (a,1)) = (1,s.coords.symm (a,1))) →
    let z : Site.{u,g,r} M T := ⟨H,s.n,s.pos,f,s.ρ,s.simple,s.cusp⟩
    ∀ (A : SmoothRep.{0,g,r} ℂ R) (_hi : A.IsIrreducible), A.IsAdmissible →
    ∀ ht : ((pack e ξ).obj A).IsIrreducible,
      z.keeps (irreducibleIsoClass ((pack e ξ).obj A) ht) ↔
        ∃ τ : s.H.Irr.{g,r}, Nonempty (A ≅ SmoothRep.pullback s.coords (externalObj (s.ρ,s.H.model τ)))

end Langlands.Endoscopy.CoTempered
