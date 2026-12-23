import Langlands.Stabilization.Local.Weighted.LeviHeight

/-! # Twisted Levi heights and the geometric constant term -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u

/-- Compatibility of the affine height projection with parabolic coordinates,
the normalized constant term, and iterated Levi embeddings. -/
def LeviHeightLaws : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    {θ : G ≅ G} {τ : M ≅ M} (L : LeviCoordinates θ τ),
    let C := twistedHeight θ
    let D := twistedHeight τ
    (∀ m, leviHeightLinear L (D.height m) = C.height (L.chart.i m)) ∧
    (∀ m, leviHeight L (D.height m) = C.height (L.chart.j m)) ∧
    (∀ u : L.chart.U, C.height u.val = 0) ∧
    (∀ (ω : rationalPoints G →* ℂˣ) (f : SchwartzBruhat (rationalPoints G)) b m,
      L.chart.constant ω (C.compactCut b f) m =
        b (leviHeight L (D.height m)) * L.chart.constant ω f m) ∧
    ∀ {N : GroupScheme (Spec (CommRingCat.of F))}
      [IsAffine N.X.left] [LocallyOfFiniteType N.X.hom] {σ : N ≅ N}
      (K : LeviCoordinates τ σ) (P : LeviCoordinates θ σ),
      (∀ n, P.chart.j n = L.chart.j (K.chart.j n)) →
      leviHeight P = leviHeight L ∘ leviHeight K

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.LeviHeightLaws
