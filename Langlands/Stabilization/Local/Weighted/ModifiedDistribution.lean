import Langlands.Stabilization.Local.Weighted.ModifiedDescent
import Langlands.Stabilization.Local.TwistedSingular

/-! # Height projections for the modified point distribution -/

noncomputable section
open CategoryTheory AlgebraicGeometry Classical MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer TraceFormula.Local
open GMFamily Twisted
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe w

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- A single array of chamber heights gives all the relative heights of
`D` at `g` by projection, allowing a common translation for each Levi. -/
def HeightsAt {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    {θ : G ≅ G} {τ : M ≅ M}
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E} {T : Type} [Fintype T]
    (D : ArthurData θ τ R a T) (g : rationalPoints G) (H : Finset E → a) : Prop :=
  (∃ z : a, ∀ P : parabolics R a, H P.val =
    z + Submodule.inclusion inf_le_left (D.A.height P g)) ∧
  ∀ L : leviSpaces R a, L.val ≠ a → ∃ z : L.val, ∀ S : parabolics R L.val,
    ∀ P ∈ parabolics R a, S.val ⊆ P →
      L.val.orthogonalProjectionOnto (H P : E) =
        z + Submodule.inclusion inf_le_left ((D.larger L).heights.height S g)

variable {X M : SourceSpace F} {L : SourceLevi X M} {p : rationalPoints M.G}
  (A : PointPerturbation.{w} L p)
  (B : ∀ S, PerturbationFace A.D A.jordan A.C A.measure X.D.ω S)

/-- In face coordinates `g = i(x) u k`, restriction of the ambient array to
the chambers of that face gives the lower heights at `x`. -/
def FaceHeights : Prop :=
  ∀ g, ∃ H, HeightsAt A.D g H ∧ ∀ S : faces A.R A.a,
    ∃ x, ∃ u : (B S).P.chart.U, ∃ k : (B S).P.chart.K,
      g = (B S).P.chart.i x * (u.val * k.val) ∧
      HeightsAt (B S).D x (fun P => H (S.val ∪ P))

end Langlands.Stabilization.Local.Weighted
