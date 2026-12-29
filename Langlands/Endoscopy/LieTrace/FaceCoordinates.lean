import Langlands.Endoscopy.LieTrace.OrbitalFaces
import Langlands.LinearAlgebra.GMFamiliesFaces

/-! # Weights in parabolic coordinates on a face -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted
open Langlands.TraceFormula.Local GMFamily Classical SimultaneousTransfer
open scoped _root_.CategoryTheory.MonObj SimultaneousTransfer.PointInstances
universe u w

section
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G L M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine L.X.left] [LocallyOfFiniteType L.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E}
  (A : ArthurHeights (Iso.refl G) (Iso.refl M) R a) (Q : Finset E)
  (C : LeviCoordinates (Iso.refl G) (Iso.refl L))
  (B : ArthurHeights (Iso.refl L) (Iso.refl M) (leviRoots R Q) a)

/-- Evaluation of the prime weight on the compact factor followed by `g⁻¹`. -/
def facePrime (g : rationalPoints G) (k : C.chart.K) : ℂ :=
  splittingFunction R a Q (faceHeight R a (chamberHeight A (k.val * g⁻¹)) Q)

/-- Compatibility of nested parabolic coordinates for `M ⊆ L ⊆ G`.
The map `p` takes the character height of `L` to the common summand of
the ambient chamber heights. -/
structure RefinesFace (p : (rationalCharacters L →+ ℝ) →ₗ[ℝ] a) : Prop where
  face : Q ∈ faces R a
  compact : C.chart.K = (A.parabolic A.base).chart.K
  factor : ∀ x : rationalPoints G, ∃ (l : rationalPoints L) (n : C.chart.U) (k : C.chart.K),
    x = C.chart.i l * n.val * k.val
  normal : ∀ (l : rationalPoints L) (n : C.chart.U),
    C.chart.i l * n.val * (C.chart.i l)⁻¹ ∈ C.chart.U
  nested : ∀ m, C.chart.i ((B.parabolic B.base).chart.i m) = (A.parabolic A.base).chart.i m
  innerCompact : ∀ k ∈ (B.parabolic B.base).chart.K, C.chart.i k ∈ C.chart.K
  radicals : ∀ S : parabolics (leviRoots R Q) a,
    let P : parabolics R a := ⟨Q ∪ S.val, union_mem_parabolics A.roots face S.property⟩
    C.chart.U ≤ (A.parabolic P).chart.U ∧
      ∀ n ∈ (B.parabolic S).chart.U, C.chart.i n ∈ (A.parabolic P).chart.U
  split : ∀ m, Submodule.inclusion inf_le_left (A.project (localHeight M m).toAdd) =
    p (localHeight L ((B.parabolic B.base).chart.i m)).toAdd +
    Submodule.inclusion inf_le_left (B.project (localHeight M m).toAdd)
  vanishes : ∀ S, (∀ n ∈ (B.parabolic S).chart.U, p (localHeight L n).toAdd = 0) ∧
    ∀ k ∈ (B.parabolic S).chart.K, p (localHeight L k).toAdd = 0
end

/-- Factorization of the face term in the conjugation formula, with
local constancy of its compact coefficient. -/
def FaceCoordinatesStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G L M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine L.X.left] [LocallyOfFiniteType L.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E}
    (A : ArthurHeights (Iso.refl G) (Iso.refl M) R a) (Q : Finset E)
    (C : LeviCoordinates (Iso.refl G) (Iso.refl L))
    (B : ArthurHeights (Iso.refl L) (Iso.refl M) (leviRoots R Q) a)
    (p : (rationalCharacters L →+ ℝ) →ₗ[ℝ] a), RefinesFace A Q C B p →
    ∀ g : rationalPoints G, IsLocallyConstant (facePrime A Q C g) ∧
      ∀ (l : rationalPoints L) (n : C.chart.U) (k : C.chart.K),
        orbitalFaceWeight A Q g (C.chart.i l * n.val * k.val) = arthurOne B l * facePrime A Q C g k

end Langlands.Endoscopy.LieTrace
