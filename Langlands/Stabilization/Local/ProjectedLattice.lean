import Langlands.Stabilization.Local.SpectralMeasure
import Langlands.Endoscopy.Weighted.CentralizerRealization
import Langlands.Geometry.Building.CocharacterUniformizerEvaluation
import Langlands.Representation.Plancherel.RationalNormKernelTopology

/-! # The height lattice in a realized twisted Levi space -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local

open GroupScheme Endoscopy Endoscopy.Weighted
open Langlands.AlgebraicGeometry.PointTopology

universe u w

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local instance pointTopology (M : GroupScheme (Spec (CommRingCat.of F))) [IsAffine M.X.left] :
    TopologicalSpace (rationalPoints M) := rationalPointTopology F M.X

/-- The height homomorphism in coordinates on the real Levi space. -/
def projectedHeight (M : GroupScheme (Spec (CommRingCat.of F)))
    {V : Type w} [AddCommGroup V] [Module ℝ V] (p : (rationalCharacters M →+ ℝ) →ₗ[ℝ] V) :
    Additive (rationalPoints M) →+ V where
  toFun m := p (localHeight M m.toMul).toAdd
  map_zero' := by simp
  map_add' m n := by simp

/-- The projected lattice of actual rational points and its cocharacter sublattice. -/
def ProjectedLatticeStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    {A₀ A : CommGroupScheme (Spec (CommRingCat.of F))} {i : A₀.toGrp ⟶ G}
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} (Rr : RootRealization i R) (f : A ⟶ A₀) (fM : A.toGrp ⟶ M)
    (θ : rationalPoints M ≃* rationalPoints M)
    (p : (rationalCharacters M →+ ℝ) →ₗ[ℝ] Rr.subtorusSpace f)
    (pair : fixedCharacters M θ → StrongDual ℝ (Rr.subtorusSpace f)),
    (∀ x y, (∀ χ, pair χ x = pair χ y) → x = y) →
    (∀ (χ : fixedCharacters M θ) (h : rationalCharacters M →+ ℝ), pair χ (p h) = h χ.val) →
    Rr.RealizesPairing f fM pair →
    let H := projectedHeight M p
    let L := H.range
    (∀ m, H (Additive.ofMul (θ m)) = H (Additive.ofMul m)) ∧
    (∀ ν : cocharacterLattice A,
      H (Additive.ofMul (rationalPoints.map fM
        (CocharacterUniformizer.latticeSection F A (Multiplicative.ofAdd ν)))) =
      (-Real.log (LocalField.residueCardinality F : ℝ)) •
        (⟨Rr.vector (ν ≫ f), Rr.vector_mem_subtorusSpace f ν⟩ : Rr.subtorusSpace f)) ∧
    DiscreteTopology ↥L ∧ Spectral.FullLattice L ∧
    IsLocallyConstant (fun m => H (Additive.ofMul m)) ∧
    ∀ K : Set (rationalPoints M), IsCompact K → ((fun m => H (Additive.ofMul m)) '' K).Finite

end Langlands.Stabilization.Local
