import Langlands.Representation.Hecke.HyperspecialCornerCommutativityStatement
import Langlands.Representation.Hecke.UnimodularStar
import Langlands.GroupScheme.Torus.FiniteGaloisSplitMaximal
import Langlands.GroupScheme.Reductive.GeometricSimplyConnected
import Mathlib.RingTheory.FiniteType

/-! # Finite generation and the quadratic norm on spherical algebras -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped ValuativeRel CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Hecke

/-- Finite generation of each compact open corner over the complex numbers. -/
def ReductiveCornerFiniteTypeStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G),
    haveI : IsAffineHom G.X.hom := hG.isAffineHom
    haveI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    haveI : Smooth G.X.hom := hG.smooth
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    haveI : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
    letI : MeasurableSpace (rationalPoints G) := borel (rationalPoints G)
    haveI : BorelSpace (rationalPoints G) := ⟨rfl⟩
    ∀ (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
      (ν : Measure (rationalPoints G)) [ν.IsHaarMeasure],
        Algebra.FiniteType ℂ (HeckeAlgebra.Corner ν K hK)

/-- On a nontrivial split simply connected group, no character of a hyperspecial
corner is bounded in the square norm from the identity trace. -/
def SplitSphericalCharacterUnboundedStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsSimplyConnected G),
    HasSplitMaximalTorus G → HasNontrivialPoints G →
    ∀ (M : IntegralModel ↥𝒪[F] F G),
    IsConnectedReductive
      ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj M.group) →
    haveI : IsAffineHom G.X.hom := hG.isSemisimple.isConnectedReductive.isAffineHom
    haveI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    haveI : Smooth G.X.hom := hG.isSemisimple.isConnectedReductive.smooth
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    haveI : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
    letI : MeasurableSpace (rationalPoints G) := borel (rationalPoints G)
    haveI : BorelSpace (rationalPoints G) := ⟨rfl⟩
    ∀ (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G))),
      K.toSubgroup = M.integralPoints →
      ∀ (ν : Measure (rationalPoints G)) [ν.IsHaarMeasure], ν (K : Set _) = 1 →
        ∀ (χ : HeckeAlgebra.Corner ν K hK →ₐ[ℂ] ℂ) (C : ℝ),
          ∃ f : HeckeAlgebra.Corner ν K hK, C * ((star f * f) 1).re < ‖χ f‖ ^ 2

end Langlands.Hecke
