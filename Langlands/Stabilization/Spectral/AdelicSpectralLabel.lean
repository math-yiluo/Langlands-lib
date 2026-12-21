import Langlands.Stabilization.Spectral.AdelicCharacter
import Langlands.Stabilization.Spectral.SelectionAgreement
import Langlands.Algebra.ComplexifiedEnvelopingAdjoint
import Langlands.Representation.Archimedean.ManifoldTestEnvelopingAction

/-! # Spectral labels of an adelic representation -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj Manifold ContDiff TensorProduct

set_option autoImplicit false

namespace Langlands.Stabilization.Spectral

open Global Global.AdelicGroupPoints Analysis Langlands.Archimedean Shimura Shimura.LevelHecke
open TraceFormula.TwistedDiscrete

universe v

/-- Finite-place compact opens, including the chosen compact open level on each
outside group. Its image is required to be the specified subgroup of adelic points. -/
structure AdelicLevels (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] where
  L : ∀ p : FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p))
  compact : ∀ p, IsCompact (L p : Set (PlaceGroupPoints F G (.inr p)))
  eventual : ∀ x : AdelicGroupPoints F G, ∀ᶠ p : FinitePlace F in Filter.cofinite,
    atPlace F G (.inr p) x ∈ L p
  away : ∀ V : Finset (FinitePlace F), CompactOpenLevel (awayPoints F G V)
  away_eq : ∀ V, (away V).subgroup.map (awayPoints F G V).subtype =
    CanonicalSelectedTrace.outside (G := G) L V

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]

/-- A spherical character outside the indicated places in level-volume-one normalization. -/
abbrev AdelicLevels.Character (K : AdelicLevels F G) (V : Finset (FinitePlace F)) :=
  LevelHeckeAlgebra ℂ (K.away V).subgroup →ₐ[ℂ] ℂ

variable [LocallyOfFiniteType G.X.hom] {D : AdelicTwist F G}

local notation "A" => AdelicGroupPoints F G
local notation "H" => InfiniteAdelicGroupPoints F G
local notation "I∞" => 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F D.dim)

variable (D) in
/-- Hermitian infinitesimal character. The conjugate-linear anti-involution
on the enveloping algebra sends a real Lie generator to its negative. -/
def AdelicTwist.IsHermitian
    (ν : CanonicalInfinitesimalCharacter F G D.smooth) : Prop :=
  letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  letI := InfiniteAdelicGroupPoints.smoothChartedSpace F G D.smooth
  letI := InfiniteAdelicGroupPoints.smoothLieGroup F G D.smooth
  letI : LieGroup I∞ (minSmoothness ℝ 3) H := LieGroup.of_le (n := ∞) (by simp)
  ∀ z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I∞ H)),
    ν ⟨Langlands.Algebra.complexifiedEnvelopingAdjoint (GroupLieAlgebra I∞ H) z.val,
      Langlands.Algebra.complexifiedEnvelopingAdjoint_mem_center _ z.property⟩ = star (ν z)

namespace AdelicOmegaRep

variable (π : AdelicOmegaRep.{0,v} D)

/-- The ordinary representation underlying the twisted one. -/
def ordinary : Representation ℂ A π.V where
  toFun x := (π.rho x).toLinearMap
  map_one' := by rw [map_one]; rfl
  map_mul' x y := by rw [map_mul]; rfl

/-- Existence of a nonzero vector fixed by the compact level outside `V`. -/
def UnramifiedOff (K : AdelicLevels F G) (V : Finset (FinitePlace F)) : Prop :=
  ∃ v : π.V, v ≠ 0 ∧ ∀ x ∈ CanonicalSelectedTrace.outside (G := G) K.L V, π.rho x v = v

/-- Unramified outside `V` with the given spherical character. -/
def HasSphericalLabel (K : AdelicLevels F G) (V : Finset (FinitePlace F))
    (c : K.Character V) : Prop :=
  π.UnramifiedOff K V ∧ HasAwayHeckeCharacter π.ordinary (awayPoints F G V) (K.away V) c ⊤

/-- Infinitesimal character in the weak formulation, evaluated on integrated
vectors against every continuous functional. -/
def HasInfinitesimalLabel (ν : CanonicalInfinitesimalCharacter F G D.smooth) : Prop :=
  letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  letI := InfiniteAdelicGroupPoints.smoothChartedSpace F G D.smooth
  letI := InfiniteAdelicGroupPoints.smoothLieGroup F G D.smooth
  letI : LieGroup I∞ (minSmoothness ℝ 3) H := LieGroup.of_le (n := ∞) (by simp)
  ∀ (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I∞ H)))
    (h : ManifoldTestFunction I∞ H) (v : π.V) (l : π.V →L[ℂ] ℂ),
    (∫ x : H, (leftRegularTestEnvelopingAction I∞ z.val h : H → ℂ) x *
        l (π.rho (ofInfinite F G x) v) ∂Measure.haar) =
      ν z * ∫ x : H, (h : H → ℂ) x * l (π.rho (ofInfinite F G x) v) ∂Measure.haar

/-- Simultaneous infinitesimal and spherical character conditions. -/
def HasSpectralLabel (K : AdelicLevels F G) (V : Finset (FinitePlace F))
    (ν : CanonicalInfinitesimalCharacter F G D.smooth) (c : K.Character V) : Prop :=
  π.HasInfinitesimalLabel ν ∧ π.HasSphericalLabel K V c

end AdelicOmegaRep

end Langlands.Stabilization.Spectral
