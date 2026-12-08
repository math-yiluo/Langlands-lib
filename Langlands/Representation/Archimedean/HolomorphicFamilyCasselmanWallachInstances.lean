import Langlands.Representation.Archimedean.HolomorphicFamilyCasselmanWallachStatement
import Langlands.Representation.RealReductive.Instances.IntertwiningKazhdanPatterson

/-! # Minimal parabolic instances of the holomorphic family statements -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

open Langlands.RealReductive Langlands.KazhdanPatterson NumberField KTheory
open GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold ContDiff Matrix.Norms.Operator

attribute [local instance] trivialCoefficientAction

universe uK uV uE uLie uModel

/-- The two holomorphic family conclusions for minimal parabolic induction on a
linear general linear group, using its matrix charts and the identity covering. -/
def GLMinimalHolomorphicFamilyStatements (F : Type) [RCLike F] (r : ℕ)
    [IsModuleTopology ℝ (Matrix (Fin r) (Fin r) F)]
    (R : RealReductiveGroup (Matrix (Fin r) (Fin r) F) (Langlands.GeneralLinear r F)) : Prop :=
  ∀ (P : ParabolicPair R)
    {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (σ : P.coverM (MonoidHom.id _) →* (V →L[ℂ] V)),
    IsMinimalParabolicPair P → IsContinuousRepresentation σ → IsTopologicallyIrreducible σ →
    HasHolomorphicSchwartzPreimages (MonoidHom.id _) P σ ∧
      ∀ {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
        (π : Langlands.GeneralLinear r F →* (E →L[ℂ] E)),
        HasHolomorphicInducedFamilyLifting (MonoidHom.id _) P σ (matrixModel F r) π

/-- Holomorphic family lifting and Schwartz preimages for minimal parabolics of `GL_r(ℝ)`. -/
def GLRealMinimalHolomorphicFamilyStatement (r : ℕ) : Prop :=
  GLMinimalHolomorphicFamilyStatements.{uV, uE} ℝ r (glReal r)

/-- Holomorphic family lifting and Schwartz preimages for minimal parabolics of `GL_r(ℂ)`. -/
def GLComplexMinimalHolomorphicFamilyStatement (r : ℕ) : Prop :=
  GLMinimalHolomorphicFamilyStatements.{uV, uE} ℂ r (glComplex r)

/-- Holomorphic family lifting and Schwartz preimages for genuine finite-dimensional
irreducible inducing representations of the minimal parabolics of the local
Kazhdan–Patterson double cover at a real place, with the Steinberg kernel map there
specified by the degree-two Weil Hilbert symbol on torus defects. -/
def KPRealPlaceMinimalHolomorphicFamilyStatement : Prop :=
  ∀ (K : Type uK) [Field K] [NumberField K]
    (hζ : (primitiveRoots 2 K).Nonempty) (r : ℕ) (c : ℤ)
    (hc : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection r (placeCompletion K v)).ker ≤
        Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
    (ρ : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity 2 K)
    (J : ∀ v : KTheory.NumberFieldPlace K,
      Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v)))
    (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) 2,
      J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
    (s : ∀ v : KTheory.NumberFieldPlace K,
      J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
    (hs : ∀ v (x : J v), (s v x).right = x.val)
    [∀ v, TopologicalSpace
      ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v).Extension]
    [∀ v, IsTopologicalGroup
      ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v).Extension]
    (_hπ : ∀ v, IsLocalHomeomorph
      (projection ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v)))
    (w : InfinitePlace K) (hw : w.IsReal)
    (_hcoeff : ∀ (α : TypeARoot (r + 1)) (a b : (placeCompletion K (Sum.inr w))ˣ),
      ρ (Sum.inr w) (typeASteinbergDefect α a b) =
        (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ (Sum.inr w) a b)⁻¹),
    let D := WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
    let Cov := (D.localCocycle (Sum.inr w)).Extension
    let p := kpRealPlaceProjection hw r D
    ∀ (P : ParabolicPair (glReal r))
      {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
      (σ : P.coverM p →* (V →L[ℂ] V)) (ε : p.ker →* ℂˣ),
      IsMinimalParabolicPair P → IsContinuousRepresentation σ → IsTopologicallyIrreducible σ →
      Function.Injective ε → P.IsGenuine p ε σ →
      HasHolomorphicSchwartzPreimages p P σ ∧
        ∀ {𝔤 : Type uLie} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤]
          {H : Type uModel} [TopologicalSpace H] (I : ModelWithCorners ℝ 𝔤 H)
          [ChartedSpace H Cov] [LieGroup I ∞ Cov]
          {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
          (π : Cov →* (E →L[ℂ] E)),
          HasCompatibleCoverCharts (R := glReal r) p I →
          HasHolomorphicInducedFamilyLifting p P σ I π

end Langlands.Archimedean
