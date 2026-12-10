import Langlands.Representation.RealReductive.AlgebraicMinimalPrincipalSeriesSubrepresentationStatement
import Langlands.Representation.RealReductive.BasicRepresentation
import Langlands.Representation.RealReductive.InducedRepresentation
import Langlands.Representation.RealReductive.InnerType
import Langlands.Representation.RealReductive.IntegratedOperator
import Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-! # The invariant Paley–Wiener theorem at a fixed radius -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.LinearLieGroup MeasureTheory
open Langlands.Shimura.ClozelRealPlace (IsBiFinite)
open scoped Manifold ContDiff

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- The bilinear form of Clozel–Delorme 1984, §1.6, printed p. 431. -/
private def IsPaleyWienerForm (B : LinearMap.BilinForm ℝ R.lieAlgebra) : Prop :=
  (∀ X Y, B X Y = B Y X) ∧
  (∀ (g : G) X Y, B (R.adjoint g X) (R.adjoint g Y) = B X Y) ∧
  (∀ X Y, B (R.lieCartan X) (R.lieCartan Y) = B X Y) ∧
  (∀ X ∈ R.pSpace, X ≠ 0 → 0 < B X X) ∧
  (∀ X ∈ R.realKAlgebra, X ≠ 0 → B X X < 0)

/-- The squared norm on the split Lie algebra is `B X X`, since `θ X = -X` there. -/
private def splitBall (P : ParabolicPair R) (B : LinearMap.BilinForm ℝ R.lieAlgebra) (r : ℝ) :
    Set P.splitPart :=
  {X | let Y : R.lieAlgebra := ⟨X, P.splitPart_le X.2⟩
       B Y Y ≤ r ^ 2}

/-- The Fourier–Laplace image of the smooth functions supported in the closed ball.
Changing the normalization of Lebesgue measure rescales the input functions. -/
private def IsScalarPaleyWiener (P : ParabolicPair R) (B : LinearMap.BilinForm ℝ R.lieAlgebra)
    (r : ℝ) (F : P.ComplexDual → ℂ) : Prop :=
  letI := moduleNormedRing 𝔸
  letI := moduleNormedAlgebra 𝔸
  letI : MeasurableSpace P.splitPart := borel _
  letI : BorelSpace P.splitPart := ⟨rfl⟩
  let dX := (Module.finBasis ℝ P.splitPart).addHaar
  ∃ φ : P.splitPart → ℂ, ContDiff ℝ ∞ φ ∧ tsupport φ ⊆ splitBall P B r ∧
    ∀ ν, F ν = ∫ X, φ X * Complex.exp (ν X) ∂dX

private abbrev StandardCuspidalParabolic (Pmin : ParabolicPair R) :=
  {P : ParabolicPair R // Pmin.parabolicSubgroup ≤ P.parabolicSubgroup ∧ P.IsCuspidal}

/-- Fineness is a condition on the inducing representation, independent of the exponent. -/
private abbrev FineInducingData (P : ParabolicPair R) :=
  {δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup // P.IsFineBasicData δ 0}

private abbrev TraceFamily (Pmin : ParabolicPair R) :=
  (P : StandardCuspidalParabolic Pmin) → FineInducingData.{u, v, w} P.1 → P.1.ComplexDual → ℂ

/-- Finitely many equivalence classes of inducing representations have nonzero slices. -/
private def HasFiniteInducingSupport {Pmin : ParabolicPair R} (F : TraceFamily.{u, v, w} Pmin) :
    Prop :=
  ∀ (P : StandardCuspidalParabolic Pmin), ∃ D : Finset (FineInducingData.{u, v, w} P.1),
    ∀ (δ : FineInducingData.{u, v, w} P.1), (∃ ν, F P δ ν ≠ 0) →
      ∃ δ' ∈ D, HilbertRepresentation.IsEquivalent δ.1 δ'.1

/-- Equivalence after identifying the acting groups by conjugation or by the zero-Levi
identification for a relative parabolic. -/
private def equivalentAlong {H H' : Type v} [Group H] [Group H']
    [TopologicalSpace H] [TopologicalSpace H'] (e : H ≃* H')
    (δ : HilbertRepresentation.{v, w} H) (δ' : HilbertRepresentation.{v, w} H') : Prop :=
  ∃ L : δ.Space ≃L[ℂ] δ'.Space, ∀ (m : H) (x : δ.Space),
    L (δ.action m x) = δ'.action (e m) (L x)

/-- Conjugation of the zero Levi and split torus, with transport on representations and on
the dual of the split Lie algebra. The identity element also identifies equivalent inducing
models. -/
private def RespectsCompactConjugacy {Pmin : ParabolicPair R} (F : TraceFamily.{u, v, w} Pmin) :
    Prop :=
  ∀ (P Q : StandardCuspidalParabolic Pmin) (k : R.maximalCompact)
    (δ : FineInducingData.{u, v, w} P.1) (δ' : FineInducingData.{u, v, w} Q.1)
    (ν : P.1.ComplexDual) (ν' : Q.1.ComplexDual)
    (eM : P.1.zeroLeviSubgroup ≃* Q.1.zeroLeviSubgroup)
    (eA : P.1.splitPart ≃ₗ[ℝ] Q.1.splitPart),
    (∀ m, (eM m : G) = (k : G) * (m : G) * (k : G)⁻¹) →
    P.1.splitSubgroup.map (MulAut.conj (k : G)).toMonoidHom = Q.1.splitSubgroup →
    (∀ X, (eA X : 𝔸) = R.ad (k : G) (X : 𝔸)) →
    equivalentAlong eM δ.1 δ'.1 →
    (∀ X, ν' (eA X) = ν X) →
    F P δ ν = F Q δ' ν'

/-- The relative parabolic `P ∩ M_Q` in `M_Q`, with split component `A_P ∩ M_Q`. -/
private def IsIntermediateParabolic (P Q : ParabolicPair R) (S : ParabolicPair Q.zeroLevi) :
    Prop :=
  S.parabolicSubgroup = P.parabolicSubgroup.comap Q.zeroLeviSubgroup.subtype ∧
  S.splitSubgroup = P.splitSubgroup.comap Q.zeroLeviSubgroup.subtype ∧
  S.nilradicalSubgroup = P.nilradicalSubgroup.comap Q.zeroLeviSubgroup.subtype ∧
  S.splitPart = P.splitPart ⊓ Q.zeroLevi.lieAlgebra.toSubmodule

/-- The relation from a finite decomposition of the normalized intermediate induction at
exponent zero. The sum of the split Lie algebras identifies the exponent on `Q` with its
extension by zero on the split part of the intermediate parabolic. -/
private def RespectsIntermediateInduction {Pmin : ParabolicPair R}
    (F : TraceFamily.{u, v, w} Pmin) : Prop :=
  ∀ (P Q : StandardCuspidalParabolic Pmin), P.1.parabolicSubgroup ≤ Q.1.parabolicSubgroup →
  ∀ (S : ParabolicPair Q.1.zeroLevi), IsIntermediateParabolic P.1 Q.1 S →
  ∀ (δ : FineInducingData.{u, v, w} P.1) (σ : HilbertRepresentation.{v, w} S.zeroLeviSubgroup)
    (eM : S.zeroLeviSubgroup ≃* P.1.zeroLeviSubgroup),
    (∀ m, (eM m : G) = ((m : Q.1.zeroLeviSubgroup) : G)) →
    equivalentAlong eM σ δ.1 →
    ∀ (T : ℕ) (τ : Fin T → FineInducingData.{u, v, w} Q.1),
      (let π := S.normalizedInduction σ 0
       ∃ L : π.Space ≃L[ℂ] ((l : Fin T) → (τ l).1.Space),
         ∀ (g : Q.1.zeroLeviSubgroup) (x : π.Space) (l : Fin T),
           L (π.action g x) l = (τ l).1.action g (L x l)) →
      ∀ (eA : (Q.1.splitPart × S.splitPart) ≃ₗ[ℝ] P.1.splitPart),
        (∀ X, (eA X : 𝔸) = (X.1 : 𝔸) + (X.2 : 𝔸)) →
        ∀ ν : Q.1.ComplexDual,
          let extension : P.1.ComplexDual :=
            (show Q.1.splitPart →ₗ[ℝ] ℂ from ν).comp
              ((LinearMap.fst ℝ Q.1.splitPart S.splitPart).comp eA.symm.toLinearMap)
          F P δ extension = ∑ l : Fin T, F Q (τ l) ν

private def HasTraceRealization {Pmin : ParabolicPair R}
    [MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)]
    (μ : Measure (⊤ : Subgroup G)) (B : LinearMap.BilinForm ℝ R.lieAlgebra)
    (r : ℝ) (F : TraceFamily.{u, v, w} Pmin) : Prop :=
  ∃ f : G → ℂ,
    (letI := moduleNormedRing 𝔸
     letI := moduleNormedAlgebra 𝔸
     letI := R.expChartedSpace
     ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f) ∧
    HasCompactSupport f ∧ IsBiFinite R.maximalCompact f ∧
    tsupport f ⊆ {g | ∃ (k : R.maximalCompact) (X : Pmin.splitPart) (k' : R.maximalCompact),
      X ∈ splitBall Pmin B r ∧ g = (k : G) * (Pmin.splitPartExp X : G) * (k' : G)} ∧
    ∀ P δ ν, HasTraceOn (P.1.normalizedInduction δ.1 ν).action ⊤ μ f (F P δ ν)

/-- **Invariant Paley–Wiener theorem (S10.3′).** For the real points of a connected reductive
algebraic group and a fixed radius `r > 0`, a family on the fine basic data of the standard
cuspidal parabolics consists of traces of a single bi-`K`-finite smooth test supported in
`K exp(B_r(𝔞_min)) K` if and only if it has finite inducing support, lies in the scalar
Paley–Wiener spaces at radius `r`, and respects compact conjugacy and the intermediate
induction relations. See Clozel–Delorme 1990, Théorème 1, printed p. 195. -/
def InvariantPaleyWienerStatement (R : RealReductiveGroup 𝔸 G)
    [MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)] : Prop :=
  R.IsConnectedRealPoints →
  ∀ (μ : Measure (⊤ : Subgroup G)), μ.IsHaarMeasure →
  ∀ (Pmin : ParabolicPair R), Pmin.IsMinimal →
  ∀ (B : LinearMap.BilinForm ℝ R.lieAlgebra), IsPaleyWienerForm B →
  ∀ (r : ℝ), 0 < r →
  ∀ (F : TraceFamily.{u, v, w} Pmin),
    HasTraceRealization μ B r F ↔
      HasFiniteInducingSupport F ∧
      (∀ P δ, IsScalarPaleyWiener P.1 B r (F P δ)) ∧
      RespectsCompactConjugacy F ∧
      RespectsIntermediateInduction F

end Langlands.RealReductive
