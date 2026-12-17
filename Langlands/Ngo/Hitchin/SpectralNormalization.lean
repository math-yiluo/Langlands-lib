import Langlands.Ngo.Hitchin.Cameral
import Langlands.Ngo.DeltaStrata
import Langlands.AlgebraicGeometry.NormalizationGeometricPoints
import Langlands.AlgebraicGeometry.NormalizationKernel
import Mathlib.Topology.LocallyConstant.Basic

/-! # The normalization space of the spectral family -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.SchemeFiberGeometry

namespace Langlands.Ngo.Hitchin

/-- The value of a function on the parameter space is Serre's delta on every
geometric fibre, regardless of the choice of normalization. -/
def IsSpectralDelta {A Y : Scheme.{u}} (y : Y ⟶ A) (δ : A → ℕ) : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (a : Spec (CommRingCat.of K) ⟶ A)
    (Z : Scheme.{u}) (ξ : Z ⟶ pullback y a), IsCurveNormalization ξ →
      δ (a (IsLocalRing.closedPoint K)) = serreDelta (pullback.snd y a) ξ

/-- Ngô §5.1, p. 91. For the spectral cover on the generically regular
semisimple base, the normalization space is of finite type and bijective on
geometric points. The invariants are locally constant there, and delta is
upper semicontinuous on the original parameter space. -/
def SpectralNormalizationStatement : Prop :=
  ∀ (k : Type u) [Field k] (X A : Over (Spec (CommRingCat.of k)))
    [LocallyOfFiniteType A.hom] [QuasiCompact A.hom] (Y : Over A.left)
    (π : Y.left ⟶ (family X A).left),
    π ≫ projection X A = Y.hom → IsGenericallyEtaleCurveCover π (projection X A) →
    (∀ (K : Type u) [Field K] [IsAlgClosed K] (a : Spec (CommRingCat.of K) ⟶ A.left),
      IsReduced (pullback Y.hom a) ∧ StacksIsProjective (pullback.snd Y.hom a) ∧
      HasPureDimension (pullback Y.hom a) 1 ∧
      Nonempty (NormalizationFamily Y.hom a) ∧
      ∀ M : NormalizationFamily Y.hom a, IsCurveNormalization M.ξ) ∧
    ∃ (B : Scheme.{u}) (p : B ⟶ A.left) (M : NormalizationFamily Y.hom p) (δ : A.left → ℕ),
      M.IsUniversal ∧ IsReducedCurveFamily (pullback.snd Y.hom p) ∧
      StacksIsProjective M.proj ∧ IsSeparated p ∧ LocallyOfFiniteType p ∧ QuasiCompact p ∧
      LocallyOfFiniteType (p ≫ A.hom) ∧ QuasiCompact (p ≫ A.hom) ∧
      BijectiveOnGeometricPoints p ∧
      IsLocallyConstant (geometricFiberComponentCount M.proj) ∧
      IsSpectralDelta Y.hom δ ∧ IsLocallyConstant (fun b : B => δ (p b)) ∧
      (Set.range δ).Finite ∧
      ∀ d : ℕ, IsClosed {a | d ≤ δ a} ∧ IsLocallyClosed (deltaStratum (A := A.left) δ d)

end Langlands.Ngo.Hitchin
