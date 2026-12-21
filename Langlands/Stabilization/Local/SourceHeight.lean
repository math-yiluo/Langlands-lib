import Langlands.Stabilization.Local.OrbitalExtension
import Langlands.Stabilization.Local.AffineHeight
import Langlands.Endoscopy.SimultaneousTransfer.Source
import Langlands.Representation.Plancherel.RationalNormKernelTopology
import Langlands.AlgebraicGeometry.PointTopology.RationalPointEvaluation

/-! # Twisted orbital integrals on almost compact tests -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter MeasureTheory
open scoped CategoryTheory.MonObj Topology

namespace Langlands.Stabilization.Local
open Endoscopy Endoscopy.SimultaneousTransfer GroupScheme Plancherel HarmonicAnalysis
open Langlands.AlgebraicGeometry.PointTopology
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]

local instance : TotallyDisconnectedSpace (rationalPoints M) :=
  rationalPoint_totallyDisconnectedSpace_of_localField F M.X

/-- Rational height in coordinates based at an origin of height `o`. -/
def rationalHeightChart (τ : M ≅ M) (o : heightLattice τ) :
    HeightChart (rationalPoints M) (heightLattice τ) where
  linear := (leviHeight τ).rangeRestrict
  origin := o
  loc := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro m
    have h : ∀ᶠ n in 𝓝 m, m⁻¹ * n ∈ rationalCommonNormKernel M :=
      (continuous_const.mul continuous_id).continuousAt.eventually
        ((isOpen_rationalCommonNormKernel M).mem_nhds (by simp))
    filter_upwards [h] with n hn
    rw [← rationalNormLogarithm_ker M, MonoidHom.mem_ker, map_mul, map_inv,
      inv_mul_eq_one] at hn
    apply Subtype.ext
    change (localHeight M n).toAdd.comp _ = (localHeight M m).toAdd.comp _
    simp only [localHeight, MonoidHom.coe_mk, OneHom.coe_mk, hn]

/-- Realization of the orbital quotient by the normalized integrals on actual
rational points. The last two conclusions apply directly to the untruncated
almost compact test. -/
def SourceHeightStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine M.X.left]
    [IsAffineHom M.X.hom] [LocallyOfFiniteType M.X.hom] {τ : M ≅ M} (S : Source τ),
    (∀ o m, (rationalHeightChart τ o).linear (Additive.ofMul (rationalPoints.map τ.hom m)) =
      (rationalHeightChart τ o).linear (Additive.ofMul m)) ∧
    ∃ h : S.Converges, ∀ {A : Type v} [AddCommGroup A] (C : HeightChart (rationalPoints M) A),
      (∀ m, C.linear (Additive.ofMul (rationalPoints.map τ.hom m)) =
        C.linear (Additive.ofMul m)) →
      (∀ g m, C.height ((rationalTwist τ).conj g m) = C.height m) ∧
      ∃ O : OrbitalChart C (Regular τ), O.compact = S.tests h ∧ O.value = S.normalized h ∧
        O.ht = (fun i => C.height i.val) ∧
        ∀ (i : Regular τ) (f : C.ac),
          Integrable (weightedOrbit (rationalTwist τ) i.val (S.le i) S.ω f.val) (S.neutral i).ν ∧
          O.almost.orbital i f = sqrtDiscriminant τ i.val *
            orbital (rationalTwist τ) i.val (S.le i) (S.neutral i) S.ω f.val

end Langlands.Stabilization.Local
