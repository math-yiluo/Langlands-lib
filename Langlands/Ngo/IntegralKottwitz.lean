import Langlands.Ngo.FullPicardWeight
import Langlands.Ngo.KottwitzCosetMass
import Langlands.Ngo.Counting.UnramifiedPicard

/-! # The integral Kottwitz test on algebraic unramified points -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo
open Nonstandard Counting GroupTheory Endoscopy.LocalDuality _root_.Representation
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion BaseChange.Unitary
open Geometry.Building Geometry.Building.Kottwitz
universe u

section

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {J : CommGroupScheme (Spec (.of F))}
local notation "K" => SeparableClosure F
local notation "U" => inertiaFixedField F
local notation "L" => CompletedField F
local notation "Y" => torusAction F K J

/-- The dual point kills every cocharacter representing the Kottwitz invariant
of an integral point over the algebraic maximal unramified extension. -/
def IntegralKottwitzTest (N : IntegralModel ↥𝒪[F] F J.toGrp) (hJ : IsTorus J.toGrp)
    (ξ : fixedDual Y) : Prop :=
  ∀ b : torusKPoints F F J, (baseChangeCoeffEquiv F U J.toGrp).symm b ∈
      N.baseChangeUnramified.integralPoints →
    ∀ x, (torusKottwitz F F J hJ b).toAdd = inertiaProjection F U K Y x →
      ξ.val (Multiplicative.ofAdd x) = 1

/-- The ordinary Galois coinvariant coordinate on every unramified representative. -/
def CosetFibre.OnUnramifiedPoints {d : ReductiveLieOrbit J}
    {M : IntegralModel ↥𝒪[F] F J.toGrp} {ρ : L ≃ₐ[F] L}
    {hρ : ∀ z, ρ z ∈ Set.range (algebraMap ↥𝒪[L] L) ↔ z ∈ Set.range (algebraMap ↥𝒪[L] L)}
    (A : CosetFibre d M L ρ hρ) (hJ : IsTorus J.toGrp) : Prop :=
  ∀ i : U →ₐ[F] L, (∀ a, i a = ((fixedFieldEquiv F).symm a : CompletedField F)) →
    ∀ (b : torusKPoints F F J) x,
      (torusKottwitz F F J hJ b).toAdd = inertiaProjection F U K Y x →
      A.coordinates (twistClass (picardAut M L ρ hρ) (unramifiedPicardClass M i b)) =
        Multiplicative.ofAdd (Coinvariants.mk Y x)

end

/-- Kottwitz coordinates are forced by the algebraic unramified formula. For a
larger integral subgroup the same formula detects descent on the completion. -/
def IntegralKottwitzStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {J : CommGroupScheme (Spec (.of F))} {d : ReductiveLieOrbit J}
    {M : IntegralModel ↥𝒪[F] F J.toGrp} (hJ : IsTorus J.toGrp)
    [GeometricallyConnected M.group.X.hom] (hM : M.IsSmooth),
    let L := CompletedField F
    ∀ {ρ : L ≃ₐ[F] L} {hρ : ∀ z, ρ z ∈ Set.range (algebraMap ↥𝒪[L] L) ↔
        z ∈ Set.range (algebraMap ↥𝒪[L] L)} (A : CosetFibre d M L ρ hρ),
      A.HasKottwitzCoordinates hJ hM →
      A.OnUnramifiedPoints hJ ∧
      (∀ B : CosetFibre d M L ρ hρ, B.OnUnramifiedPoints hJ → B.coordinates = A.coordinates) ∧
      ∀ N : IntegralModel ↥𝒪[F] F J.toGrp,
        (M.baseChangeValued L).integralPoints ≤ (N.baseChangeValued L).integralPoints →
        ∀ ξ : fixedDual (torusAction F (SeparableClosure F) J),
          A.TrivialOnModel N ξ ↔ IntegralKottwitzTest N hJ ξ

end Langlands.Ngo
