import Langlands.Stabilization.Ordinary.Local.EndoscopicGermCoordinates
import Langlands.Stabilization.Ordinary.Local.StableGermReindexing
import Langlands.Stabilization.Ordinary.Local.RowGermCoordinates

/-! # Stable germ coordinates at the inner Levi datum -/

open Filter Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted

set_option autoImplicit false
universe w

namespace Langlands.Stabilization.Ordinary.Local

/-- Full ambient coordinates in (3.5), with stable coordinates at the original
and intermediate Levis for the regrouped proper part of (3.6). -/
def StableGermCoordinateLaw {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {t : LocalTriplet X} {L : SourceLevi X M} {D : GermCentre M} (U : GermCentre X)
    {S : StableInputs t L} {P : StabilityDomain} {Q : StableGermDomain} {H : Type} [Fintype H]
    (Z : LocalSystemB X) (m : H → StableGermTerm P Q S D)
    (s : Dist M.tests →ₗ[ℂ] Dist X.tests) : Prop :=
  let B := stableSourceOver M S.levi (D.param.fibre D.c)
  let V := fun l => stableSourceOver (m l).levi.Y (m l).rows.levi
    ((m l).target.param.fibre (m l).target.c)
  ∀ (I J : Type w) [Fintype I] [Fintype J] (K : H → Type w) [∀ l, Fintype (K l)]
    (a : Module.Basis I ℂ U.distributions) (b : Module.Basis J ℂ B)
    (c : ∀ l, Module.Basis (K l) ℂ (V l)) (f : X.tests.Q),
    ∀ᶠ δ in D.near (stableEquisingularSupport L S.levi),
      S.integral Z δ f =
        (∑ i, rowGermCoord a (s δ) i * (a i).val f) +
        ((∑ j, rowGermCoord b (D.ordinary δ) j * S.integral Z (b j).val f) +
        ∑ l, ∑ k, rowGermCoord (c l) ((m l).g δ) k *
          (m l).rows.integral Z (c l k).val f)

/-- Compute the top term by stable subtraction and characterize its stability
by the behavior of the integral on tests in the ambient stable kernel. -/
def StableGermCoordinatesStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (X M : SourceSpace F)
    (t : LocalTriplet X) (L : SourceLevi X M) (D : GermCentre M) (U : GermCentre X)
    (S : StableInputs t L) (Z : LocalSystemB X) (A : SystemDomain)
    (P : StabilityDomain) (Q : StableGermDomain) (H : Type) [Fintype H]
    (m : H → StableGermTerm P Q S D) (C : ∀ l, ComparisonInputsB t (m l).levi.upper)
    (k : ∀ l, Dist M.tests →ₗ[ℂ] Dist (m l).levi.Y.tests)
    (g : Dist M.tests →ₗ[ℂ] Dist X.tests)
    (R h : ∀ j, Dist M.tests →ₗ[ℂ] Dist (S.E.target j).Y.tests),
    LocalInductionHypotheses A.assertion t L →
    LocalInductionHypotheses (StabilityAssertion P) t L →
    LocalInductionHypotheses (StableGermAssertion Q) t L →
    (∀ l, A (C l) ∧ (C l).inner = (m l).rows) →
    let N := stableEquisingularSupport L S.levi
    let I := (S.invariant Z).integral
    let J := ∑ l, ((m l).rows.invariant Z).integral.comp (k l)
    let T := ∑ l, ((m l).rows.integral Z).comp (m l).g
    let s := stableWeighted (fun j => (S.E.entry j).entry) g h
    D.Expansion U (equisingularSupport L) I J g →
    TargetGermLocality U S.E.entry (D.near N) (fun j => (S.lower Z j).exists_extend.choose) R h →
    ReindexedStableGerms Z m C k R →
    D.Expansion U N (S.integral Z) T s ∧ StableGermCoordinateLaw.{w} U Z m s ∧
      (StableGermValues S D U s ↔ ∀ f ∈ stableKernel X.tests (sourceRows X S.ambient),
        ∀ᶠ δ in D.near N, S.integral Z δ f = S.integral Z (D.ordinary δ) f)

end Langlands.Stabilization.Ordinary.Local
