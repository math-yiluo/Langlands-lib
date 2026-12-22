import Langlands.Stabilization.Geometric.EqualLevelVanishing
import Langlands.Stabilization.Geometric.HeckeCoefficientComparison
import Langlands.Stabilization.Geometric.UnipotentLevelComparison

/-! # The geometric comparison when a finite place is present

Combine the admissible specialization of (9.3) and (9.4) with Hecke coefficient
extraction. This also supplies the enlarged comparisons in a return range.
-/

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric

open GeometricTests

/-- The Hecke space, central data, distributions and coefficients used in §9.
The compatible regular orbital normalization and stable basis are needed only
in the quasi-split case. -/
structure HeckeSystem (F : Type u) [Field F] [NumberField F] [DecidableEq (Place F)]
    (S : Finset (Place F)) where
  G : GlobalKGroup F
  Z : GlobalCentralTorus G
  ζ : Z.Character
  arch : ∀ w : InfinitePlace F, Sum.inl w ∈ S
  center : ∀ j z, Z.embedAt S j z ∈ Z.domain S j
  K : ArchCompact Z S
  Q : GlobalCentre G
  unramified : ζ.TrivialOnBoundedOutside S
  D : DistributionBasis ζ S (hecke ζ S arch center K)
  C : CoefficientFamilies.{u,v,w,r} D
  J : D.CentralJordan Q (hecke_translationInvariant ζ S arch center K Q)
  normalization : G.toMultipleGroup.IsQuasiSplit → D.RegularNormalization
  basis : G.toMultipleGroup.IsQuasiSplit → D.RegularStableBasis

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {S : Finset (Place F)}

namespace HeckeSystem

variable (H : HeckeSystem.{u,v,w,r} F S)

def toCase : CoefficientCase.{u,v,w,r} F :=
  ⟨H.G, H.Z, H.ζ, S, hecke H.ζ S H.arch H.center H.K, H.D, H.C⟩

/-- Comparison on the given system, using one finite place in the same set. -/
theorem comparison (hrec : CoefficientRecursionStatement.{u,v,w,r})
    (hrange : CoefficientRangeStatement.{u,v,w,r})
    (hvan : UnipotentVanishingStatement.{u,v,w,r,v,w,r,v,w,r,u})
    (hhecke : HeckeCoefficientComparisonStatement.{u,v,w,r})
    (q : FinitePlace F) (hq : Sum.inr q ∈ S) (A : H.C.AdmissibleTraceData H.J) :
    H.C.UnipotentComparison ∧ H.C.EllipticComparison := by
  have h := hhecke H.ζ S H.arch H.center H.K H.Q q hq H.unramified H.D H.C
    H.normalization H.basis
  obtain ⟨hu, he⟩ := h.2.2.2 A.descent.elliptic (A.endoscopic_sum hrec hrange hvan)
    (A.stable_sum hrec hrange hvan)
  exact ⟨hu, he H.J A.descent.invariant A.descent.stable⟩

end HeckeSystem

namespace CoefficientCase

variable {A : CoefficientCase.{u,v,w,r} F}

/-- The enlarged coefficients are taken on the actual Hecke space at `S`. -/
def Enlargement.HasHeckeTrace (Y : A.Enlargement S) : Prop :=
  ∃ H : HeckeSystem.{u,v,w,r} F S,
    H.toCase = ⟨A.G, A.Z, A.ζ, S, Y.T, Y.D, Y.C⟩ ∧ Nonempty (H.C.AdmissibleTraceData H.J)

/-- Trace inputs at the common enlargement for the full group and all its
proper Levi terms, at every level reached by the recursion. -/
def ReturnRange.HasHeckeTraces (L : ReturnRange.{u,v,w,r} F S) : Prop :=
  ∀ {B : CoefficientCase.{u,v,w,r} F} {p : B.ζ.Part B.V} (R : StableLevel B p S),
    L.contains R → R.X.full.HasHeckeTrace ∧ ∀ i, (R.X.sub i).HasHeckeTrace

variable (hrec : CoefficientRecursionStatement.{u,v,w,r})
    (hrange : CoefficientRangeStatement.{u,v,w,r})
    (hvan : UnipotentVanishingStatement.{u,v,w,r,v,w,r,v,w,r,u})
    (hhecke : HeckeCoefficientComparisonStatement.{u,v,w,r})
    (q : FinitePlace F) (hq : Sum.inr q ∈ S)

include hrec hrange hvan hhecke hq

theorem Enlargement.HasHeckeTrace.comparison {Y : A.Enlargement S} (hY : Y.HasHeckeTrace) :
    Y.C.UnipotentComparison := by
  obtain ⟨H, h, ⟨E⟩⟩ := hY
  have hu : H.toCase.C.UnipotentComparison := (H.comparison hrec hrange hvan hhecke q hq E).1
  rw [h] at hu
  exact hu

theorem ReturnRange.HasHeckeTraces.enlargedComparison {L : ReturnRange.{u,v,w,r} F S}
    (hL : L.HasHeckeTraces) : L.EnlargedComparison := by
  intro B p R hR
  obtain ⟨h, hi⟩ := hL R hR
  exact ⟨h.comparison hrec hrange hvan hhecke q hq,
    fun i => (hi i).comparison hrec hrange hvan hhecke q hq⟩

end CoefficientCase
end Langlands.Stabilization.Geometric
