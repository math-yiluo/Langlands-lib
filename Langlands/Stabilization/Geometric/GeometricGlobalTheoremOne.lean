import Langlands.Stabilization.Geometric.UnipotentGoodPlace
import Langlands.Global.GlobalPlaceTopologyFacts

/-! # The unipotent identities and geometric Global Theorem 1

At an archimedean set of places, use a common enlargement for the full
system, the proper Levis and the auxiliary systems. Apply semisimple
descent at the original set in both cases.
-/

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric

/-- The two coefficient comparisons with the trace and descent inputs made
explicit. The archimedean case requires the return data away from a finite
exceptional set of finite places. -/
def GeometricGlobalTheoremOneStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {V : Finset (Place F)} (H : HeckeSystem.{u,v,w,r} F V),
    ((∃ q : FinitePlace F, Sum.inr q ∈ V) → Nonempty (H.C.AdmissibleTraceData H.J)) →
    ((∀ q : FinitePlace F, Sum.inr q ∉ V) →
      H.C.EllipticInputs ∧ H.C.InvariantDescent H.J ∧ (∀ h, H.C.StableDescent H.J h) ∧
      ∃ bad : Finset (FinitePlace F), ∀ q ∉ bad, Nonempty (H.toCase.GoodPlaceData q)) →
    H.C.UnipotentComparison ∧ H.C.EllipticComparison

/-- Assembly from the equal-level comparison, removal of one good place
and descent of the other semisimple parts. -/
theorem geometricGlobalTheoremOne_of
    (hrec : CoefficientRecursionStatement.{u,v,w,r})
    (hrange : CoefficientRangeStatement.{u,v,w,r})
    (hvan : UnipotentVanishingStatement.{u,v,w,r,v,w,r,v,w,r,u})
    (hhecke : HeckeCoefficientComparisonStatement.{u,v,w,r})
    (hgen : InvariantGenerationStatement.{u,v,w,r})
    (hraw : UnipotentReturnStatement.{u,u,u,u})
    (htest : UnipotentTestReturnStatement.{u,v,w,r,u,u,u})
    (hweyl : LeviRearrangementStatement.{u,u,u,u})
    (hsingle : UnramifiedLeviSingleStatement.{u,u,u})
    (hgeom : ∀ (F : Type u) [Field F] [NumberField F] (G : GlobalKGroup F)
      (Z : GlobalCentralTorus G) (ζ : Z.Character) (S : Finset (Place F))
      (Q : GlobalCentre G) (z : Q.boundedOutside S) (δ : ζ.RegularStableClass S),
      RegularOrbitTranslationStatement F G Z ζ S Q z δ) :
    GeometricGlobalTheoremOneStatement.{u,v,w,r} := by
  intro F _ _ _ V H htrace harch
  by_cases hfin : ∃ q : FinitePlace F, Sum.inr q ∈ V
  · obtain ⟨A⟩ := htrace hfin
    obtain ⟨q, hq⟩ := hfin
    exact H.comparison hrec hrange hvan hhecke q hq A
  obtain ⟨hC, hI, hs, bad, hgood⟩ := harch fun q hq => hfin ⟨q, hq⟩
  let := numberField_finitePlaces_infinite F
  obtain ⟨q, hq⟩ := Infinite.exists_notMem_finset bad
  obtain ⟨D⟩ := hgood q hq
  have hu : H.C.UnipotentComparison :=
    D.unipotentComparison hrec hrange hvan hhecke hgen hraw htest hweyl hsingle
      (fun h => (H.normalization h).stableSpan (H.basis h))
  refine ⟨hu, hu.ellipticComparison hC hI hs ?_⟩
  intro h
  exact H.D.classTranslate_mem_stablyNull (H.normalization h).kernel H.Q _
    ((H.normalization h).compatible H.Q _ (hgeom F H.G H.Z H.ζ V H.Q))

end Langlands.Stabilization.Geometric
