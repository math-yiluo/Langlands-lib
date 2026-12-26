import Langlands.Stabilization.Geometric.UnipotentIntervalIntegrals
import Langlands.Stabilization.Geometric.UnipotentClassComparison

/-! # Place levels from measured rational series -/

noncomputable section
open Langlands.Global Filter
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

universe u v w r

namespace Langlands.Stabilization.Geometric.CoefficientSystem.Resolved

open CoefficientCase OrbitalLevis

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {V S : Finset (Place F)} {A : CoefficientCase.{u,v,w,r} F}
    {C : CoefficientSystem.{u,v,w,r} F} {X : C.Resolved}

namespace RawFamilies

variable (H : X.RawFamilies) (hl : UnipotentRawLiftsStatement.{u,v,w,r,u})
    (hf : UnipotentFactorizationStatement.{u,v,w,r,u})
    (hr : UnipotentRestrictionStatement.{u,v,w,r,u,u})

/-- Original-place data, chosen once for all enlargements of this case. -/
structure Original (A : CoefficientCase.{u,v,w,r} F) where
  L : X.LeviData A
  [order : PartialOrder L.L.Index]
  radical : ∀ i b, (L.L.levi i).RadicalMeasure (H.series hl (L.member i)).P b

/-- The two series are obtained by restriction in the same raw family.
The splitting input is on the strict part of the Levi interval. -/
structure Added (ha : A ∈ X.cases) (O : H.Original hl A) (S : Finset (Place F)) where
  Y : O.L.L.Level S
  full : X.ProductBasis Y.full
  sub : ∀ i, X.ProductBasis (Y.sub i)
  s : ∀ i, (Y.sub i).I.Stable → ℂ
  z : ∀ M, ↥((O.L.L.groupAt M).G.rationalUnipotentLabels S) → ℂˣ
  integrals : letI := O.order
              IntervalIntegrals Y (H.pairs hl hf hr (L := O.L) ha full sub z)
  laws : letI := O.order
         integrals.Laws O.L.W

variable {H hl hf hr} {ha : A ∈ X.cases} {O : H.Original hl A}

/-- Supply the original and enlarged projections from the choices made
in the raw families. Component ratios come from the same series as the
ambient coefficients. -/
def Added.enlargement (D : H.Added hl hf hr ha O S)
    (hb : UnipotentBoundedStatement.{u}) (hm : UnipotentInducedMeasureStatement.{u,v,w,r,u})
    (he : UnipotentLabelEquivalenceStatement.{u}) (hu : UnipotentClassStatement.{u})
    (hc : UnipotentCentralProjectionStatement.{u,v,w,r,u})
    (hp : UnipotentIntegralProjectionStatement.{u,v,w,r,u})
    (hi : UnipotentInterpolationStatement.{u,u,u})
    (hd : UnipotentDiagonalStatement.{u,v,w,r}) : EnlargementData O.L S :=
  letI := O.order
  let h := H.projections hl hf hr (L := O.L) ha D.full D.sub D.z
  let E := D.integrals.ordinary D.laws hb hm O.L.support O.radical
  enlargementOfIntegrals ha D.full D.sub D.s E h.1 h.2 he hu hc hp hi hd

/-- The exceptional set for the joint choice already includes failures
at proper Levis. The definition of `bad` adds the original places. -/
def exclusions (O : H.Original hl A) {P : FinitePlace F → Prop}
    (h : ∀ᶠ q in cofinite, P q) : PlaceExceptions O.L.L where
  ambient := (eventually_cofinite.mp h).toFinset
  levi _ := ∅
  transfer _ := ∅

omit [DecidableEq (Place F)] in
theorem outside_exclusions (O : H.Original hl A) {P : FinitePlace F → Prop}
    (h : ∀ᶠ q in cofinite, P q) (q : FinitePlace F) (hq : q ∉ (exclusions O h).bad) : P q := by
  by_contra hn
  exact (((exclusions O h).outside q).mp hq).2.1 ((Set.Finite.mem_toFinset _).mpr hn)

variable (H hl hf hr)

/-- Fix the choices on a cofinite domain so that an auxiliary comparison
can refer to exactly the enlargement used for the ordinary expansion. -/
structure AddedFamily (ha : A ∈ X.cases) (O : H.Original hl A) (V : Finset (Place F)) where
  allowed : FinitePlace F → Prop
  almost_all : ∀ᶠ q in cofinite, allowed q
  level : ∀ q, allowed q → H.Added hl hf hr ha O (insert (Sum.inr q) V)

/-- Use the ordinary comparison at almost all places separately for
each case. Compatibility between the choices at different cases can
then be checked by the column and extension conditions of `HasClasses`. -/
def placeData (M : X.HeckeRealization)
    (matching : ∀ {B}, B ∈ X.cases → B.V = V → B.C.proper.Matches)
    (toral : ∀ {B}, B ∈ X.cases → B.V = V → ∀ e, (B.C.proper.aux e).ToralImages)
    (old : ∀ {B}, B ∈ X.cases → B.V = V → H.Original hl B)
    (levels : ∀ {B} (h : B ∈ X.cases) (hv : B.V = V), H.AddedFamily hl hf hr h (old h hv) V)
    (hb : UnipotentBoundedStatement.{u}) (hm : UnipotentInducedMeasureStatement.{u,v,w,r,u})
    (he : UnipotentLabelEquivalenceStatement.{u}) (hu : UnipotentClassStatement.{u})
    (hc : UnipotentCentralProjectionStatement.{u,v,w,r,u})
    (hp : UnipotentIntegralProjectionStatement.{u,v,w,r,u})
    (hi : UnipotentInterpolationStatement.{u,u,u})
    (hd : UnipotentDiagonalStatement.{u,v,w,r}) : X.PlaceData V where
  hecke := M
  matching := matching
  toral := toral
  levi h hv := (old h hv).L
  exceptions h hv := exclusions (old h hv) (levels h hv).almost_all
  enlarge h hv q hq :=
    ((levels h hv).level q (outside_exclusions (old h hv) (levels h hv).almost_all q hq)).enlargement
      hb hm he hu hc hp hi hd

end RawFamilies
end Langlands.Stabilization.Geometric.CoefficientSystem.Resolved
