import Langlands.Stabilization.Geometric.LocalAuxiliaryProjectedSupport

/-! # Supplementary construction from the compact row and lower parameters -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj
set_option autoImplicit false

namespace Langlands.Stabilization.Geometric

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm Local Local.Weighted Ordinary.Local
open Langlands.Global Endoscopy.Global AlgebraicGeometry.PointTopology
open scoped Endoscopy.SimultaneousTransfer.PointInstances
open AuxiliaryHeight HarishChandraSchwartz TraceFormula.Ordinary
attribute [local instance] SourceCentre.testGroup

variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [CharZero k] {X M : SourceSpace k}
  {B R : Type} [AddCommGroup B] [AddCommGroup R]
  {e : LocalWeightedDatum M (WeilAt k)} {H : AuxiliaryHeight e.Y B}
  {L : SourceLevi X M} {Z : FullCentre e.Y} {G : SourceCentre X}
  {Z₀ J : Type} (T : TranslatedUnipotent X Z₀ J)
  {F : Type} [Field F] [NumberField F] {E : Setting F}
  {d : E.Datum} {v : FinitePlace F}

namespace StableCompactModification

variable {I A Q : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup Q] [Module ℂ Q]
  {ev : I → Q →ₗ[ℂ] ℂ} (m : StableCompactModification I A Q ev)

/-- Realizations of the intermediate endoscopic parameters in the compact
modification. The principal case is recognized by centrality in the ambient dual. -/
structure LowerParameters (e : LocalWeightedDatum M (WeilAt k)) where
  Y : m.Λ → SourceSpace k
  ambient : ∀ l, AmbientTransfers (Y l) e
  rep : ∀ l, m.E l → parameterCenter e.dual
  principal : ∀ l j, m.IsLevi l j ↔
    ((ambient l).E.attached (rep l j)).s ∈ Endoscopy.Data.center (ambient l).E.G.toMatrixLGroup

variable {m} (p : m.LowerParameters e) (a : SupplementaryDatum d v e)

include p a in
theorem LowerParameters.proper (l : m.Λ) (j : m.E l) : ¬ m.IsLevi l j :=
  fun hj => proper_of_nonprincipal (p.ambient l) a.loc.untwisted
    (a.loc.noncentral a.nonprincipal) (p.rep l j) ((p.principal l j).mp hj)

include p a in
theorem LowerParameters.admissible (f : A) : m.Admissible f :=
  fun l j hj => (p.proper a l j hj).elim

end StableCompactModification

namespace AuxiliaryProjection.CompactRow

variable {T} {π : AuxiliaryProjection L G e H Z} {Ω : Set (Regular e.Y.φ)}
  {D : HeightChart (rationalPoints e.Y.J) R}
  [TotallyDisconnectedSpace (rationalPoints e.Y.J)]
  {m : StableCompactModification Ω (G.zeroTests T) H.orbital (fun p => H.eval p.val)}
  (r : π.CompactRow T m)

include r in
theorem uncorrected (h : H.HeightComparison D) (θ : ∀ f, m.θM f ∈ Z.orbital h)
    (adm : ∀ f, m.Admissible f)
    {U : stableGeom e.Y →ₗ[ℂ] Dist X.tests}
    (row : ∀ f (p : Ω), m.Sr f p =
      SupplementaryDatum.regularAt (e := e) H (π.input T) U f p.val)
    (f : G.zeroTests T) :
    Z.RegularData Ω (SupplementaryDatum.regularAt (e := e) H (π.input T) U f) := by
  have sub (p : Ω) : SupplementaryDatum.regularAt (e := e) H (π.input T) U f p.val =
      m.Shat f p - H.eval p.val (m.θM f) := by
    rw [← row f p, eq_sub_iff_add_eq]
    exact m.add_eval_θM (adm f) p
  refine ⟨r.shift, fun z x hx => ?_⟩
  let p : Ω := ⟨x,hx⟩
  refine (sub ⟨Z.shift z x, r.shift z x hx⟩).trans ?_
  refine (congrArg₂ (· - ·) (r.translates f z p)
    (Z.equivariant h ⟨m.θM f, θ f⟩ z x)).trans ?_
  exact (mul_sub _ _ _).symm.trans (congrArg ((Z.ζ z : ℂ)⁻¹ * ·) (sub p).symm)

end AuxiliaryProjection.CompactRow

namespace SupplementaryDatum

variable {t : LocalTriplet X} {P : ComparisonDomain} {laws : DescentLaws.{0}}
  {C : ComparisonInputs t L} {i : C.E.Idx}
  (a : SupplementaryDatum d v (C.E.levi i))
  {H : AuxiliaryHeight (C.E.levi i).Y B}
  {D : HeightChart (rationalPoints (C.E.levi i).Y.J) R}
  [TotallyDisconnectedSpace (rationalPoints (C.E.levi i).Y.J)]
  {Z : FullCentre (C.E.levi i).Y} (h : H.HeightComparison D)
  (π : AuxiliaryProjection L G (C.E.levi i) H Z)
  {K : Type*} (des : K → IndividualDescent laws P C i H.fibres)
  {V : StableSpace k} {A : TargetLevi V (C.E.levi i).Y}
  (N : MatchingLevi L (C.E.levi i) A)
  (m : StableCompactModification N.points (G.zeroTests T) H.orbital (fun p => H.eval p.val))
  {IE U : stableGeom (C.E.levi i).Y →ₗ[ℂ] Dist X.tests}

set_option maxHeartbeats 1000000 in
/-- The supplementary map for a locally elliptic datum on the full
parabolic kernel, from a compact modified row and its correction. -/
theorem elliptic_construction {W : Set B} {Q : GermPairDomain}
    (D' : ArthurIndividualData (C.E.ambient i) t.dimSC)
    (hm : D'.Matched (C.stable i)) (eqs : D'.Equations C.invariant.integral IE U)
    (ih : LocalInductionHypotheses (ComparisonAssertion P) t L) (ig : PriorSourceGerms Q t)
    (fin : ∀ c, FiniteDimensional ℂ (LocalTests (C.E.levi i).Y.tests
      (regularNear (C.E.levi i).Y.tests H.parameter.index {c})))
    (g : ∀ c, MatchingGermAt P Q C i (T.zeroSpace LinearMap.id) (H.centre fin c))
    (smooth : IsLocallyConstant Z.ζ) (hc : Z.CompactFibres D)
    (sec : HeightSection H.chart Z.lifts W)
    (row : ∀ f (p : N.points), m.Sr f p =
      regularAt (e := C.E.levi i) H (π.input T) U f p.val)
    (p : m.LowerParameters (C.E.levi i)) (r : π.CompactRow T m)
    (hZ : Function.Surjective π.lift) (hz : Z.Z ≤ centralPoints (C.E.levi i).Y.H)
    (θ : ∀ f, m.θM f ∈ Z.orbital h) :
    (d.localize (.inr v)).IsElliptic ∧
      ∃! ε : G.zeroTests T →ₗ[ℂ] individualTarget Z h des,
        a.RealizesAt (π.input T) U ε ∧
        ∃ c : G.zeroTests T →ₗ[ℂ] Z.compactOrbital h,
          (∀ f, (c f).val = (ε f).val + m.θM f) ∧
          (∀ f (p : N.points), H.eval p.val (c f).val = m.Shat f p) ∧
          ∀ f δ, H.pairing δ (c f).val =
            H.byStableHeight (π.input T) U δ f + H.pairing δ (m.θM f) := by
  have exp := germsOn_of_matching (H := H) A fin (T.zeroSpace LinearMap.id) N ih ig g
  have adm := p.admissible a
  exact a.ellipticAt des Z h (π.input T) m D' hm eqs ih (separates_of_dense N.dense) exp
    smooth hc sec row adm (r.bounded hZ hz h hc sec) (r.uncorrected h θ adm row) r.translates

end SupplementaryDatum
end Langlands.Stabilization.Geometric
