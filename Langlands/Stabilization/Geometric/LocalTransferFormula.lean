import Langlands.Stabilization.Geometric.LocalAuxiliaryFormula
import Langlands.Stabilization.Geometric.LocalTransferInterpolation

/-! # The supplementary construction from local stable representatives -/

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
  {L : SourceLevi X M} {G : SourceCentre X} {Z₀ J : Type} (T : TranslatedUnipotent X Z₀ J)

namespace AuxiliaryProjection

variable {e : LocalWeightedDatum M (WeilAt k)} {H : AuxiliaryHeight e.Y B}
  {Z : FullCentre e.Y} {Ω : Set (Regular e.Y.φ)}
  (π : AuxiliaryProjection L G e H Z)
  (U : stableGeom e.Y →ₗ[ℂ] Dist X.tests)
  (m : StableCompactModification Ω (G.zeroTests T) H.orbital (fun p => H.eval p.val))

/-- Add the lower Levi correction to the supplementary stable form at all
geometric arguments, before choosing any auxiliary orbital representatives. -/
def correctedForm : G.zeroTests T →ₗ[ℂ] Module.Dual ℂ (stableGeom e.Y) :=
  (H.byStableHeight (π.input T) U).flip + H.pairing.flip.comp m.θM

theorem correctedForm_regular
    (row : ∀ f (p : Ω), m.Sr f p =
      SupplementaryDatum.regularAt (e := e) H (π.input T) U f p.val)
    (adm : ∀ f, m.Admissible f) (f : G.zeroTests T) (p : Ω) :
    H.atRegular (π.correctedForm T U m f) p.val = m.Shat f p := by
  let δ : stableGeom e.Y := ⟨_, eval_mem_stableGeom H.fibres p.val⟩
  have hd := eval_mem_geometricAt (q := H.parameter.index) p.val
  change H.byStableHeight (π.input T) U δ f + H.pairing δ (m.θM f) = _
  refine Eq.trans ?_ (m.add_eval_θM (adm f) p)
  exact congrArg₂ (· + ·) ((H.byStableHeight_fibre _ _ δ hd f).trans (row f p).symm)
    (H.pairing_eval p.val (m.θM f))

variable [TotallyDisconnectedSpace (rationalPoints e.Y.J)]
  {D : HeightChart (rationalPoints e.Y.J) R} (h : H.HeightComparison D)

theorem compact_of_representatives (sep : Separates e.Y Ω)
    (smooth : IsLocallyConstant Z.ζ) (hc : Z.CompactFibres D)
    (row : ∀ f (p : Ω), m.Sr f p =
      SupplementaryDatum.regularAt (e := e) H (π.input T) U f p.val)
    (adm : ∀ f, m.Admissible f) (r : π.CompactRow T m)
    (hZ : Function.Surjective π.lift) (hz : Z.Z ≤ centralPoints e.Y.H)
    (rep : ∀ f, H.HasLocalRepresentatives Ω ((H.byStableHeight (π.input T) U).flip f)) :
    ∃ c : G.zeroTests T →ₗ[ℂ] Z.compactOrbital h,
      (∀ f δ, H.pairing δ (c f).val =
        H.byStableHeight (π.input T) U δ f + H.pairing δ (m.θM f)) ∧
      ∀ f (p : Ω), H.eval p.val (c f).val = m.Shat f p := by
  have he := π.correctedForm_regular T U m row adm
  have reg (f : G.zeroTests T) : Z.RegularData Ω (H.atRegular (π.correctedForm T U m f)) := by
    refine ⟨r.shift, fun z p hp => ?_⟩
    exact (he f ⟨_, r.shift z p hp⟩).trans ((r.translates f z ⟨p,hp⟩).trans
      (congrArg ((Z.ζ z : ℂ)⁻¹ * ·) (he f ⟨p,hp⟩).symm))
  have sec := selectedHeight_section H.chart Z.lifts
  have bound := r.bounded hZ hz h hc sec
  obtain ⟨c, hc'⟩ := Z.interpolate_forms h (π.correctedForm T U m) sep smooth hc sec
    (fun f => (rep f).add ((H.pairing_representatives (m.θM f)).localize Ω)) reg (by
      intro f
      obtain ⟨K, hk, hK⟩ := bound f
      exact ⟨K, hk, fun p hp hn => hK p hp fun eq => hn ((he f p).trans eq)⟩)
  refine ⟨c, hc', fun f p => ?_⟩
  exact (H.pairing_eval p.val (c f).val).symm.trans ((hc' f _).trans (he f p))

end AuxiliaryProjection

namespace SupplementaryDatum

variable {F : Type} [Field F] [NumberField F] {E : Setting F}
  {d : E.Datum} {v : FinitePlace F} {t : LocalTriplet X}
  {P : ComparisonDomain} {laws : DescentLaws.{0}} {C : ComparisonInputs t L} {i : C.E.Idx}
  (a : SupplementaryDatum d v (C.E.levi i)) {H : AuxiliaryHeight (C.E.levi i).Y B}
  {D : HeightChart (rationalPoints (C.E.levi i).Y.J) R}
  [TotallyDisconnectedSpace (rationalPoints (C.E.levi i).Y.J)]
  {Z : FullCentre (C.E.levi i).Y} (h : H.HeightComparison D)
  (π : AuxiliaryProjection L G (C.E.levi i) H Z)
  {K : Type*} (des : K → IndividualDescent laws P C i H.fibres)
  {Ω : Set (Regular (C.E.levi i).Y.φ)}
  (m : StableCompactModification Ω (G.zeroTests T) H.orbital (fun p => H.eval p.val))
  {IE U : stableGeom (C.E.levi i).Y →ₗ[ℂ] Dist X.tests}

set_option maxHeartbeats 1000000 in
/-- For a localized elliptic datum, obtain the supplementary map and its
compact correction from local representatives and descent. -/
theorem elliptic_formula_of_local (A : ArthurIndividualData (C.E.ambient i) t.dimSC)
    (hm : A.Matched (C.stable i)) (eqs : A.Equations C.invariant.integral IE U)
    (ih : LocalInductionHypotheses (ComparisonAssertion P) t L)
    (localRep : ∀ f, H.HasLocalRepresentatives Ω ((H.byStableHeight (π.input T) U).flip f))
    (sep : Separates (C.E.levi i).Y Ω)
    (smooth : IsLocallyConstant Z.ζ) (hc : Z.CompactFibres D)
    (row : ∀ f (p : Ω), m.Sr f p =
      regularAt (e := C.E.levi i) H (π.input T) U f p.val)
    (p : m.LowerPlacements (C.E.levi i)) (r : π.CompactRow T m)
    (hZ : Function.Surjective π.lift) (hz : Z.Z ≤ centralPoints (C.E.levi i).Y.H)
    (θ : ∀ f, m.θM f ∈ Z.orbital h) :
    (d.localize (.inr v)).IsElliptic ∧
      Nonempty (a.Corrected T h π U m (H.cuspidal laws (fun j => (des j).levi))) := by
  have hel := LocalizedLevi.elliptic C i a.loc
  obtain ⟨c, hval, hhat⟩ := π.compact_of_representatives T U m h sep smooth hc row
    (p.admissible a) r hZ hz localRep
  let u := (Z.compactOrbital h).subtype.comp c - m.θM
  have rep (f : G.zeroTests T) (δ : stableGeom (C.E.levi i).Y) :
      H.pairing δ (u f) = H.byStableHeight (π.input T) U δ f := by
    change H.pairing δ ((c f).val - m.θM f) = _
    rw [map_sub, hval, add_sub_cancel_right]
  have hv := LocalizedLevi.supplementary_eq C i a.loc a.nonprincipal A hm eqs
  have mem (f : G.zeroTests T) : u f ∈ individualTarget Z h des := by
    refine ⟨(Z.orbital h).sub_mem (Z.compactOrbital_le h (c f).property) (θ f),
      cuspidal_of_individual_rows des ih _ (fun x =>
        (π.input T (H.height (H.parameter.index x)) f).val) ?_⟩
    intro x
    let δ : stableGeom (C.E.levi i).Y := ⟨_, eval_mem_stableGeom H.fibres x⟩
    rw [← H.pairing_eval, rep, H.byStableHeight_fibre _ _ δ
      (eval_mem_geometricAt (q := H.parameter.index) x)]
    exact LinearMap.congr_fun (hv δ) _
  let ε := u.codRestrict (individualTarget Z h des) mem
  exact ⟨hel, ⟨ε, c, ⟨rep, fun hn => (hn hel).elim⟩, fun f => (sub_add_cancel _ _).symm, hhat⟩⟩

set_option maxHeartbeats 1000000 in
/-- Individual germ expansions at the auxiliary parameters supply the
representatives on the common regular set of the target Levi. -/
theorem elliptic_formula_of_individual {V : StableSpace k} (A' : TargetLevi V (C.E.levi i).Y)
    (m' : StableCompactModification A'.W.up.regular (G.zeroTests T) H.orbital
      (fun p => H.eval p.val))
    (A : ArthurIndividualData (C.E.ambient i) t.dimSC)
    (hm : A.Matched (C.stable i)) (eqs : A.Equations C.invariant.integral IE U)
    (ih : LocalInductionHypotheses (ComparisonAssertion P) t L)
    (fin : ∀ c, FiniteDimensional ℂ (LocalTests (C.E.levi i).Y.tests
      (regularNear (C.E.levi i).Y.tests H.parameter.index {c})))
    (g : ∀ c, IndividualGermAt P C i A' (T.zeroSpace LinearMap.id) (H.centre fin c))
    (smooth : IsLocallyConstant Z.ζ) (hc : Z.CompactFibres D)
    (row : ∀ f (p : A'.W.up.regular), m'.Sr f p =
      regularAt (e := C.E.levi i) H (π.input T) U f p.val)
    (p : m'.LowerPlacements (C.E.levi i)) (r : π.CompactRow T m')
    (hZ : Function.Surjective π.lift) (hz : Z.Z ≤ centralPoints (C.E.levi i).Y.H)
    (θ : ∀ f, m'.θM f ∈ Z.orbital h) :
    (d.localize (.inr v)).IsElliptic ∧
      Nonempty (a.Corrected T h π U m' (H.cuspidal laws (fun j => (des j).levi))) := by
  have germs := germsOn_of_individual (H := H) A' fin (T.zeroSpace LinearMap.id) ih g
  have hu := LocalizedLevi.supplementary_eq C i a.loc a.nonprincipal A hm eqs
  exact a.elliptic_formula_of_local T h π des m' A hm eqs ih
    (HasLocalRepresentatives.of_germsOn (π.input T) hu germs)
    (separates_common A') smooth hc row p r hZ hz θ

end SupplementaryDatum
end Langlands.Stabilization.Geometric
