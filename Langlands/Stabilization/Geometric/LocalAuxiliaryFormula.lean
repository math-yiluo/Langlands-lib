import Langlands.Stabilization.Geometric.LocalAuxiliaryConstruction
import Langlands.Stabilization.Geometric.LocalAuxiliaryCharacterValues

/-! # The supplementary formula and its compact correction at each localization -/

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

open Endoscopy.Data Endoscopy.Parameter

variable {I A Q : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup Q] [Module ℂ Q]
  {ev : I → Q →ₗ[ℂ] ℂ} (m : StableCompactModification I A Q ev)

/-- Dual placements for the intermediate terms. Recognizing a principal
term only needs the forward centrality implication. This makes sense
even when the Levi datum fails to be elliptic at the given place. -/
structure LowerPlacements (e : LocalWeightedDatum M (WeilAt k)) where
  dual : m.Λ → TwistedMatrixLGroup (WeilAt k)
  placement : ∀ l, DualLeviPlacement e.dual (dual l)
  rep : ∀ l, m.E l → parameterCenter e.dual
  central : ∀ l j, m.IsLevi l j →
    (placement l).identify (e.datum.s * (rep l j).val) ∈ center (dual l).toMatrixLGroup

variable {m}

/-- Forget the elliptic transfer data when they are available. -/
def LowerParameters.placements (p : m.LowerParameters e) : m.LowerPlacements e where
  dual l := (p.ambient l).E.G
  placement l := (p.ambient l).E.placement
  rep := p.rep
  central l j hj := by
    have hc := (p.principal l j).mp hj
    rw [(p.ambient l).E.parameter] at hc
    exact hc

variable (p : m.LowerPlacements e) (a : SupplementaryDatum d v e)

include p a in
theorem LowerPlacements.proper (l : m.Λ) (j : m.E l) : ¬ m.IsLevi l j := by
  intro hj
  have hc := p.central l j hj
  have hs : e.datum.s ∈ e.dual.dual := by simpa [a.loc.untwisted] using e.datum.s_mem
  apply a.loc.noncentral a.nonprincipal
  refine ⟨hs, Subgroup.mem_centralizer_iff.mpr fun x hx => ?_⟩
  have hx' : (p.placement l).identify x ∈ (p.dual l).dual :=
    (p.placement l).group (x, 1) hx
  have he := Subgroup.mem_centralizer_iff.mp hc.2 _ hx'
  rw [← map_mul, ← map_mul] at he
  have hz := Subgroup.mem_centralizer_iff.mp
    (Coefficient.Delta.fixedG_le_center _ (p.rep l j).property.1).2 x hx
  have he' := (p.placement l).identify.injective he
  rw [← mul_assoc, mul_assoc e.datum.s, ← hz, ← mul_assoc] at he'
  exact mul_right_cancel he'

include p a in
theorem LowerPlacements.admissible (f : A) : m.Admissible f :=
  fun l j hj => (p.proper a l j hj).elim

end StableCompactModification

namespace SupplementaryDatum

section General

variable [TotallyDisconnectedSpace (rationalPoints e.Y.J)]
  {D : HeightChart (rationalPoints e.Y.J) R} {Ω : Set (Regular e.Y.φ)}
  (a : SupplementaryDatum d v e) (h : H.HeightComparison D) (π : AuxiliaryProjection L G e H Z)
  (U : stableGeom e.Y →ₗ[ℂ] Dist X.tests)
  (m : StableCompactModification Ω (G.zeroTests T) H.orbital (fun p => H.eval p.val))
  (V : Submodule ℂ H.orbital)

/-- The cuspidal and compact maps for the supplementary distribution on
projected tests. The submodule `V` specifies the imposed cuspidality tests. -/
structure Corrected where
  ε : G.zeroTests T →ₗ[ℂ] ↥(Z.orbital h ⊓ V)
  c : G.zeroTests T →ₗ[ℂ] Z.compactOrbital h
  realizes : a.RealizesAt (π.input T) U ε
  corrected : ∀ f, (c f).val = (ε f).val + m.θM f
  regular : ∀ f (p : Ω), H.eval p.val (c f).val = m.Shat f p

namespace Corrected

variable {T a h π U m V} (w : a.Corrected T h π U m V)

theorem unique (w' : a.Corrected T h π U m V) : w = w' := by
  have he := a.uniqueAt w.realizes w'.realizes
  have hc : w.c = w'.c := by
    refine LinearMap.ext fun f => Subtype.ext ?_
    rw [w.corrected, w'.corrected, he]
  cases w
  cases w'
  congr

/-- The stable weighted integral on the image of the full character projection. -/
def integral : Z.characterGeom h →ₗ[ℂ] Module.Dual ℂ (G.zeroTests T) :=
  w.realizes.descend (show Z.orbital h ⊓ V ≤ Z.orbital h from inf_le_left)

theorem project (δ : stableGeom e.Y) :
    w.integral ((Z.projectCharacter h).rangeRestrict δ) = H.byStableHeight (π.input T) U δ :=
  w.realizes.descend_project inf_le_left δ

theorem character (δ : Z.characterGeom h) (f : G.zeroTests T) :
    Z.extendCharacter h δ ⟨(w.ε f).val, (w.ε f).property.1⟩ = w.integral δ f :=
  w.realizes.character_value inf_le_left δ f

include w in
theorem correction_mem (f : G.zeroTests T) : m.θM f ∈ Z.orbital h :=
  RealizesAt.correction_mem inf_le_left w.c m.θM w.corrected f

theorem correction (δ : Z.characterGeom h) (f : G.zeroTests T) :
    w.integral δ f = δ.val (w.c f) - Z.extendCharacter h δ ⟨m.θM f, w.correction_mem f⟩ :=
  w.realizes.character_correction inf_le_left w.c m.θM w.corrected δ f

theorem nonelliptic (hn : ¬ (d.localize (.inr v)).IsElliptic) :
    w.ε = 0 ∧ w.integral = 0 ∧ ∀ f, (w.c f).val = m.θM f := by
  have he := w.realizes.2 hn
  refine ⟨he, w.realizes.descend_zero inf_le_left hn, fun f => ?_⟩
  rw [w.corrected, he, LinearMap.zero_apply, Submodule.coe_zero, zero_add]

end Corrected

variable {t : LocalTriplet X} {P : ComparisonDomain} {laws : DescentLaws.{0}} {U}

set_option maxHeartbeats 1000000 in
/-- At a nonelliptic localization the unmodified map vanishes and the
correction itself has a compact representative with full character. -/
theorem nonelliptic_formula (N : NonellipticDescent laws P t L e)
    (ih : LocalInductionHypotheses (ComparisonAssertion P) t L)
    {I : InvariantInputs L} (ord : N.Ordinary I)
    {IE : stableGeom e.Y →ₗ[ℂ] Dist X.tests} (eqs : N.Equations I IE U)
    {K : Type*} {Y : K → StableSpace k} (A : ∀ j, TargetLevi e.Y (Y j))
    (sep : Separates e.Y Ω) (smooth : IsLocallyConstant Z.ζ) (hc : Z.CompactFibres D)
    (row : ∀ f (p : Ω), m.Sr f p = regularAt (e := e) H (π.input T) U f p.val)
    (p : m.LowerPlacements e) (r : π.CompactRow T m)
    (hZ : Function.Surjective π.lift) (hz : Z.Z ≤ centralPoints e.Y.H) :
    ¬ (d.localize (.inr v)).IsElliptic ∧
      Nonempty (a.Corrected T h π U m (H.cuspidal laws A)) := by
  obtain ⟨hn, ε, he, _⟩ := a.nonelliptic_map T π N ih ord eqs h A
  have hu := N.supplementary_zero ih ord eqs
  let I₀ : Dist e.Y.tests →ₗ[ℂ] Dist X.tests := 0
  have g : H.GermsOn (T.zeroSpace LinearMap.id) I₀ Ω := by
    intro f y
    exact ⟨0, fun δ _ => map_zero δ, Filter.Eventually.of_forall fun j _ =>
      map_zero (e.Y.tests.eval j)⟩
  have row₀ (f : G.zeroTests T) (j : Ω) :
      m.Sr f j = H.rowAt I₀ (fun b => π.input T b f) j.val := by
    rw [row, hu]
    rfl
  have reg (f : G.zeroTests T) : Z.RegularData Ω (H.rowAt I₀ (fun b => π.input T b f)) :=
    ⟨r.shift, fun z _ _ => (mul_zero (Z.ζ z : ℂ)⁻¹).symm⟩
  have sec := selectedHeight_section H.chart Z.lifts
  obtain ⟨c, u, hcu, hat, ev, _⟩ := Z.exists_sliced h I₀ (π.input T) m sep smooth hc sec g
    row₀ (p.admissible a) (r.bounded hZ hz h hc sec) reg r.translates
  refine ⟨hn, ⟨ε, c, he, fun f => ?_, hat⟩⟩
  have hzero : (u f).val = 0 := H.ext_of_separates sep fun j =>
    (ev f j.val).trans (map_zero (H.eval j.val)).symm
  rw [hcu, hzero, he.2 hn]
  rfl

end General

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
/-- At a locally elliptic datum use the matching germ expansions. -/
theorem elliptic_formula {Q : GermPairDomain}
    (D' : ArthurIndividualData (C.E.ambient i) t.dimSC)
    (hm : D'.Matched (C.stable i)) (eqs : D'.Equations C.invariant.integral IE U)
    (ih : LocalInductionHypotheses (ComparisonAssertion P) t L) (ig : PriorSourceGerms Q t)
    (fin : ∀ c, FiniteDimensional ℂ (LocalTests (C.E.levi i).Y.tests
      (regularNear (C.E.levi i).Y.tests H.parameter.index {c})))
    (g : ∀ c, MatchingGermAt P Q C i (T.zeroSpace LinearMap.id) (H.centre fin c))
    (smooth : IsLocallyConstant Z.ζ) (hc : Z.CompactFibres D)
    (row : ∀ f (p : N.points), m.Sr f p =
      regularAt (e := C.E.levi i) H (π.input T) U f p.val)
    (p : m.LowerParameters (C.E.levi i)) (r : π.CompactRow T m)
    (hZ : Function.Surjective π.lift) (hz : Z.Z ≤ centralPoints (C.E.levi i).Y.H)
    (θ : ∀ f, m.θM f ∈ Z.orbital h) :
    (d.localize (.inr v)).IsElliptic ∧
      Nonempty (a.Corrected T h π U m (H.cuspidal laws (fun j => (des j).levi))) := by
  obtain ⟨hel, ε, ⟨he, c, hcε, hat, _⟩, _⟩ := a.elliptic_construction T h π des N m
    D' hm eqs ih ig fin g smooth hc (selectedHeight_section H.chart Z.lifts) row p r hZ hz θ
  exact ⟨hel, ⟨ε, c, he, hcε, hat⟩⟩

end SupplementaryDatum
end Langlands.Stabilization.Geometric
