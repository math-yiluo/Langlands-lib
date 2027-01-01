import Langlands.Stabilization.Geometric.LocalizedSupplementary
import Langlands.Stabilization.Geometric.LocalIndividualEpsilon
import Langlands.Stabilization.Geometric.LocalNonelliptic
import Langlands.Stabilization.Geometric.LocalStablePairing

/-! # The supplementary epsilon map at a finite place -/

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

variable {F : Type} [Field F] [NumberField F] {G : Setting F}
  {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [CharZero k] {X M : SourceSpace k}
  {t : LocalTriplet X} {L : SourceLevi X M} {P : ComparisonDomain} {laws : DescentLaws.{0}}
  {d : G.Datum} {v : FinitePlace F} {e : LocalWeightedDatum M (WeilAt k)}
  {B R : Type} [AddCommGroup B] [AddCommGroup R]

/-- The original datum in the nonprincipal elliptic sum, together with the
local representative at `v`. Ellipticity is required globally. -/
structure SupplementaryDatum (d : G.Datum) (v : FinitePlace F)
    (e : LocalWeightedDatum M (WeilAt k)) where
  elliptic : G.IsEllipticRelevant d
  nonprincipal : ¬ d.IsPrincipal
  loc : LocalizedLevi d v e

namespace SupplementaryDatum

variable (a : SupplementaryDatum d v e)
  {H : AuxiliaryHeight e.Y B} {S : Submodule ℂ X.tests.Q}
  {T : Submodule ℂ H.orbital} {U : stableGeom e.Y →ₗ[ℂ] Dist X.tests}

/-- The full stable evaluation identity and the support restriction on
finite places for this global datum. -/
def Realizes (_a : SupplementaryDatum d v e) (U : stableGeom e.Y →ₗ[ℂ] Dist X.tests)
    (ε : S →ₗ[ℂ] T) : Prop :=
  H.RepresentsStableRow U ε ∧ (¬ (d.localize (.inr v)).IsElliptic → ε = 0)

theorem unique {ε ε' : S →ₗ[ℂ] T} (h : a.Realizes U ε) (h' : a.Realizes U ε') :
    ε = ε' := h.1.unique h'.1

theorem realizes_iff_basis {J : Type*} (b : Module.Basis J ℂ (stableGeom e.Y))
    (ε : S →ₗ[ℂ] T) :
    a.Realizes U ε ↔
      (∀ f : S, ∀ j, H.value (b j).val (ε f).val = U (b j) f.val) ∧
        (¬ (d.localize (.inr v)).IsElliptic → ε = 0) :=
  and_congr_left' (representsStableRow_iff_basis b)

theorem nonelliptic [TotallyDisconnectedSpace (rationalPoints e.Y.J)]
    (N : NonellipticDescent laws P t L e)
    (ih : LocalInductionHypotheses (ComparisonAssertion P) t L)
    {I : InvariantInputs L} (ord : N.Ordinary I)
    {IE : stableGeom e.Y →ₗ[ℂ] Dist X.tests} (eqs : N.Equations I IE U)
    (S : Submodule ℂ X.tests.Q) (Z : FullCentre e.Y)
    {D : HeightChart (rationalPoints e.Y.J) R} (h : H.HeightComparison D)
    {K : Type*} {V : K → StableSpace k} (A : ∀ j, TargetLevi e.Y (V j)) :
    ¬ (d.localize (.inr v)).IsElliptic ∧
      ∃! ε : S →ₗ[ℂ] ↥(Z.orbital h ⊓ H.cuspidal laws A), a.Realizes U ε := by
  have hn := mt a.loc.elliptic_iff.mpr N.nonelliptic
  refine ⟨hn, 0, ⟨representsStableRow_zero (N.supplementary_zero ih ord eqs), fun _ => rfl⟩, ?_⟩
  exact fun _ he => he.2 hn

section Elliptic

variable {C : ComparisonInputs t L} {i : C.E.Idx}
  (a : SupplementaryDatum d v (C.E.levi i))
  {H : AuxiliaryHeight (C.E.levi i).Y B}
  {D : HeightChart (rationalPoints (C.E.levi i).Y.J) R}
  [TotallyDisconnectedSpace (rationalPoints (C.E.levi i).Y.J)]
  (Z : FullCentre (C.E.levi i).Y) (h : H.HeightComparison D)
  {K : Type*} (des : K → IndividualDescent laws P C i H.fibres)
  (Ω : Set (Regular (C.E.levi i).Y.φ)) (S : Submodule ℂ X.tests.Q)
  (m : StableCompactModification Ω S H.orbital (fun p => H.eval p.val))
  {IE U : stableGeom (C.E.levi i).Y →ₗ[ℂ] Dist X.tests}

/-- Evaluation of the supplementary row on a regular stable class. -/
def regularValue (H : AuxiliaryHeight e.Y B) (U : stableGeom e.Y →ₗ[ℂ] Dist X.tests)
    (f : X.tests.Q) (p : Regular e.Y.φ) : ℂ :=
  U ⟨e.Y.tests.eval p, eval_mem_stableGeom H.fibres p⟩ f

set_option maxHeartbeats 600000 in
/-- Construction in the locally elliptic case, including the compact
variant and the equality after pairing (3.9) with a singular argument. -/
theorem exists_elliptic {W : Set B}
    (D' : ArthurIndividualData (C.E.ambient i) t.dimSC)
    (hm : D'.Matched (C.stable i)) (eqs : D'.Equations C.invariant.integral IE U)
    (ih : LocalInductionHypotheses (ComparisonAssertion P) t L)
    (sep : Separates (C.E.levi i).Y Ω) (g : H.GermsOn S (individualDifference C i) Ω)
    (smooth : IsLocallyConstant Z.ζ) (hc : Z.CompactFibres D)
    (sec : HeightSection H.chart Z.lifts W)
    (row : ∀ f (p : Ω), m.Sr f p = regularValue (e := C.E.levi i) H U f.val p.val)
    (adm : ∀ f, m.Admissible f) (bound : FullCentre.SectionBound Ω S m W)
    (reg : ∀ f : S, Z.RegularData Ω (regularValue (e := C.E.levi i) H U f.val))
    (hat : ∀ (f : S) (z : Z.lifts) (p : Ω),
      m.Shat f ⟨Z.shift z p.val, (reg f).shift_mem z p.val p.property⟩ =
        (Z.ζ z : ℂ)⁻¹ * m.Shat f p) :
    (d.localize (.inr v)).IsElliptic ∧
      ∃! ε : S →ₗ[ℂ] individualTarget Z h des, a.Realizes U ε ∧
        ∃ c : S →ₗ[ℂ] Z.compactOrbital h,
          (∀ f, (c f).val = (ε f).val + m.θM f) ∧
          (∀ f (p : Ω), H.eval p.val (c f).val = m.Shat f p) ∧
          ∀ f δ, H.pairing δ (c f).val = U δ f.val + H.pairing δ (m.θM f) := by
  have he := LocalizedLevi.elliptic C i a.loc
  have hv := LocalizedLevi.supplementary_eq C i a.loc a.nonprincipal D' hm eqs
  have hr (f : S) : regularValue (e := C.E.levi i) H U f.val =
      fun p => individualDifference C i ((C.E.levi i).Y.tests.eval p) f.val := by
    funext p
    exact LinearMap.congr_fun (hv ⟨_, eval_mem_stableGeom H.fibres p⟩) f.val
  have hr' (f : S) := (hr f) ▸ reg f
  obtain ⟨c, ε, hc', hat', -, hval⟩ := exists_individual_epsilon Z h des S Ω m
    ih sep g smooth hc sec (fun f p => (row f p).trans (congrFun (hr f) p.val))
    adm bound hr' hat
  have rep : H.RepresentsStableRow U ε := fun f δ =>
    (hval f δ.val δ.property).2.trans (LinearMap.congr_fun (hv δ).symm f.val)
  refine ⟨he, ε, ⟨⟨rep, fun hn => (hn he).elim⟩, c, hc', hat', ?_⟩, ?_⟩
  · intro f δ
    rw [hc', map_add, rep]
  · exact fun _ hx => hx.1.1.unique rep

end Elliptic
end SupplementaryDatum
end Langlands.Stabilization.Geometric
