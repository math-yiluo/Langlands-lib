import Langlands.Stabilization.Geometric.LocalAuxiliaryInterpolation
import Langlands.Stabilization.Geometric.LocalSupplementaryHeight

/-! # The locally elliptic supplementary map with height-dependent input -/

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
  {A : Type*} [AddCommGroup A] [Module ℂ A] {S : Submodule ℂ X.tests.Q}
  {C : ComparisonInputs t L} {i : C.E.Idx}
  {H : AuxiliaryHeight (C.E.levi i).Y B}
  {D : HeightChart (rationalPoints (C.E.levi i).Y.J) R}
  {K : Type*} (des : K → IndividualDescent laws P C i H.fibres)

/-- A different test may be used at each regular argument since the
induced distribution vanishes as a linear form on compact inputs. -/
theorem cuspidal_of_individual_rows (ih : LocalInductionHypotheses (ComparisonAssertion P) t L)
    (u : H.orbital) (x : (C.E.levi i).Y.tests.Index → X.tests.Q)
    (hr : ∀ p, H.eval p u = individualDifference C i ((C.E.levi i).Y.tests.eval p) (x p)) :
    u ∈ H.cuspidal laws (fun j => (des j).levi) := by
  apply (H.mem_cuspidal_iff_regular laws (fun j => (des j).levi) _).mpr
  intro j p
  have he : ((des j).levi.restrict laws).dualMap ((des j).e.Y.tests.eval p.val) =
      (C.E.levi i).Y.tests.eval ((des j).levi.W.up.ambient p) :=
    LinearMap.ext fun f => (des j).levi.eval laws p f
  have hz := (des j).vanish ih _ (eval_mem_stableGeom (des j).Q p.val)
  rw [he] at hz
  exact (hr _).trans (LinearMap.congr_fun hz _)

namespace SupplementaryDatum

/-- Regular value for the compact input indexed by the auxiliary height. -/
def regularAt (H : AuxiliaryHeight e.Y B) (q : B → A →ₗ[ℂ] S)
    (U : stableGeom e.Y →ₗ[ℂ] Dist X.tests) (f : A) (p : Regular e.Y.φ) : ℂ :=
  regularValue (e := e) H U (q (H.height (H.parameter.index p)) f).val p

variable (a : SupplementaryDatum d v (C.E.levi i))
  [TotallyDisconnectedSpace (rationalPoints (C.E.levi i).Y.J)]
  (Z : FullCentre (C.E.levi i).Y) (h : H.HeightComparison D)
  {Ω : Set (Regular (C.E.levi i).Y.φ)}
  (q : B → A →ₗ[ℂ] S)
  (m : StableCompactModification Ω A H.orbital (fun p => H.eval p.val))
  {IE U : stableGeom (C.E.levi i).Y →ₗ[ℂ] Dist X.tests}

set_option maxHeartbeats 800000 in
theorem ellipticAt {W : Set B}
    (D' : ArthurIndividualData (C.E.ambient i) t.dimSC)
    (hm : D'.Matched (C.stable i)) (eqs : D'.Equations C.invariant.integral IE U)
    (ih : LocalInductionHypotheses (ComparisonAssertion P) t L)
    (sep : Separates (C.E.levi i).Y Ω) (g : H.GermsOn S (individualDifference C i) Ω)
    (smooth : IsLocallyConstant Z.ζ) (hc : Z.CompactFibres D)
    (sec : HeightSection H.chart Z.lifts W)
    (row : ∀ f (p : Ω), m.Sr f p = regularAt (e := C.E.levi i) H q U f p.val)
    (adm : ∀ f, m.Admissible f) (bound : FullCentre.BoundedOver m W)
    (reg : ∀ f, Z.RegularData Ω (regularAt (e := C.E.levi i) H q U f))
    (hat : ∀ f (z : Z.lifts) (p : Ω),
      m.Shat f ⟨Z.shift z p.val, (reg f).shift_mem z p.val p.property⟩ =
        (Z.ζ z : ℂ)⁻¹ * m.Shat f p) :
    (d.localize (.inr v)).IsElliptic ∧
      ∃! ε : A →ₗ[ℂ] individualTarget Z h des, a.RealizesAt q U ε ∧
        ∃ c : A →ₗ[ℂ] Z.compactOrbital h,
          (∀ f, (c f).val = (ε f).val + m.θM f) ∧
          (∀ f (p : Ω), H.eval p.val (c f).val = m.Shat f p) ∧
          ∀ f δ, H.pairing δ (c f).val =
            H.byStableHeight q U δ f + H.pairing δ (m.θM f) := by
  have he := LocalizedLevi.elliptic C i a.loc
  have hv := LocalizedLevi.supplementary_eq C i a.loc a.nonprincipal D' hm eqs
  have hr (f : A) : regularAt (e := C.E.levi i) H q U f =
      H.rowAt (individualDifference C i) (fun b => q b f) := by
    funext p
    exact LinearMap.congr_fun (hv ⟨_, eval_mem_stableGeom H.fibres p⟩) _
  have hr' (f : A) := (hr f) ▸ reg f
  obtain ⟨c, u, hu, hhat, hreg, hval⟩ := Z.exists_sliced h (individualDifference C i) q m
    sep smooth hc sec g (fun f p => (row f p).trans (congrFun (hr f) p.val))
    adm bound hr' hat
  have hcusp (f : A) : (u f).val ∈ individualTarget Z h des :=
    ⟨(u f).property, cuspidal_of_individual_rows des ih _ (fun p =>
      (q (H.height (H.parameter.index p)) f).val) (hreg f)⟩
  let ε := (((Z.orbital h).subtype).comp u).codRestrict (individualTarget Z h des) hcusp
  have rep (f : A) (δ : stableGeom (C.E.levi i).Y) :
      H.pairing δ (ε f).val = H.byStableHeight q U δ f := by
    rw [H.byStableHeight_apply]
    change (∑ᶠ b, δ.val ((u f).val.val b)) = _
    exact congrArg finsum (funext fun b =>
      (hval f δ b).trans (LinearMap.congr_fun (hv (H.stablePart b δ)).symm _))
  have r : a.RealizesAt q U ε := ⟨rep, fun hn => (hn he).elim⟩
  refine ⟨he, ε, ⟨r, c, hu, hhat, ?_⟩, fun _ hx => a.uniqueAt hx.1 r⟩
  intro f δ
  exact (congrArg (H.pairing δ) (hu f)).trans
    ((map_add _ _ _).trans (congrArg (· + H.pairing δ (m.θM f)) (rep f δ)))

end SupplementaryDatum
end Langlands.Stabilization.Geometric
