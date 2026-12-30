import Langlands.Stabilization.Geometric.LocalSourceConstruction
import Langlands.Stabilization.Geometric.LocalWeightedCharacter

/-! # The ordinary cuspidal map at fixed central character -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set Filter
open scoped CategoryTheory.MonObj Pointwise

set_option autoImplicit false

namespace Langlands.Stabilization.Geometric.SourceCentre

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm
open Local Local.HeightChart Local.Weighted SourceHeight Ordinary.Local
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected testGroup

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F} (G : SourceCentre X)
  (C : SourceCentre M) (H : SourceHeight M) {L : SourceLevi X M}
  [CharZero F] {Z J : Type} (T : TranslatedUnipotent X Z J)
  {t : LocalTriplet X} (a : ComparisonInputs t L)

/-- The two weighted integrals on the projected distributions. Each is
specified by the values on arbitrary geometric lifts. -/
structure OrdinaryIntegrals where
  I : C.characterGeom H.ordinary →ₗ[ℂ] Module.Dual ℂ (G.zeroTests T)
  IE : C.characterGeom H.ordinary →ₗ[ℂ] Module.Dual ℂ (G.zeroTests T)
  invariant : ∀ δ : arguments H.ordinary,
    I ((C.projectCharacter H.ordinary).rangeRestrict δ) =
      G.projected H L (G.zeroTests T) a.invariant.integral δ.val
  endoscopic : ∀ δ : arguments H.ordinary,
    IE ((C.projectCharacter H.ordinary).rangeRestrict δ) =
      G.projected H L (G.zeroTests T) (a.E.integral a.stable) δ.val

namespace OrdinaryIntegrals

variable {G C H T a} (w : OrdinaryIntegrals G C H T a)
  {K : Type*} {R : K → SourceSpace F} {D : ∀ k, SourceLevi M (R k)}
  {ε ε' : G.zeroTests T →ₗ[ℂ] C.cuspidal H.ordinary D}

theorem unique (v : OrdinaryIntegrals G C H T a) : w = v := by
  have hs := LinearMap.range_eq_top.mp (C.projectCharacter H.ordinary).range_rangeRestrict
  have hi : w.I = v.I := by
    refine LinearMap.ext fun d => ?_
    obtain ⟨δ,rfl⟩ := hs d
    rw [w.invariant, v.invariant]
  have he : w.IE = v.IE := by
    refine LinearMap.ext fun d => ?_
    obtain ⟨δ,rfl⟩ := hs d
    rw [w.endoscopic, v.endoscopic]
  cases w
  cases v
  congr

/-- Formula (3.1) on the full space of geometric distributions of the
prescribed character. -/
def Evaluates (ε : G.zeroTests T →ₗ[ℂ] C.cuspidal H.ordinary D) : Prop :=
  ∀ d f, C.extendCharacter H.ordinary d (ε f).val = w.IE d f - w.I d f

variable {w}

theorem evaluates_iff {B : Type*} (b : Module.Basis B ℂ (C.characterGeom H.ordinary)) :
    w.Evaluates ε ↔ ∀ i f,
      C.extendCharacter H.ordinary (b i) (ε f).val = w.IE (b i) f - w.I (b i) f := by
  refine ⟨fun h i => h (b i), fun h d f => ?_⟩
  have he : (C.extendCharacter H.ordinary).flip (ε f).val = (w.IE - w.I).flip f :=
    b.ext fun i => h i f
  exact LinearMap.congr_fun he d

theorem Evaluates.unique (h : w.Evaluates ε) (h' : w.Evaluates ε') : ε = ε' :=
  LinearMap.ext fun f => Subtype.ext (C.character_ext H.ordinary fun d =>
    (h d f).trans (h' d f).symm)

/-- The compact correction can be detected on character distributions. -/
theorem Evaluates.corrected_iff (h : w.Evaluates ε)
    (m : OrdinaryCompactModification L.L.regular (G.zeroTests T) C.tests
      (fun p => (C.orbitals H.ordinary).orbital p.val))
    (κ : G.zeroTests T →ₗ[ℂ] C.compactTests) :
    (∀ f, (ε f).val + (C.orbitals H.ordinary).classOf (m.correction f) =
      (C.orbitals H.ordinary).classOf (C.includeCompact (κ f))) ↔
    ∀ d : C.characterGeom H.ordinary, ∀ f, w.IE d f - w.I d f = d.val (κ f) -
      (C.extendCharacter H.ordinary d ((C.orbitals H.ordinary).classOf (m.θME f)) -
        C.extendCharacter H.ordinary d ((C.orbitals H.ordinary).classOf (m.θM f))) := by
  have hc (f : G.zeroTests T) (d : C.characterGeom H.ordinary) :
      C.extendCharacter H.ordinary d ((ε f).val +
        (C.orbitals H.ordinary).classOf (m.correction f)) =
      w.IE d f - w.I d f +
        (C.extendCharacter H.ordinary d ((C.orbitals H.ordinary).classOf (m.θME f)) -
          C.extendCharacter H.ordinary d ((C.orbitals H.ordinary).classOf (m.θM f))) := by
    refine (map_add (C.extendCharacter H.ordinary d) _ _).trans
      (congrArg₂ (· + ·) (h d f) ?_)
    exact map_sub ((C.extendCharacter H.ordinary d).comp (C.orbitals H.ordinary).classOf)
      (m.θME f) (m.θM f)
  constructor
  · intro he d f
    exact eq_sub_iff_add_eq.mpr ((hc f d).symm.trans
      ((congrArg (C.extendCharacter H.ordinary d) (he f)).trans
        (C.extendCharacter_compact H.ordinary d (κ f))))
  · intro he f
    refine C.character_ext H.ordinary fun d => ?_
    exact (hc f d).trans ((eq_sub_iff_add_eq.mp (he d f)).trans
      (C.extendCharacter_compact H.ordinary d (κ f)).symm)

end OrdinaryIntegrals

variable [Fintype J] {K : Type*} {laws : DescentLaws.{0}}

set_option maxHeartbeats 800000 in
/-- Construct both descended weighted terms and the cuspidal map. The
only translation law on unmodified integrals is for the invariant recursion. -/
theorem ordinary_formula {P : ComparisonDomain} {Q : GermPairDomain}
    (e : Inclusion G C L) (a : ComparisonInputs t L) (D : K → OrdinaryDescent laws P a)
    (ih : LocalInductionHypotheses (ComparisonAssertion P) t L)
    (dev : OnPriorTriplets (PairedDevelopments P Q) t.kind t.dimSC)
    (ht : ∀ c, Tendsto M.tests.eval (sourceRegularNear L (H.centre c))
      ((H.centre c).near (equisingularSupport L)))
    (data : ∀ c, ∃ (U : GermCentre X) (N : Type) (_ : Fintype N)
      (m : N → GermPairTerm P Q t L (H.centre c)) (gE g : Dist M.tests →ₗ[ℂ] Dist X.tests),
      PairedGermExpansion a U m gE g ∧ T.OrdinaryTop Q t L (H.centre c) gE g U)
    (r : e.RecursionTranslation a.invariant)
    (m : OrdinaryCompactModification L.L.regular (G.zeroTests T) C.tests
      (fun p => (C.orbitals H.ordinary).orbital p.val))
    (ho : ∀ f p, m.I f p = a.invariant.integral (M.tests.eval p.val) (G.inputAt L p.val f.val))
    (he : ∀ f p, m.IE f p = a.E.integral a.stable (M.tests.eval p.val) (G.inputAt L p.val f.val))
    (hZ : Function.Surjective e.lift)
    (bo : e.CompactRow H (G.zeroTests T) m.Ihat)
    (be : e.CompactRow H (G.zeroTests T) m.IhatE) :
    ∃! w : OrdinaryIntegrals G C H T a,
      ∃! ε : G.zeroTests T →ₗ[ℂ] C.cuspidal H.ordinary (fun k => (D k).levi),
        w.Evaluates ε ∧ ∃ κ, C.Realizes (A := G.zeroTests T) H.ordinary
          (fun k => (D k).levi) L (G.ordinaryValue H T a) m.correction ε κ := by
  obtain ⟨ε, ⟨κ, h⟩, _⟩ := G.ordinary_construction C H T e a D ih dev ht data
    (selectedHeight_section (twistedHeight M.α) C.Z) m ho he hZ bo be
  let w : OrdinaryIntegrals G C H T a :=
    ⟨characterIntegral (r.translates.ker_le H (G.zeroTests T)),
      characterIntegral (h.endoscopic_ker r), characterIntegral_project _,
      characterIntegral_project _⟩
  have hw : w.Evaluates ε := h.ordinary_character r
  exact ⟨w, ⟨ε, ⟨hw, κ, h⟩, fun _ h' => h'.1.unique hw⟩, fun v _ => v.unique w⟩

end Langlands.Stabilization.Geometric.SourceCentre
