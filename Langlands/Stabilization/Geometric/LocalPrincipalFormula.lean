import Langlands.Stabilization.Geometric.LocalSourceConstruction
import Langlands.Stabilization.Geometric.LocalSourceCharacterValues

/-! # The principal stable formula on the unstable test space -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set Filter
open scoped CategoryTheory.MonObj Pointwise

set_option autoImplicit false

namespace Langlands.Stabilization.Geometric

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm
open Local Local.HeightChart Local.Weighted SourceHeight Ordinary.Local
open scoped Endoscopy.SimultaneousTransfer.PointInstances

/-- Restrict all rows and correction maps along a linear map on tests. -/
def StableCompactModification.precomp {I A A' Q : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup A'] [Module ℂ A'] [AddCommGroup Q] [Module ℂ Q]
    {ev : I → Q →ₗ[ℂ] ℂ} (m : StableCompactModification I A Q ev) (u : A' →ₗ[ℂ] A) :
    StableCompactModification I A' Q ev where
  SH := m.SH
  stab := m.stab.comp u
  Λ := m.Λ
  E := m.E
  QL := m.QL
  Sr f := m.Sr (u f)
  Shat f := m.Shat (u f)
  weight := m.weight
  SL := m.SL
  θ l j := (m.θ l j).comp u
  θM := m.θM.comp u
  IsLevi := m.IsLevi
  decomp f := m.decomp (u f)
  vanish l j hj := by rw [m.vanish l j hj, LinearMap.zero_comp]
  factor l j hj := by
    obtain ⟨φ, he⟩ := m.factor l j hj
    exact ⟨φ, congrArg (fun v => LinearMap.comp v u) he⟩

namespace SourceCentre
attribute [local instance] twistedPointTotallyDisconnected testGroup

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F} (G : SourceCentre X)
  (C : SourceCentre M) (H : SourceHeight M) {L : SourceLevi X M}
  {Z J : Type} (T : TranslatedUnipotent X Z J) (P : SourceHeight X) (R : StableSource X)

/-- Stable orbital class of a central compact test. -/
def stableImage : G.compactTests →ₗ[ℂ] (G.orbitals (P.stable R)).Q :=
  (G.orbitals (P.stable R)).classOf.comp G.includeCompact

theorem stableImage_eq_zero (f : G.compactTests) :
    G.stableImage P R f = 0 ↔ ∀ i, (P.stable R).eval i (G.values (G.includeCompact f)) = 0 := by
  constructor
  · intro h i
    exact (congrArg ((G.orbitals (P.stable R)).eval i) h).trans (map_zero _)
  · intro h
    apply (orbitalQuotient (G.orbitals (P.stable R))).2
    exact fun i => (h i).trans (map_zero ((G.orbitals (P.stable R)).eval i)).symm

theorem unsZeroTests_eq :
    G.unsZeroTests T R = G.zeroTests T ⊓ LinearMap.ker (G.stableImage P R) := by
  ext f
  rw [G.mem_unsZeroTests T P R, Submodule.mem_inf, LinearMap.mem_ker, G.stableImage_eq_zero]

theorem unsZeroTests_basis {Y : Type*} (b : Module.Basis Y ℂ (G.characterGeom (P.stable R)))
    (f : G.compactTests) :
    f ∈ G.unsZeroTests T R ↔ f ∈ G.zeroTests T ∧ ∀ i, (b i).val f = 0 := by
  rw [G.unsZeroTests_eq T P R, Submodule.mem_inf, LinearMap.mem_ker]
  refine and_congr_right fun _ => ⟨fun h i => ?_, fun h => ?_⟩
  · exact (G.extendCharacter_compact (P.stable R) (b i) f).symm.trans
      ((congrArg (G.extendCharacter (P.stable R) (b i)) h).trans (map_zero _))
  · have he : (G.extendCharacter (P.stable R)).flip (G.stableImage P R f) =
        (G.extendCharacter (P.stable R)).flip 0 := by
      exact b.ext fun i => (G.extendCharacter_compact (P.stable R) (b i) f).trans
        ((h i).trans (map_zero (G.extendCharacter (P.stable R) (b i))).symm)
    exact G.character_ext (P.stable R) (LinearMap.congr_fun he)

variable [CharZero F] [Fintype J] {K : Type*} {t : LocalTriplet X} {laws : DescentLaws.{0}}

set_option maxHeartbeats 1000000 in
/-- A stable modification on the full test space gives the principal
cuspidal map and a well-defined stable weighted integral on the
unstable part of the parabolic null space. -/
theorem principal_formula (Y : SourceHeight X) {P : StabilityDomain} {Q : StableGermDomain}
    (e : Inclusion G C L) (S : StableInputs t L) (B : LocalSystemB X)
    (D : K → PrincipalDescent laws P S B)
    (ih : LocalInductionHypotheses (StabilityAssertion P) t L)
    (dev : OnPriorTriplets (StableDevelopments P Q) t.kind t.dimSC)
    (ht : ∀ c, Tendsto M.tests.eval (sourceRegularNear L (H.centre c))
      ((H.centre c).near (equisingularSupport L)))
    (data : ∀ c, ∃ (U : GermCentre X) (N : Type) (_ : Fintype N)
      (m : N → StableGermTerm P Q S (H.centre c)) (g : Dist M.tests →ₗ[ℂ] Dist X.tests),
      PrincipalExpansion S B (H.centre c) U m g ∧ T.PrincipalTop Q S (H.centre c) g U)
    (m : StableCompactModification L.L.regular G.compactTests C.tests
      (fun p => (C.orbitals (H.stable S.levi)).orbital p.val))
    (hr : ∀ f p, m.Sr f p =
      S.integral B (stableRow M.tests (sourceRows M S.levi) p.val) (G.inputAt L p.val f))
    (hs : ∃ φ, m.stab = φ ∘ₗ G.stableImage Y S.ambient)
    (hZ : Function.Surjective e.lift)
    (hb : e.CompactRow H (G.unsZeroTests T S.ambient) (fun f => m.Shat f.val)) :
    ∃! W : C.characterGeom (H.stable S.levi) →ₗ[ℂ] Module.Dual ℂ (G.unsZeroTests T S.ambient),
      (∀ δ : arguments (H.stable S.levi), W ((C.projectCharacter (H.stable S.levi)).rangeRestrict δ) =
        G.principalValue H T S B δ.val) ∧
      ∃! ε : G.unsZeroTests T S.ambient →ₗ[ℂ] C.cuspidal (H.stable S.levi) (fun k => (D k).levi),
        (∀ d f, C.extendCharacter (H.stable S.levi) d (ε f).val = W d f) ∧
        ∃ κ, C.Realizes (A := G.unsZeroTests T S.ambient) (H.stable S.levi)
          (fun k => (D k).levi) L (G.principalValue H T S B)
          (m.θM.comp (G.unsZeroTests T S.ambient).subtype) ε κ := by
  let m' := m.precomp (G.unsZeroTests T S.ambient).subtype
  have hz (f : G.unsZeroTests T S.ambient) : m'.stab f = 0 := by
    obtain ⟨φ, hφ⟩ := hs
    have hf := (G.unsZeroTests_eq T Y S.ambient).le f.property
    have hu := LinearMap.mem_ker.mp hf.2
    exact (LinearMap.congr_fun hφ f.val).trans ((congrArg φ hu).trans (map_zero φ))
  obtain ⟨ε, ⟨κ, h⟩, _⟩ := G.principal_construction C H T e S B D ih dev ht data
    (selectedHeight_section (twistedHeight M.α) C.Z) m' (fun f => hr f.val) (fun f _ => hz f) hZ hb
  refine ⟨h.descend, ⟨h.descend_project, ε, ⟨h.character_value, κ, h⟩, ?_⟩, ?_⟩
  · intro ε' he
    exact LinearMap.ext fun f => Subtype.ext (C.character_ext (H.stable S.levi) fun d =>
      (he.1 d f).trans (h.character_value d f).symm)
  · intro W hw
    refine LinearMap.ext fun d => ?_
    obtain ⟨δ,rfl⟩ := LinearMap.range_eq_top.mp
      (C.projectCharacter (H.stable S.levi)).range_rangeRestrict d
    exact (hw.1 δ).trans (h.descend_project δ).symm

end SourceCentre
end Langlands.Stabilization.Geometric
