import Langlands.Stabilization.Geometric.LocalSourceMaps
import Langlands.Stabilization.Geometric.LocalSourceProjected

/-! # Cuspidal maps on the central character test spaces -/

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
  {V : Set (HeightImage M.α)} {K : Type*}

/-- Construct a cuspidal class and its compact modification from the
compact-input germs, compact support and vanishing on induced rows. -/
theorem exists_projected (e : Inclusion G C L) (E : H.Evaluations)
    {R : K → SourceSpace F} (D : ∀ k, SourceLevi M (R k))
    (A : Submodule ℂ G.compactTests) (I : Dist M.tests →ₗ[ℂ] Dist X.tests)
    (θ : A →ₗ[ℂ] C.tests) (s : HeightSection (twistedHeight M.α) C.Z V)
    (compat : C.Compatible E) (sep : E.Separates L) (cov : e.Covariant E I)
    (hg : ∀ y, E.Germs (A := A) L ((G.projectedTest L A y).dualMap.comp I))
    (b : L.L.regular → A → ℂ) (hb : SupportedOnCompact C.Z (locus H L) b)
    (he : ∀ f (p : L.L.regular),
      I (E.row p.val) (G.inputAt L p.val f.val) + E.eval p.val (C.values (θ f)) = b p f)
    (hz : ∀ f : A, ∀ k (p : (D k).L.regular),
      I (E.row ((D k).L.ambient p)) (G.inputAt L ((D k).L.ambient p) f.val) = 0) :
    ∃ ε κ, C.Realizes (A := A) E D L (G.projected H L A I) θ ε κ := by
  have bound := C.bound_of_compact (A := A) H L E (G.projected H L A I) θ s b hb (by
    intro f p
    erw [G.projected_regular H L A I E f p.val]
    exact he f p)
  obtain ⟨ε, κ, add, reg, pair⟩ := C.exists_cuspidal (A := A) E D L
    (G.projected H L A I) θ compat sep s (G.projected_germs H L A I E hg) bound
    (G.projected_data H L A I E e cov) (by
      intro f k p
      erw [G.projected_regular H L A I E f ((D k).L.ambient p)]
      exact hz f k p)
  exact ⟨ε, κ, add, reg, pair⟩

variable [CharZero F] {Z J : Type} [Fintype J] (T : TranslatedUnipotent X Z J)
  {t : LocalTriplet X} {laws : DescentLaws.{0}}

/-- Endoscopic minus ordinary weighted integral at projected heights. -/
def ordinaryValue (a : ComparisonInputs t L) :=
  G.projected H L (G.zeroTests T) (weightedDefect a)

/-- Principal stable integral on the unstable parabolic null space. -/
def principalValue (S : StableInputs t L) (B : LocalSystemB X) :=
  G.projected H L (G.unsZeroTests T S.ambient) (S.integral B)

set_option maxHeartbeats 600000 in
theorem ordinary_height_map {P : ComparisonDomain} {Q : GermPairDomain}
    (e : Inclusion G C L) (a : ComparisonInputs t L) (D : K → OrdinaryDescent laws P a)
    (ih : LocalInductionHypotheses (ComparisonAssertion P) t L)
    (dev : OnPriorTriplets (PairedDevelopments P Q) t.kind t.dimSC)
    (ht : ∀ c, Tendsto M.tests.eval (sourceRegularNear L (H.centre c))
      ((H.centre c).near (equisingularSupport L)))
    (data : ∀ c, ∃ (U : GermCentre X) (N : Type) (_ : Fintype N)
      (m : N → GermPairTerm P Q t L (H.centre c)) (gE g : Dist M.tests →ₗ[ℂ] Dist X.tests),
      PairedGermExpansion a U m gE g ∧ T.OrdinaryTop Q t L (H.centre c) gE g U)
    (s : HeightSection (twistedHeight M.α) C.Z V)
    (m : OrdinaryCompactModification L.L.regular (G.zeroTests T) C.tests
      (fun p => (C.orbitals H.ordinary).orbital p.val))
    (ho : ∀ f p, m.I f p = a.invariant.integral (M.tests.eval p.val) (G.inputAt L p.val f.val))
    (he : ∀ f p, m.IE f p = a.E.integral a.stable (M.tests.eval p.val) (G.inputAt L p.val f.val))
    (bo : SupportedOnCompact C.Z (locus H L) fun i f => m.Ihat f i)
    (be : SupportedOnCompact C.Z (locus H L) fun i f => m.IhatE f i)
    (zo : e.Covariant H.ordinary a.invariant.integral)
    (ze : e.Covariant H.ordinary (a.E.integral a.stable)) :
    ∃ ε κ, C.Realizes (A := G.zeroTests T) H.ordinary (fun k => (D k).levi) L
      (G.ordinaryValue H T a) m.correction ε κ := by
  refine G.exists_projected C H e H.ordinary (fun k => (D k).levi) (G.zeroTests T)
    (weightedDefect a) m.correction s (C.ordinary_compatible H) (Evaluations.ordinary_separates L H)
    (Inclusion.Covariant.sub e ze zo) ?_ (fun i f => m.supplementary f i) ?_ ?_ ?_
  · intro y
    refine Evaluations.ordinary_germs (A := G.zeroTests T) (H := H)
      (G.projectedTest L (G.zeroTests T) y) a ih dev ht ?_
    intro c
    obtain ⟨U, N, _, m', gE, g, hp, top⟩ := data c
    refine ⟨U, N, inferInstance, m', gE, g, hp, fun f => ?_⟩
    cases top with
    | descent _ b h₁ h₂ => exact .descent b h₁ h₂
    | central z h₁ h₂ h₃ =>
      have hf := G.zero_slice T f (leviHeight L.L y)
      rw [T.zeroSpace_comap] at hf
      exact T.ordinaryCentral (Q := Q) (t := t) (L := L) LinearMap.id z h₁ h₂ h₃
        (Submodule.mem_comap.mp hf)
  · intro f
    obtain ⟨K, hk, hK⟩ := bo f
    obtain ⟨U, hu, hU⟩ := be f
    refine ⟨K ∪ U, hk.union hu, fun i hi => ?_⟩
    exact sub_eq_zero.mpr ((hU i (hi.mono_right (saturation_mono _ subset_union_right))).trans
      (hK i (hi.mono_right (saturation_mono _ subset_union_left))).symm)
  · intro f p
    have h := m.add_eval_correction f p
    rw [he, ho] at h
    exact h
  · intro f k p
    exact LinearMap.congr_fun ((D k).vanish ih p) (G.inputAt L ((D k).levi.L.ambient p) f.val)

set_option maxHeartbeats 600000 in
theorem principal_height_map {P : StabilityDomain} {Q : StableGermDomain}
    (e : Inclusion G C L) (S : StableInputs t L) (B : LocalSystemB X)
    (D : K → PrincipalDescent laws P S B)
    (ih : LocalInductionHypotheses (StabilityAssertion P) t L)
    (dev : OnPriorTriplets (StableDevelopments P Q) t.kind t.dimSC)
    (ht : ∀ c, Tendsto M.tests.eval (sourceRegularNear L (H.centre c))
      ((H.centre c).near (equisingularSupport L)))
    (data : ∀ c, ∃ (U : GermCentre X) (N : Type) (_ : Fintype N)
      (m : N → StableGermTerm P Q S (H.centre c)) (g : Dist M.tests →ₗ[ℂ] Dist X.tests),
      PrincipalExpansion S B (H.centre c) U m g ∧ T.PrincipalTop Q S (H.centre c) g U)
    (s : HeightSection (twistedHeight M.α) C.Z V)
    (m : StableCompactModification L.L.regular (G.unsZeroTests T S.ambient) C.tests
      (fun p => (C.orbitals (H.stable S.levi)).orbital p.val))
    (hr : ∀ f p, m.Sr f p =
      S.integral B (stableRow M.tests (sourceRows M S.levi) p.val) (G.inputAt L p.val f.val))
    (hs : ∀ f : G.unsZeroTests T S.ambient,
      (∀ y, G.sliceClass y f.val ∈ stableKernel X.tests (sourceRows X S.ambient)) →
      m.stab f = 0)
    (hb : SupportedOnCompact C.Z (locus H L) fun i f => m.Shat f i)
    (hz : e.Covariant (H.stable S.levi) (S.integral B)) :
    ∃ ε κ, C.Realizes (A := G.unsZeroTests T S.ambient) (H.stable S.levi)
      (fun k => (D k).levi) L (G.principalValue H T S B) m.θM ε κ := by
  refine G.exists_projected C H e (H.stable S.levi) (fun k => (D k).levi)
    (G.unsZeroTests T S.ambient) (S.integral B) m.θM s (C.stable_compatible H S.levi)
    (Evaluations.stable_separates L H S.levi) hz ?_ _ hb ?_ ?_
  · intro y
    refine Evaluations.stable_germs (A := G.unsZeroTests T S.ambient) (H := H)
      (G.projectedTest L (G.unsZeroTests T S.ambient) y) S B ih dev ht
      (G.projected_unstable L T S.ambient y) ?_
    intro c
    obtain ⟨U, N, _, m', g, hp, top⟩ := data c
    refine ⟨U, N, inferInstance, m', g, hp, fun f => ?_⟩
    cases top with
    | descent _ b h₁ => exact .descent b h₁
    | central z h₁ h₂ =>
      have hf := G.uns_slice T S.ambient f (leviHeight L.L y)
      rw [T.unsZeroSpace_comap] at hf
      exact (T.stableCentral (Q := Q) (S := S) LinearMap.id z h₁ h₂
        (Submodule.mem_comap.mp hf)).1
  · intro f p
    have h := m.add_eval_θM (f := f)
      (fun _ _ _ => hs f (fun y => (G.uns_slice T S.ambient f y).2)) p
    rw [hr] at h
    exact h
  · intro f k p
    exact (D k).vanish ih p _ (G.inputAt_unstable L T S.ambient ((D k).levi.L.ambient p) f)

end Langlands.Stabilization.Geometric.SourceCentre
