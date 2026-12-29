import Langlands.Stabilization.Geometric.LocalProjectedRecursion
import Langlands.Stabilization.Geometric.LocalSourceHeightMaps

/-! # Construction of source maps from compact modifications -/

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


namespace Inclusion.CompactRow

variable {G C H} {e : Inclusion G C L} {A : Submodule ℂ G.compactTests}
  {c d : A → L.L.regular → ℂ}

/-- Take the difference before restricting to the height of the argument. -/
def sub (b : e.CompactRow H A c) (a : e.CompactRow H A d) :
    e.CompactRow H A (fun f p => c f p - d f p) where
  row p := b.row p - a.row p
  translates z p x := congrArg₂ (· - ·) (b.translates z p x) (a.translates z p x)
  fixed := by
    intro x
    obtain ⟨K, hk, hK⟩ := b.fixed x
    obtain ⟨U, hu, hU⟩ := a.fixed x
    refine ⟨K ∪ U, hk.union hu, fun i hi => ?_⟩
    exact sub_eq_zero.mpr ((hK i (hi.mono_right (saturation_mono _ subset_union_left))).trans
      (hU i (hi.mono_right (saturation_mono _ subset_union_right))).symm)
  computes f p := congrArg₂ (· - ·) (b.computes f p) (a.computes f p)

theorem law (b : e.CompactRow H A c) (z : C.Z) (f : A) (p : L.L.regular) :
    c f (e.regularShift z p) = (C.ζ z : ℂ)⁻¹ * c f p := by
  rw [b.computes, b.computes, Inclusion.regularShift, b.translates, e.input_translate]
  exact map_smul _ _ _

/-- Remove the correction term from the character law on the compact row. -/
theorem uncorrected (b : e.CompactRow H A c) (E : H.Evaluations)
    (I : Dist M.tests →ₗ[ℂ] Dist X.tests) (θ : A →ₗ[ℂ] C.tests) (compat : C.Compatible E)
    (he : ∀ f (p : L.L.regular),
      I (E.row p.val) (G.inputAt L p.val f.val) + E.eval p.val (C.values (θ f)) = c f p)
    (f : A) : C.RegularData L.L.regular (fun p => G.projected H L A I (E.row p) f) := by
  have h (p : L.L.regular) : G.projected H L A I (E.row p.val) f =
      c f p - E.eval p.val (C.values (θ f)) := by
    rw [G.projected_regular H L A I E f p.val]
    exact eq_sub_iff_add_eq.mpr (he f p)
  refine ⟨e.shift_mem, fun z p hp => ?_⟩
  let i : L.L.regular := ⟨p, hp⟩
  change G.projected H L A I (E.row (e.regularShift z i).val) f =
    _ * G.projected H L A I (E.row i.val) f
  rw [h (e.regularShift z i), h i, b.law, mul_sub, Inclusion.regularShift]
  rw [C.equivariant E compat (θ f) z i.val]

end Inclusion.CompactRow

/-- The compact representative can vary, but the cuspidal map is unique. -/
theorem existsUnique_projected (e : Inclusion G C L) (hZ : Function.Surjective e.lift)
    (E : H.Evaluations)
    {R : K → SourceSpace F} (D : ∀ k, SourceLevi M (R k))
    (A : Submodule ℂ G.compactTests) (I : Dist M.tests →ₗ[ℂ] Dist X.tests)
    (θ : A →ₗ[ℂ] C.tests) (s : HeightSection (twistedHeight M.α) C.Z V)
    (compat : C.Compatible E) (sep : E.Separates L)
    (hg : ∀ y, E.Germs (A := A) L ((G.projectedTest L A y).dualMap.comp I))
    (c : A → L.L.regular → ℂ) (b : e.CompactRow H A c)
    (he : ∀ f (p : L.L.regular),
      I (E.row p.val) (G.inputAt L p.val f.val) + E.eval p.val (C.values (θ f)) = c f p)
    (hz : ∀ f : A, ∀ k (p : (D k).L.regular),
      I (E.row ((D k).L.ambient p)) (G.inputAt L ((D k).L.ambient p) f.val) = 0) :
    ∃! ε, ∃ κ, C.Realizes (A := A) E D L (G.projected H L A I) θ ε κ := by
  have bound := C.bound_of_compact (A := A) H L E (G.projected H L A I) θ s
    (fun p f => c f p) (b.bounded hZ) (by
      intro f p
      erw [G.projected_regular H L A I E f p.val]
      exact he f p)
  obtain ⟨ε, κ, add, reg, pair⟩ := C.exists_cuspidal (A := A) E D L
    (G.projected H L A I) θ compat sep s (G.projected_germs H L A I E hg) bound
    (b.uncorrected E I θ compat he) (by
      intro f k p
      erw [G.projected_regular H L A I E f ((D k).L.ambient p)]
      exact hz f k p)
  refine ⟨ε, ⟨κ, add, reg, pair⟩, ?_⟩
  rintro ε' ⟨κ', h⟩
  exact LinearMap.ext fun f => Subtype.ext ((reg f _).mpr ((h.regular f _).mp rfl))

variable [CharZero F] {Z J : Type} [Fintype J] (T : TranslatedUnipotent X Z J)
  {t : LocalTriplet X} {laws : DescentLaws.{0}}

set_option maxHeartbeats 600000 in
theorem ordinary_construction {P : ComparisonDomain} {Q : GermPairDomain}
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
    (hZ : Function.Surjective e.lift)
    (bo : e.CompactRow H (G.zeroTests T) m.Ihat)
    (be : e.CompactRow H (G.zeroTests T) m.IhatE) :
    ∃! ε, ∃ κ, C.Realizes (A := G.zeroTests T) H.ordinary (fun k => (D k).levi) L
      (G.ordinaryValue H T a) m.correction ε κ := by
  refine G.existsUnique_projected C H e hZ H.ordinary (fun k => (D k).levi) (G.zeroTests T)
    (weightedDefect a) m.correction s (C.ordinary_compatible H) (Evaluations.ordinary_separates L H)
    ?_ m.supplementary (be.sub bo) ?_ ?_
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
  · intro f p
    have h := m.add_eval_correction f p
    rw [he, ho] at h
    exact h
  · intro f k p
    exact LinearMap.congr_fun ((D k).vanish ih p) (G.inputAt L ((D k).levi.L.ambient p) f.val)

set_option maxHeartbeats 600000 in
theorem principal_construction {P : StabilityDomain} {Q : StableGermDomain}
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
    (hZ : Function.Surjective e.lift)
    (hb : e.CompactRow H (G.unsZeroTests T S.ambient) m.Shat) :
    ∃! ε, ∃ κ, C.Realizes (A := G.unsZeroTests T S.ambient) (H.stable S.levi)
      (fun k => (D k).levi) L (G.principalValue H T S B) m.θM ε κ := by
  refine G.existsUnique_projected C H e hZ (H.stable S.levi) (fun k => (D k).levi)
    (G.unsZeroTests T S.ambient) (S.integral B) m.θM s (C.stable_compatible H S.levi)
    (Evaluations.stable_separates L H S.levi) ?_ _ hb ?_ ?_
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
