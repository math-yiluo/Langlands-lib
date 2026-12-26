import Langlands.Stabilization.Local.Weighted.GermConsequencesStatement
import Langlands.Stabilization.Local.Weighted.GermComparisonProof
import Langlands.Stabilization.Local.Weighted.SourceStabilityProof

/-! # The final germ deductions from integral comparison and stability -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology Set
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {t : LocalTriplet X} {L : SourceLevi X M}
  {D : GermCentre M} {U : GermCentre X}

namespace GermCentre

omit [CharZero F]

theorem distributions_eq (D : GermCentre M) :
    D.distributions = geometricAt M.tests (regularNear M.tests D.index {D.c}) := by
  have ho : ∀ s, TwistedSemisimple M.α s →
      (s ∈ D.param.fibre D.c ↔ D.param.P.value s ∈ ({D.c} : Set D.param.T)) :=
    fun s hs => by simp [StableClassParameter.fibre, hs]
  rw [distributions, sourceOver_eq M D.param.P D.param.jordan D.orbits ho,
    (sourceTests M.d D.param.P).supported_eq_sum (finite_singleton D.c), iSup_singleton]
  simp only [regularNear, nhdsSet_singleton]
  rfl

theorem ordinary_mem (D : GermCentre M) (x : Dist M.tests) :
    D.ordinary x ∈ D.distributions := by
  rw [D.distributions_eq]
  exact (shalikaProjection_represents M.tests D.index {D.c}).1 ⟨x, rfl⟩

theorem Expansion.mem {H : Submodule ℂ (Dist M.tests)}
    {I P g : Dist M.tests →ₗ[ℂ] Dist X.tests} (h : D.Expansion U H I P g) (x : Dist M.tests) :
    g x ∈ U.distributions := by
  rw [U.distributions_eq, geometricAt_regularNear _ _ _ (finite_singleton U.c)]
  exact h.1 ⟨x, rfl⟩

theorem near_mono (D : GermCentre M) {H K : Submodule ℂ (Dist M.tests)} (h : H ≤ K) :
    D.near H ≤ D.near K :=
  inf_le_inf_left _ (principal_mono.mpr h)

theorem eventually_mem (D : GermCentre M) (H : Submodule ℂ (Dist M.tests)) :
    ∀ᶠ x in D.near H, x ∈ H :=
  eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)

end GermCentre

namespace GermConsequences

omit [CharZero F] in
private theorem geometric (L : SourceLevi X M) : equisingularSupport L ≤ sourceGeom M :=
  iSup_le fun _ => iSup_le fun _ => inf_le_left

private theorem compare_term {P : ComparisonDomain} {Q : GermPairDomain}
    (ih : LocalInductionHypotheses (ComparisonAssertion P) t L)
    (ig : LocalInductionHypotheses (GermPairAssertion Q) t L) (m : GermPairTerm P Q t L D) :
    ∀ᶠ x in D.near (equisingularSupport L),
      m.rows.E.integral m.rows.stable (m.gE x) = m.rows.invariant.integral (m.g x) := by
  have h := ig.1 m.triplet m.prior m.levi.lower m.lower D m.target m.gE m.g m.contains m.germs
  have he := ih.2 m.levi.upper m.larger m.rows m.selected
  filter_upwards [h.filter_mono (D.near_mono m.restrict)] with x hx
  rw [hx.1]
  exact (((sourceStabilityLaws m.levi.Y X).2.2 _ _).1 _).mp he _ hx.2.1

private theorem stable_term {S : StableInputs t L} {P : StabilityDomain} {Q : StableGermDomain}
    (ih : LocalInductionHypotheses (StabilityAssertion P) t L)
    (ig : LocalInductionHypotheses (StableGermAssertion Q) t L)
    (B : LocalSystemB X) (m : StableGermTerm P Q S D) :
    ∀ᶠ x in D.near (stableEquisingularSupport L S.levi),
      m.rows.integral B (m.g x) ∈ stableDual X.tests (sourceRows X S.ambient) := by
  have h := ig.1 m.triplet m.prior m.levi.lower m.lower m.system D m.target m.g m.contains m.germ
  have hs := ih.2 m.levi.upper m.larger m.rows m.selected B
  filter_upwards [h.filter_mono (D.near_mono m.restrict)] with x hx
  rw [← m.ambient]
  apply (((sourceStabilityLaws m.levi.Y X).2.2 _ _).2 _).mp hs
  exact ⟨hx.1.1, m.compatible ▸ hx.2⟩

end GermConsequences

open GermConsequences in
theorem germConsequencesLaws : GermConsequencesLaws := by
  intro F _ _ _ _ _ X M t L D U _
  let : FiniteDimensional ℂ (LocalTests X.tests (regularNear X.tests U.index {U.c})) := U.finite
  constructor
  · intro C P Q he ih ig H _ m gE g hE hg
    have eq := (((sourceStabilityLaws M X).2.2 _ _).1 _).mp he
    have hm := eventually_all.mpr (fun i : H => compare_term ih ig (m i))
    have h : ∀ᶠ x in D.near (equisingularSupport L), x ∈ Set.univ → gE x = g x := by
      refine eventually_eq_of_geometricAt (L := regularNear X.tests U.index {U.c})
        (d := gE) (d' := g) (fun x => U.distributions_eq.le (hE.mem x))
        (fun x => U.distributions_eq.le (hg.mem x)) ?_
      intro f
      filter_upwards [D.eventually_mem _, hm, hE.2 f, hg.2 f] with x hx hx' ha hb _
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply,
        eq x (geometric L hx), eq _ (D.ordinary_mem x).1, hx'] at ha hb
      exact add_right_cancel (ha.symm.trans hb)
    exact h.mono fun x hx => ⟨hx (mem_univ x), hg.mem x⟩
  · intro S P Q hs ih ig B H _ m g hg
    let : FiniteDimensional ℂ (LocalTests M.tests (regularNear M.tests D.index {D.c})) := D.finite
    have st := (((sourceStabilityLaws M X).2.2 _ _).2 _).mp (hs B)
    have hm := eventually_all.mpr (fun i : H => stable_term ih ig B (m i))
    have hu := (eventually_stable_germ M.tests (sourceRows M S.levi) D.index {D.c}
      (shalikaProjection_represents M.tests D.index {D.c})).filter_mono
      (show D.near (stableEquisingularSupport L S.levi) ≤ nearClasses M.tests D.index {D.c}
        from inf_le_left)
    have h : ∀ᶠ x in D.near (stableEquisingularSupport L S.levi),
        g x ∈ stableDual X.tests (sourceRows X S.ambient) := by
      apply eventually_kills_subspace (g := g) (L := regularNear X.tests U.index {U.c})
        (by rintro _ ⟨x, rfl⟩; exact U.distributions_eq.le (hg.mem x))
      intro f hf
      filter_upwards [D.eventually_mem _, hu, hm, hg.2 f] with x hx ho hp he
      have h₁ := st x ⟨geometric L hx.1, hx.2⟩
      have h₂ := st (D.ordinary x) ⟨(D.ordinary_mem x).1, ho hx.2⟩
      have h₃ := Submodule.sum_mem (stableDual X.tests (sourceRows X S.ambient))
        (t := Finset.univ) (fun i _ => hp i)
      have hz := (Submodule.mem_dualAnnihilator _).mp
        ((stableDual X.tests (sourceRows X S.ambient)).add_mem h₂ h₃) f hf
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply] at he hz
      rw [(Submodule.mem_dualAnnihilator _).mp h₁ f hf, hz, add_zero] at he
      exact he.symm
    exact h.mono fun x hx => ⟨hg.mem x, hx⟩

end Langlands.Stabilization.Local.Weighted
