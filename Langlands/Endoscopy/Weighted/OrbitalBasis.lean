import Langlands.Endoscopy.Weighted.OrbitRepresentatives

/-! Rational orbit coordinates on the geometric dual. -/

noncomputable section
open Classical Filter Topology MulAction Set Langlands.HarmonicAnalysis
open Langlands.Endoscopy.SimultaneousTransfer
namespace Langlands.Endoscopy.Weighted.OrbitalGerm.OrbitalSpace
universe u v s w
variable {B : Tests.{u,v}} {Y : Type s} [TopologicalSpace Y] {q : B.Index → Y}
  {O : OrbitalSpace B q}

/-- Rational orbits on which the character is trivial on the stabilizer. -/
abbrev RelevantOrbit (O : OrbitalSpace B q) :=
  ↥(Set.range (fun i : O.Relevant => Quotient.mk (orbitRel O.G O.X) i.val))

def representative (k : O.RelevantOrbit) : O.Relevant := k.property.choose

theorem representative_spec (k : O.RelevantOrbit) :
    Quotient.mk (orbitRel O.G O.X) (representative k).val = k.val := k.property.choose_spec

namespace PointMeasures
variable (M : O.PointMeasures)

def basicValue (k : O.RelevantOrbit) : Dist B := M.value (representative k)

theorem test_ne_zero [T2Space Y] (i : O.Relevant) : ∃ f, M.value i (O.test f) ≠ 0 := by
  by_contra! h
  have hz : (M.value i).comp O.test = 0 := LinearMap.ext h
  have hi := ((M.measure i).support_represents i.property (M.descends i) (M.represents i)).2
  rw [hz, Distribution.support_zero] at hi
  exact hi

variable [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]

/-- On any finite family, tests can isolate an orbit in the limit even when
its boundary meets other orbits of the same semisimple class. -/
theorem isolate (s : Finset O.RelevantOrbit) (k : O.RelevantOrbit) (f : SchwartzBruhat O.X) :
    ∃ a : ℕ → SchwartzBruhat O.X, ∀ j ∈ s,
      Tendsto (fun n => M.basicValue j (O.test (a n))) atTop
        (𝓝 (if j = k then M.basicValue k (O.test f) else 0)) := by
  classical
  let y := O.π (representative k).val
  let D := (fun j : O.RelevantOrbit => O.π (representative j).val) '' (s : Set _) \ {y}
  have hD : D.Finite := ((s.finite_toSet).image _).sdiff
  have hsub : ({y} : Set Y) ⊆ Dᶜ := by rintro _ rfl h; exact h.2 rfl
  obtain ⟨U, hc, hy, ho⟩ := SchwartzBruhat.exists_isClopen_between isCompact_singleton
    hD.isClosed.isOpen_compl hsub
  have sub : orbit O.G (representative k).val ⊆ O.π ⁻¹' {y} := by
    intro z hz
    obtain ⟨g, rfl⟩ := mem_orbit_iff.mp hz
    exact O.invariant g _
  obtain ⟨a, bd, inside, outside⟩ := cut_sequence y sub (by
    intro g x; rw [← orbit_eq_iff, orbit_smul, orbit_eq_iff]) f
  let b := fun n => SchwartzBruhat.cutoff (hc.preimage O.cont) (a n)
  have hbd (n : ℕ) (x : O.X) : ‖b n x‖ ≤ ‖f x‖ := by
    dsimp [b]
    by_cases hx : x ∈ O.π ⁻¹' U
    · rw [indicator_of_mem hx]; exact bd n x
    · rw [indicator_of_notMem hx, norm_zero]; exact norm_nonneg _
  refine ⟨b, fun j hj => ?_⟩
  by_cases e : j = k
  · subst j
    simp only [ite_true]
    apply M.tendsto_at_orbit (representative k) hbd
    intro g
    have hx : g • (representative k).val ∈ orbit O.G (representative k).val :=
      mem_orbit_iff.mpr ⟨g, rfl⟩
    exact (inside _ hx).mono fun _ hn => (indicator_of_mem
      (show g • (representative k).val ∈ O.π ⁻¹' U from hy (sub hx)) _).trans hn
  · simp only [e, ite_false]
    have ev (g : O.G) : ∀ᶠ n in atTop, b n (g • (representative j).val) =
        (0 : SchwartzBruhat O.X) (g • (representative j).val) := by
      by_cases he : O.π (g • (representative j).val) = y
      · have hn : g • (representative j).val ∉ orbit O.G (representative k).val := by
          intro hx
          rw [← orbit_eq_iff, orbit_smul, orbit_eq_iff] at hx
          apply e
          apply Subtype.ext
          rw [← representative_spec j, ← representative_spec k]
          exact Quotient.sound hx
        have hu : g • (representative j).val ∈ O.π ⁻¹' U := hy he
        exact (outside _ he hn).mono fun _ h => (indicator_of_mem hu _).trans h
      · have hd : O.π (g • (representative j).val) ∈ D :=
          ⟨⟨j, hj, (O.invariant g _).symm⟩, he⟩
        have hu : g • (representative j).val ∉ O.π ⁻¹' U := fun h => ho h hd
        exact Eventually.of_forall fun _ => indicator_of_notMem hu _
    simpa only [basicValue, map_zero] using M.tendsto_at_orbit (representative j) hbd ev

theorem independent : LinearIndependent ℂ M.basicValue := by
  classical
  apply linearIndependent_iff'.mpr
  intro s c he k hk
  obtain ⟨f, hf⟩ := M.test_ne_zero (representative k)
  obtain ⟨a, ha⟩ := M.isolate s k f
  have ht := tendsto_finsetSum s fun j hj => (tendsto_const_nhds (x := c j)).mul (ha j hj)
  have hz (n : ℕ) : ∑ j ∈ s, c j * M.basicValue j (O.test (a n)) = 0 := by
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
      using LinearMap.congr_fun he (O.test (a n))
  have hzero := tendsto_nhds_unique ht ((tendsto_const_nhds (x := (0 : ℂ))).congr
    (fun n => (hz n).symm))
  have eq : c k * M.basicValue k (O.test f) = 0 := by
    simpa [mul_ite, hk] using hzero
  exact (mul_eq_zero.mp eq).resolve_right hf

theorem span_basicValue (hu : ∀ g, ‖(O.ω g : ℂ)‖ = 1) :
    Submodule.span ℂ (Set.range M.basicValue) = geometric B (classFilter q) := by
  rw [← M.span hu]
  apply le_antisymm
  · apply Submodule.span_mono
    rintro _ ⟨k, rfl⟩
    exact ⟨representative k, rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    let k : O.RelevantOrbit := ⟨_, i, rfl⟩
    obtain ⟨c, hc⟩ := M.proportional M hu i (representative k)
      (Quotient.exact (representative_spec k).symm)
    rw [hc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k))

/-- A basis indexed by relevant rational orbits for a unitary character. -/
def orbitalBasis (hu : ∀ g, ‖(O.ω g : ℂ)‖ = 1) :
    Module.Basis O.RelevantOrbit ℂ (geometric B (classFilter q)) :=
  (Module.Basis.span M.independent).map (LinearEquiv.ofEq _ _ (M.span_basicValue hu))

theorem orbitalBasis_apply (hu : ∀ g, ‖(O.ω g : ℂ)‖ = 1) (k : O.RelevantOrbit) :
    (M.orbitalBasis hu k).val = M.basicValue k :=
  Module.Basis.coe_span_apply M.independent k

variable {E : Type w} [AddCommGroup E] [Module ℂ E]

/-- Extend prescribed values on the representatives. Only the restriction
of the result to the geometric dual will be intrinsic. -/
def extendValues (u : O.RelevantOrbit → E) : Dist B →ₗ[ℂ] E :=
  (((Module.Basis.span M.independent).constr ℂ u).exists_extend).choose

theorem extendValues_apply (u : O.RelevantOrbit → E) (k : O.RelevantOrbit) :
    M.extendValues u (M.basicValue k) = u k := by
  let b := Module.Basis.span M.independent
  have h := LinearMap.congr_fun ((b.constr ℂ u).exists_extend.choose_spec) (b k)
  rw [LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.constr_basis] at h
  rw [← Module.Basis.coe_span_apply M.independent k]
  exact h

theorem eq_on_geometric (hu : ∀ g, ‖(O.ω g : ℂ)‖ = 1) {f g : Dist B →ₗ[ℂ] E}
    (h : ∀ k, f (M.basicValue k) = g (M.basicValue k)) {τ : Dist B}
    (hτ : τ ∈ geometric B (classFilter q)) : f τ = g τ := by
  rw [← M.span_basicValue hu] at hτ
  apply LinearMap.eqOn_span _ hτ
  rintro _ ⟨k, rfl⟩
  exact h k

end PointMeasures
end Langlands.Endoscopy.Weighted.OrbitalGerm.OrbitalSpace
