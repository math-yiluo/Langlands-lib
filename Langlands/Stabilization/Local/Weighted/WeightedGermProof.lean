import Langlands.Stabilization.Local.Weighted.WeightedGermStatement
import Langlands.Stabilization.Local.Weighted.GermsProof

/-! # Extracting the top germ by local projection -/

open Filter Topology Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Stabilization.Local.Weighted

universe u v w x

variable {A B : Tests.{u,v}} {F : Filter (Dist A)} {Y : Type*} [TopologicalSpace Y]
  {p : B.Index → Y} {C : Set Y} {I P g : Dist A →ₗ[ℂ] Dist B}

/-- An expansion makes the difference of the integral and the proper terms local:
its top term annihilates the locally vanishing tests. -/
theorem WeightedExpansion.locality (hg : WeightedExpansion A B F p C I P g) (hC : C.Finite) :
    WeightedLocality A B F p C I P := by
  intro f hf
  filter_upwards [hg.2 f] with γ he
  have hh := (geometricAt_regularNear B p C hC).ge (hg.1 ⟨γ, rfl⟩)
  rw [he, (Submodule.mem_dualAnnihilator _).mp hh f hf, zero_add]

/-- Locality makes the projected difference a top term. Only the difference of a
test from a lift of its local class needs the locality hypothesis. -/
theorem WeightedLocality.expansion (h : WeightedLocality A B F p C I P) (hC : C.Finite) :
    WeightedExpansion A B F p C I P (weightedProjection A B p C I P) := by
  constructor
  · rintro _ ⟨γ, rfl⟩
    exact (geometricAt_regularNear B p C hC).le
      ((shalikaProjection_represents B p C).1 ⟨(I - P) γ, rfl⟩)
  intro f
  let N := vanishing B (regularNear B p C)
  let s := (N.mkQ.exists_rightInverse_of_surjective N.range_mkQ).choose
  have hs : N.mkQ.comp s = LinearMap.id :=
    (N.mkQ.exists_rightInverse_of_surjective N.range_mkQ).choose_spec
  have hd : s (N.mkQ f) - f ∈ N :=
    (Submodule.Quotient.eq N).mp (LinearMap.congr_fun hs (N.mkQ f))
  filter_upwards [h _ hd] with γ he
  change I γ f = (I γ (s (N.mkQ f)) - P γ (s (N.mkQ f))) + P γ f
  rw [map_sub, map_sub] at he
  exact (sub_eq_iff_eq_add.mp ((sub_eq_sub_iff_sub_eq_sub.mp he).symm))

/-- Finite-dimensionality promotes equality test by test to equality of germs. -/
theorem WeightedExpansion.germ_eq [FiniteDimensional ℂ (LocalTests B (regularNear B p C))]
    (hg : WeightedExpansion A B F p C I P g) (hC : C.Finite) :
    (⇑g : Germ F (Dist B)) = weightedShalika A B F p C I P := by
  let g' := weightedProjection A B p C I P
  have hg' := (hg.locality hC).expansion hC
  have hl := geometricAt_regularNear B p C hC
  have he : ∀ᶠ γ in F, γ ∈ Set.univ → g γ = g' γ := by
    refine eventually_eq_of_geometricAt (L := regularNear B p C) (d := g) (d' := g')
      (fun γ => hl.ge (hg.1 ⟨γ, rfl⟩)) (fun γ => hl.ge (hg'.1 ⟨γ, rfl⟩)) ?_
    intro f
    filter_upwards [hg.2 f, hg'.2 f] with γ h h' _
    exact add_right_cancel (h.symm.trans h')
  exact Germ.coe_eq.mpr (he.mono fun γ h => h (Set.mem_univ γ))

/-- If every target test is represented near the source classes by a source test,
and the proper terms are the integral composed with an ordinary germ representative,
then zero is a top term. -/
theorem zero_expansion_of_local_test {Z : Type*} [TopologicalSpace Z] {q : A.Index → Z}
    {D : Set Z} (hD : D.Finite) (hF : F ≤ nearClasses A q D)
    (hloc : ∀ f : B.Q, ∃ f' : A.Q, ∀ᶠ γ in nearClasses A q D, I γ f = γ f')
    (hprop : ∃ g₀, ShalikaRepresentative A q D g₀ ∧ P =ᶠ[F] I.comp g₀) :
    WeightedExpansion A B F p C I P 0 := by
  obtain ⟨g₀, hg₀, hp⟩ := hprop
  constructor
  · simp
  intro f
  obtain ⟨f', hf'⟩ := hloc f
  obtain ⟨U, hU, hu⟩ := (mem_nearClasses A q D _).mp hf'
  filter_upwards [hf'.filter_mono hF, (hg₀.2 f').filter_mono hF, hp] with γ hi he hP
  have hγ := (geometricAt_regularNear A q D hD).le (hg₀.1 ⟨γ, rfl⟩)
  have hUγ : I (g₀ γ) f = g₀ γ f' :=
    hu (supportedOn_mono A q (subset_of_mem_nhdsSet hU) hγ)
  rw [hi, hP, LinearMap.comp_apply, hUγ, he, LinearMap.zero_apply, LinearMap.zero_apply, zero_add]

/-- The weighted germ criterion of MW II.2.3 and II.2.6: locality is equivalent to
the existence of a top term, the projection is one, top terms have the same germ,
the germ ignores the choice of lower representatives, and in the equisingular
situation of II.2.3(1) the germ vanishes. -/
theorem weightedGermLaws : WeightedGermLaws.{u, v, w, x} := by
  intro A B F Y _ p C hC I P
  refine ⟨⟨fun h => ⟨_, h.expansion hC⟩, ?_⟩, fun h => h.expansion hC,
    fun _ h => h.germ_eq hC, ?_, ?_⟩
  · rintro ⟨g, hg⟩
    exact hg.locality hC
  · intro ι _ T J h h' he
    apply Germ.coe_eq.mpr
    have hh : ∀ᶠ γ in F, ∀ l, h l γ = h' l γ := eventually_all.mpr he
    filter_upwards [hh] with γ hγ
    simp only [weightedProjection, LinearMap.comp_apply, LinearMap.sub_apply, properLeviTerms,
      LinearMap.sum_apply, hγ]
  · intro _ Z _ q D hD hF hloc hprop
    have hz : WeightedExpansion A B F p C I P 0 :=
      zero_expansion_of_local_test hD hF hloc hprop
    exact ⟨hz, (hz.germ_eq hC).symm⟩

end Langlands.Stabilization.Local.Weighted
