import Langlands.Stabilization.Ordinary.Spectral.CentralCuspidality
import Langlands.Stabilization.Ordinary.Spectral.QuotientDecay

/-! # Unitary trace estimates modulo central heights -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3000
set_option maxHeartbeats 900000

open MeasureTheory Langlands.HarmonicAnalysis Langlands.BaseChange
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted
open Langlands.Endoscopy.Weighted.OrbitalGerm
open Langlands.Stabilization.Local Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral

universe u v

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {B : Type*} [AddCommGroup B] {D : HeightChart G B}
  {ι Y : Type*} [TopologicalSpace Y] {p : ι → Y} (O : OrbitalChart D ι)
  {Z : Subgroup G} {ζ : Z →* Circle}
  {Ind : ∀ c : Y, Set (geometricAt O.compact (classFilter p c))}
  {temp : Set (O.compact.Q →ₗ[ℂ] ℂ)}

/-- The forms with the specified translation law on compact tests. -/
def matchingForms (Z : Subgroup G) (ζ : Z →* Circle) (temp : Set (O.compact.Q →ₗ[ℂ] ℂ)) :
    Set (O.compact.Q →ₗ[ℂ] ℂ) :=
  {T | T ∈ temp ∧ ∀ (z : Z) f, T (O.compact.classOf (Hecke.TestFunction.leftTranslate z.val f)) =
    (ζ z : ℂ) * T (O.compact.classOf f)}

/-- Select both the full unitary central character and its prescribed restriction.
No uniqueness hypothesis on characters of the zero distribution is needed. -/
theorem descent_matching (hz : Z ≤ Subgroup.center G)
    (hpow : ∀ g : G, ∃ n : ℕ, n ≠ 0 ∧ ∃ z : Subgroup.center G,
      D.linear (Additive.ofMul (z : G)) = n • D.linear (Additive.ofMul g))
    {U : Distribution G} (hu : U ∈ Submodule.span ℂ (virtualFamily.{u,v} O Ind temp))
    {ω : Subgroup.center G → ℂ} (hω : ∀ z, ‖ω z‖ = 1)
    (hw : U ∈ centralSpace centralTranslation ω)
    (he : ∀ (z : Z) f, U (Hecke.TestFunction.leftTranslate z.val f) = (ζ z : ℂ) * U f) :
    ∃ T ∈ Submodule.span ℂ (matchingForms O Z ζ temp) ⊔ (inducedKernel O Ind).dualAnnihilator,
      T.comp O.compact.classOf = U := by
  let ρ := fun z : Z => centralTranslation (Subgroup.inclusion hz z)
  let η := fun z : Z => (ζ z : ℂ)
  let A := virtualFamily.{u,v} O Ind temp ∩ ↑(centralSpace centralTranslation ω)
  have h : U ∈ Submodule.span ℂ (virtualFamily.{u,v} O Ind temp) ⊓
      centralSpace centralTranslation ω := ⟨hu, hw⟩
  rw [span_inf_centralSpace _ _ (virtualFamily_central O Ind temp)] at h
  have hA : ∀ T ∈ A, ∃ ν, T ∈ centralSpace ρ ν := by
    intro T ht
    refine ⟨fun z => ω (Subgroup.inclusion hz z), (mem_centralSpace _ _).mpr fun z => ?_⟩
    exact (mem_centralSpace _ _).mp ht.2 (Subgroup.inclusion hz z)
  have h' : U ∈ Submodule.span ℂ A ⊓ centralSpace ρ η := by
    refine ⟨h, (mem_centralSpace _ _).mpr fun z => ?_⟩
    ext f
    exact he z f
  rw [span_inf_centralSpace ρ η hA] at h'
  apply descent_of_virtualFamily.{u,v} O Ind _ hpow _ hω hw
  refine Submodule.span_mono ?_ h'
  rintro W ⟨⟨hW, hωW⟩, hηW⟩
  rcases hW with ⟨T, ht, ν, hν, hc, l, rfl⟩ | hW
  · rw [realHeightTwist_eq_of_unitary D l hpow hν hω hc hωW] at hηW
    refine Or.inl ⟨T, ⟨ht, ?_⟩, ν, hν, hc, l, rfl⟩
    intro z f
    exact DFunLike.congr_fun ((mem_centralSpace _ _).mp hηW z) f
  · exact Or.inr hW

variable [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  {Q : Type*} {q : B → Q} {s : Q → B}

/-- Compact character values of the ordinary slices at the chosen heights. -/
def centralClassCoefficient (s : Q → B) (T : O.compact.Q →ₗ[ℂ] ℂ) :
    (centralTests O Z ζ).Q →ₗ[ℂ] (Q → ℂ) :=
  LinearMap.pi fun a => T.comp ((O.component (s a)).comp (centralToAlmost O Z ζ))

theorem centralClassCoefficient_mk (s : Q → B) (T : O.compact.Q →ₗ[ℂ] ℂ)
    (φ : centralAc D Z ζ) :
    centralClassCoefficient O s T ((centralTests O Z ζ).classOf φ) =
      quotientCoefficient s (T.comp O.compact.classOf) φ := rfl

theorem centralClassCoefficient_finite [SMul Z ι] (hZ : IsCentralTranslation O Z ζ)
    {S : Set ι} (hS : ∀ i, ∃ (z : Z) (j : ι), j ∈ S ∧ z • j = i)
    (hq : IsHeightProjection D Z q) (hs : Function.RightInverse s q)
    (T : O.compact.Q →ₗ[ℂ] ℂ) {x : (centralTests O Z ζ).Q}
    (hx : x ∈ LinearMap.range (centralCompactToCentral O hZ hS)) :
    (Function.support (centralClassCoefficient O s T x)).Finite := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨φ, rfl⟩ := Submodule.mkQ_surjective _ a
  exact finite_quotientCoefficient hq hs (T.comp O.compact.classOf)
    ⟨φ.val, (centralCompact_le_centralAc D Z ζ) φ.property⟩ φ.property

variable [SeminormedAddCommGroup Q]

theorem rapid_central_difference [SMul Z ι] (hZ : IsCentralTranslation O Z ζ)
    {S : Set ι} (hS : ∀ i, ∃ (z : Z) (j : ι), j ∈ S ∧ z • j = i)
    (hq : IsHeightProjection D Z q) (hs : Function.RightInverse s q)
    {h : Y → B} (hl : IsLocallyConstant h) (hh : ∀ i, O.ht i = h (p i))
    {x κ : (centralTests O Z ζ).Q} (hx : IsCuspidalOn O h Ind (centralToAlmost O Z ζ x))
    (hc : x + κ ∈ LinearMap.range (centralCompactToCentral O hZ hS))
    (hk : ∀ T ∈ temp, centralClassCoefficient O s T κ ∈ rapidSequences Q)
    {T : O.compact.Q →ₗ[ℂ] ℂ}
    (ht : T ∈ Submodule.span ℂ temp ⊔ (inducedKernel O Ind).dualAnnihilator) :
    centralClassCoefficient O s T x ∈ rapidSequences Q := by
  obtain ⟨U, hu, V, hv, rfl⟩ := Submodule.mem_sup.mp ht
  have he : centralClassCoefficient O s (U + V) x = centralClassCoefficient O s U x := by
    funext a
    have hz := (Submodule.mem_dualAnnihilator _).mp hv _
      (component_mem_inducedKernel O Ind hl hh hx (s a))
    change U _ + V _ = U _
    rw [LinearMap.comp_apply, hz, add_zero]
  rw [he]
  clear ht he
  have huκ : centralClassCoefficient O s U κ ∈ rapidSequences Q := by
    induction hu using Submodule.span_induction with
    | mem T ht => exact hk T ht
    | zero => exact (rapidSequences Q).zero_mem
    | add T W _ _ ht hw => exact (rapidSequences Q).add_mem ht hw
    | smul c T _ ht => exact (rapidSequences Q).smul_mem c ht
  have hu' := mem_rapidSequences_of_finite (centralClassCoefficient_finite O hZ hS hq hs U hc)
  rw [map_add] at hu'
  simpa only [add_sub_cancel_right] using (rapidSequences Q).sub_mem hu' huκ

variable [MeasurableSpace G] [BorelSpace G]
  {V : Type*} [AddCommGroup V] [Module ℂ V]
  (dg : Measure G) [dg.IsHaarMeasure]
  (π : Representation ℂ G V) (hπ : IsAdmissible π)

theorem distribution_translate (hζ : ∀ (z : Z) (v : V), π z.val v = (ζ z : ℂ) • v)
    (z : Z) (f : SchwartzBruhat G) :
    Character.distribution dg π hπ (Hecke.TestFunction.leftTranslate z.val f) =
      (ζ z : ℂ) * Character.distribution dg π hπ f := by
  rw [← twistedDistribution_one, twistedDistribution_apply, twistedDistribution_apply,
    ← smul_eq_mul, ← map_smul]
  apply congrArg FiniteRankEnd.trace
  apply Subtype.ext
  ext v
  change Hecke.integratedAction dg π hπ.1 (Hecke.TestFunction.leftTranslate z.val f) v =
    (ζ z : ℂ) • Hecke.integratedAction dg π hπ.1 f v
  rw [Hecke.integratedAction_leftTranslate, hζ]

/-- The estimate for an actual unitarizable character, assuming decay of the
correction only against the matching tempered forms and only on a section. -/
theorem rapid_central_unitary [SMul Z ι] (hZ : IsCentralTranslation O Z ζ)
    {S : Set ι} (hS : ∀ i, ∃ (z : Z) (j : ι), j ∈ S ∧ z • j = i)
    (hz : Z ≤ Subgroup.center G) (hq : IsHeightProjection D Z q)
    (hs : Function.RightInverse s q)
    (hi : π.IsIrreducible) (hu : IsUnitarizable π)
    (hζ : ∀ (z : Z) (v : V), π z.val v = (ζ z : ℂ) • v)
    (hpow : ∀ g : G, ∃ n : ℕ, n ≠ 0 ∧ ∃ z : Subgroup.center G,
      D.linear (Additive.ofMul (z : G)) = n • D.linear (Additive.ofMul g))
    (hexp : Character.distribution dg π hπ ∈ Submodule.span ℂ (virtualFamily.{u,v} O Ind temp))
    {h : Y → B} (hl : IsLocallyConstant h) (hh : ∀ i, O.ht i = h (p i))
    (φ : centralAc D Z ζ) {κ : (centralTests O Z ζ).Q}
    (hx : IsCuspidalOn O h Ind (O.almost.classOf φ.val))
    (hc : (centralTests O Z ζ).classOf φ + κ ∈ LinearMap.range (centralCompactToCentral O hZ hS))
    (hk : ∀ T ∈ matchingForms O Z ζ temp, centralClassCoefficient O s T κ ∈ rapidSequences Q) :
    quotientCoefficient s (Character.distribution dg π hπ) φ ∈ rapidSequences Q := by
  obtain ⟨ω, hω, hw⟩ := distribution_unitary dg π hπ hi hu
  obtain ⟨T, ht, he⟩ := descent_matching O hz hpow hexp hω hw (distribution_translate dg π hπ hζ)
  rw [← he, ← centralClassCoefficient_mk]
  exact rapid_central_difference O hZ hS hq hs hl hh hx hc hk ht

end Langlands.Stabilization.Ordinary.Spectral
