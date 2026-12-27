import Langlands.Stabilization.Ordinary.Spectral.CentralDecay

/-! # Selecting the central character on a subspace of compact tests -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3000
set_option maxHeartbeats 1000000

open MeasureTheory Langlands.HarmonicAnalysis Langlands.BaseChange
open Langlands.Stabilization.Local Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral

section Restriction

variable {A Z : Type*} [AddCommGroup A] [Module ℂ A]
  (X : Submodule ℂ A) (ρ : Z → Module.End ℂ A)
  (hX : ∀ z, ∀ a ∈ X, ρ z a ∈ X)

theorem mem_span_mod_iff {S : Set (A →ₗ[ℂ] ℂ)} {U : A →ₗ[ℂ] ℂ} :
    U ∈ Submodule.span ℂ S ⊔ X.dualAnnihilator ↔
    X.dualRestrict U ∈ Submodule.span ℂ (X.dualRestrict '' S) := by
  rw [← Submodule.map_span, ← Submodule.mem_comap, Submodule.comap_map_eq,
    Submodule.dualRestrict_ker_eq_dualAnnihilator]

include hX in
/-- Restrict to invariant tests before selecting the central character.
The error term can be any form vanishing on these tests. -/
theorem select_central_mod {S : Set (A →ₗ[ℂ] ℂ)}
    (hS : ∀ U ∈ S, ∃ μ, U ∈ centralSpace ρ μ)
    {U : A →ₗ[ℂ] ℂ} {ω : Z → ℂ}
    (hu : U ∈ Submodule.span ℂ S ⊔ X.dualAnnihilator) (hw : U ∈ centralSpace ρ ω) :
    U ∈ Submodule.span ℂ (S ∩ ↑(centralSpace ρ ω)) ⊔ X.dualAnnihilator := by
  let σ : Z → Module.End ℂ X := fun z => (ρ z).restrict (hX z)
  have restricts {T : A →ₗ[ℂ] ℂ} {ν : Z → ℂ} (ht : T ∈ centralSpace ρ ν) :
      X.dualRestrict T ∈ centralSpace σ ν := by
    rw [mem_centralSpace]
    intro z
    apply LinearMap.ext
    intro x
    exact DFunLike.congr_fun ((mem_centralSpace ρ ν).mp ht z) x.val
  have hS' : ∀ T ∈ X.dualRestrict '' S, ∃ ν, T ∈ centralSpace σ ν := by
    rintro _ ⟨T, ht, rfl⟩
    obtain ⟨ν, hν⟩ := hS T ht
    exact ⟨ν, restricts hν⟩
  have h : X.dualRestrict U ∈ Submodule.span ℂ (X.dualRestrict '' S) ⊓ centralSpace σ ω :=
    ⟨(mem_span_mod_iff X).mp hu, restricts hw⟩
  rw [span_inf_centralSpace σ ω hS'] at h
  rw [mem_span_mod_iff]
  refine (Submodule.span_le.mpr ?_) h
  rintro _ ⟨⟨T, ht, rfl⟩, hω⟩
  by_cases he : X.dualRestrict T = 0
  · rw [he]
    exact Submodule.zero_mem _
  obtain ⟨ν, hν⟩ := hS T ht
  have eq : ν = ω := by
    funext z
    exact smul_left_injective ℂ he (((mem_centralSpace σ ν).mp (restricts hν) z).symm.trans
      ((mem_centralSpace σ ω).mp hω z))
  exact Submodule.subset_span ⟨T, ⟨ht, eq ▸ hν⟩, rfl⟩

end Restriction

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {B : Type*} [AddCommGroup B] {D : HeightChart G B}
  {ι : Type*} (O : OrbitalChart D ι) {Z : Subgroup G} {ζ : Z →* Circle}
  (temp : Set (O.compact.Q →ₗ[ℂ] ℂ))

/-- Real unramified twists of the specified forms with unitary
central character, evaluated on compact tests. -/
def twistedForms : Set (Distribution G) :=
  {U | ∃ T ∈ temp, ∃ ω : Subgroup.center G → ℂ, (∀ z, ‖ω z‖ = 1) ∧
    T.comp O.compact.classOf ∈ centralSpace centralTranslation ω ∧
    ∃ l : B →+ ℝ, U = (T.comp O.compact.classOf).comp (realHeightTwist D l)}

variable (X : Submodule ℂ (SchwartzBruhat G))
  (hX : ∀ z, ∀ f ∈ X, centralTranslation z f ∈ X)
  (hz : Z ≤ Subgroup.center G)
  (hpow : ∀ g : G, ∃ n : ℕ, n ≠ 0 ∧ ∃ z : Subgroup.center G,
    D.linear (Additive.ofMul (z : G)) = n • D.linear (Additive.ofMul g))

include hX hz hpow in
theorem matching_mod {U : Distribution G}
    (hu : U ∈ Submodule.span ℂ (twistedForms O temp) ⊔ X.dualAnnihilator)
    {ω : Subgroup.center G → ℂ} (hω : ∀ z, ‖ω z‖ = 1)
    (hw : U ∈ centralSpace centralTranslation ω)
    (he : ∀ (z : Z) f, U (Hecke.TestFunction.leftTranslate z.val f) = (ζ z : ℂ) * U f) :
    U ∈ Submodule.span ℂ (O.compact.classOf.dualMap '' matchingForms O Z ζ temp) ⊔
      X.dualAnnihilator := by
  have hc : ∀ T ∈ twistedForms O temp, ∃ ν, T ∈ centralSpace centralTranslation ν := by
    rintro _ ⟨T, _, ν, _, ht, l, rfl⟩
    exact ⟨_, realHeightTwist_central D l ht⟩
  have h := select_central_mod X centralTranslation hX hc hu hw
  let ρ := fun z : Z => centralTranslation (Subgroup.inclusion hz z)
  let η := fun z : Z => (ζ z : ℂ)
  have h' : U ∈ centralSpace ρ η := by
    rw [mem_centralSpace]
    intro z
    exact LinearMap.ext (he z)
  have h'' := select_central_mod X ρ (fun z => hX (Subgroup.inclusion hz z))
    (fun T ht => ⟨fun z => ω (Subgroup.inclusion hz z),
      (mem_centralSpace _ _).mpr fun z =>
        (mem_centralSpace _ _).mp ht.2 (Subgroup.inclusion hz z)⟩) h h'
  obtain ⟨W, hW, U', hU', eq⟩ := Submodule.mem_sup.mp h''
  refine Submodule.mem_sup.mpr ⟨W, Submodule.span_mono ?_ hW, U', hU', eq⟩
  rintro _ ⟨⟨⟨T, ht, ν, hν, hcT, l, rfl⟩, hωT⟩, hηT⟩
  have hT := realHeightTwist_eq_of_unitary D l hpow hν hω hcT hωT
  rw [hT] at hηT ⊢
  refine ⟨T, ⟨ht, ?_⟩, rfl⟩
  intro z f
  exact DFunLike.congr_fun ((mem_centralSpace ρ η).mp hηT z) f

variable [MeasurableSpace G] [BorelSpace G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  {V : Type*} [AddCommGroup V] [Module ℂ V]
  (dg : Measure G) [dg.IsHaarMeasure]
  (π : Representation ℂ G V) (hπ : IsAdmissible π)

include hX hz hpow in
theorem rapid_of_expansion_mod {Q : Type*} [SeminormedAddCommGroup Q] {s : Q → B}
    (hi : π.IsIrreducible) (hu : IsUnitarizable π)
    (hζ : ∀ (z : Z) (v : V), π z.val v = (ζ z : ℂ) • v)
    (hexp : Character.distribution dg π hπ ∈
      Submodule.span ℂ (twistedForms O temp) ⊔ X.dualAnnihilator)
    (φ : centralAc D Z ζ) (hs : ∀ a, D.slice (s a) φ.val ∈ X)
    (hk : ∀ T ∈ matchingForms O Z ζ temp,
      centralClassCoefficient O s T ((centralTests O Z ζ).classOf φ) ∈ rapidSequences Q) :
    quotientCoefficient s (Character.distribution dg π hπ) φ ∈ rapidSequences Q := by
  obtain ⟨ω, hω, hw⟩ := distribution_unitary dg π hπ hi hu
  have h := matching_mod O temp X hX hz hpow hexp hω hw (distribution_translate dg π hπ hζ)
  let c : Distribution G →ₗ[ℂ] (Q → ℂ) :=
    LinearMap.pi fun a => (Module.Dual.eval ℂ (SchwartzBruhat G)) (D.slice (s a) φ.val)
  suffices Submodule.span ℂ (O.compact.classOf.dualMap '' matchingForms O Z ζ temp) ⊔
      X.dualAnnihilator ≤ (rapidSequences Q).comap c from this h
  refine sup_le (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨T, ht, rfl⟩
    exact hk T ht
  · intro U hU
    rw [Submodule.mem_comap, show c U = 0 from funext fun a =>
      (Submodule.mem_dualAnnihilator U).mp hU _ (hs a)]
    exact Submodule.zero_mem _

end Langlands.Stabilization.Ordinary.Spectral
