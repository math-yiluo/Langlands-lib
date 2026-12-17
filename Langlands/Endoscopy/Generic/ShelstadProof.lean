import Langlands.Endoscopy.Generic.Shelstad
import Langlands.Representation.Archimedean.SmoothHilbert

/-! # Spectral ratios and continuous Whittaker functionals -/

namespace Langlands.Endoscopy.Generic
open Langlands.Archimedean
open scoped Manifold ContDiff

/-- The continuous functional criterion for the smooth-vector topology. -/
theorem isGeneric_iff_continuousFunctional
    {𝔤 : Type*} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤]
    {M : Type*} [TopologicalSpace M] (I : ModelWithCorners ℝ 𝔤 M)
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace M G] [LieGroup I ∞ G]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (R : G →* (E →L[ℂ] E)) (U : Subgroup G) (χ : U →* ℂˣ) :
    IsGeneric I R U χ ↔
      ∃ ℓ : Whittaker.functionals U χ (DerivativeSmoothVectors.representation I R),
        ℓ.val ≠ 0 ∧ Continuous ℓ.val := by
  constructor
  · rintro ⟨ℓ, hn, hc, he⟩
    refine ⟨⟨ℓ.comp (DerivativeSmoothVectors.toSmooth I R).toLinearMap, ?_⟩, ?_, ?_⟩
    · intro u v
      exact he u (DerivativeSmoothVectors.toSmooth I R v)
    · exact hn
    · exact (continuous_iff_isContinuousOnSmoothVectors I R ℓ).mpr hc
  · rintro ⟨ℓ, hn, hc⟩
    refine ⟨ℓ.val.comp (DerivativeSmoothVectors.toSmooth I R).symm.toLinearMap, ?_, ?_, ?_⟩
    · exact hn
    · exact (continuous_iff_isContinuousOnSmoothVectors I R _).mp hc
    · intro u v
      exact ℓ.property u ((DerivativeSmoothVectors.toSmooth I R).symm v)

theorem shelstad.{i,s,g,v,l,x} : ShelstadStatement.{i,s,g,v,l,x} := by
  intro I _ S _ _ G _ U χ V _ _ _ π η X q Δ generic hinj hsurj hrel hnorm i₀ h₀
  have ratio (t : X) (a : I) : η a (q t) / η i₀ (q t) = Δ t a := by
    rw [hrel, hnorm t i₀ h₀, div_one]
  have trace (t : X) (a : I) : (rebaseLine η i₀ a).character (q t) = Δ t a := by
    change LinearMap.trace ℂ ℂ (((η a / η i₀) (q t) : ℂ) • (1 : Module.End ℂ ℂ)) = _
    rw [MonoidHom.div_apply, ratio, map_smul, LinearMap.trace_one]
    simp
  have unique (a : I) (ha : generic a) : a = i₀ := by
    apply hinj
    apply MonoidHom.ext
    intro s
    obtain ⟨t, rfl⟩ := hsurj s
    exact div_eq_one.mp ((ratio t a).trans (hnorm t a ha))
  have trivial (s : S) : (rebaseLine η i₀ i₀).character s = 1 := by
    obtain ⟨t, rfl⟩ := hsurj s
    rw [trace, hnorm t i₀ h₀, Units.val_one]
  refine ⟨trace, ⟨i₀, h₀, unique, trivial⟩, ?_⟩
  intro E _ _ _ ρ hρ
  obtain ⟨e⟩ := hρ i₀
  exact ⟨i₀, h₀, unique, fun s => (congrFun (Representation.char_iso e) s).trans (trivial s)⟩

/-- Specialization to smooth vectors with their iterated-derivative topology. -/
theorem shelstadSmooth
    {𝔤 : Type*} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤]
    {M : Type*} [TopologicalSpace M] (I : ModelWithCorners ℝ 𝔤 M)
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace M G] [LieGroup I ∞ G]
    {J : Type*} [Fintype J] {S : Type*} [Group S] [Fintype S]
    {E : J → Type*} [∀ a, NormedAddCommGroup (E a)] [∀ a, NormedSpace ℂ (E a)]
    (R : ∀ a, G →* (E a →L[ℂ] E a)) (U : Subgroup G) (χ : U →* ℂˣ)
    (η : J → S →* ℂˣ) {X : Type*} (q : X → S) (Δ : X → J → ℂˣ)
    (hinj : Function.Injective η) (hsurj : Function.Surjective q)
    (hrel : ∀ t a b, η a (q t) / η b (q t) = Δ t a / Δ t b)
    (hnorm : ∀ t a, IsGeneric I (R a) U χ → Δ t a = 1)
    (i₀ : J) (h₀ : IsGeneric I (R i₀) U χ) :
    ContinuousStrong U χ (fun a => DerivativeSmoothVectors.representation I (R a))
      (fun a => (rebaseLine η i₀ a).character) := by
  exact (shelstad.{_,_,_,_,0,_} U χ (fun a => DerivativeSmoothVectors.representation I (R a)) η q Δ
    hinj hsurj hrel (fun t a h => hnorm t a ((isGeneric_iff_continuousFunctional I _ U χ).mpr h))
    i₀ ((isGeneric_iff_continuousFunctional I _ U χ).mp h₀)).2.1

end Langlands.Endoscopy.Generic
