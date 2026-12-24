import Langlands.Endoscopy.EllipticSL2.CharacterSeparation
import Langlands.Endoscopy.EllipticSL2.ComparisonIntegral

/-! # Detecting the elliptic comparison by character integrals -/

noncomputable section

open MeasureTheory

namespace Langlands.Endoscopy.EllipticSL2

open Cover Cover.EndoscopicSL2

attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
  torus_isTopologicalGroup torus_t2 torus_compact
attribute [local instance high] torusTopology

variable {F : Type} [NontriviallyNormedField F] [ProperSpace F] [CharZero F]
  {d : F} [Fact (¬ IsSquare d)] (hl : LocalClasses d) (ρ : (Extension d)ˣ →ₜ* ℂˣ)
  [MeasurableSpace (Torus d)] [BorelSpace (Torus d)] (dt : Measure (Torus d))
  [MeasurableSpace (rootCover d)] [BorelSpace (rootCover d)]
  [MeasurableSpace (auxiliaryQuotient d)] [BorelSpace (auxiliaryQuotient d)]

/-- The genuine test has the same character integrals as the ordinary test. -/
def GenuineCharacterMatch (φ : genuineSpace d) (g : Torus d → ℂ) : Prop :=
  ∀ θ : Torus d →ₜ* ℂˣ,
    ∫ p, φ.val p * ((genuineCharacterEquiv hl θ).val p : ℂ) ∂rootCoverMeasure dt hl =
      characterIntegral dt g θ

/-- The scalar quotient integrals for the auxiliary test give the ordinary character integrals. -/
def AuxiliaryCharacterMatch (A : auxiliarySpace ρ.toMonoidHom) (g : Torus d → ℂ) : Prop :=
  ∀ θ : Torus d →ₜ* ℂˣ,
    ∫ q, auxiliaryCharacterProduct ρ A (auxiliaryDual ρ θ) q ∂auxiliaryQuotientMeasure dt =
      characterIntegral dt g θ

variable [dt.IsHaarMeasure] (hs : CharactersSeparate (Torus d))

omit [MeasurableSpace (auxiliaryQuotient d)] [BorelSpace (auxiliaryQuotient d)] in
include hs in
theorem genuineCharacterMatch_iff {φ : genuineSpace d} {g : Torus d → ℂ}
    (hφ : Continuous φ.val) (hg : Continuous g) :
    GenuineCharacterMatch hl dt φ g ↔ φ = genuineEquiv hl g := by
  obtain ⟨f, rfl⟩ := (genuineEquiv hl).surjective φ
  have hf := (genuineEquiv_continuous_iff hl f).mp hφ
  constructor
  · intro h
    apply congrArg (genuineEquiv hl)
    exact eq_of_characterIntegral_eq dt hs hf hg <| funext fun θ =>
      (integral_genuineEquiv hl dt θ hf).symm.trans (h θ)
  · rintro he θ
    rw [he]
    exact integral_genuineEquiv hl dt θ hg

omit [MeasurableSpace (rootCover d)] [BorelSpace (rootCover d)] in
include hs in
theorem auxiliaryCharacterMatch_iff {A : auxiliarySpace ρ.toMonoidHom} {g : Torus d → ℂ}
    (hA : Continuous A.val) (hg : Continuous g) :
    AuxiliaryCharacterMatch ρ dt A g ↔ A = auxiliaryLift ρ.toMonoidHom g := by
  obtain ⟨f, rfl⟩ := (auxiliaryLift_bijective ρ.toMonoidHom).2 A
  have hf := (auxiliaryLift_continuous_iff (ρ := ρ.toMonoidHom) ρ.continuous f).mp hA
  constructor
  · intro h
    apply congrArg (auxiliaryLift ρ.toMonoidHom)
    exact eq_of_characterIntegral_eq dt hs hf hg <| funext fun θ =>
      (integral_auxiliaryLift ρ dt θ f).symm.trans (h θ)
  · rintro he θ
    rw [he]
    exact integral_auxiliaryLift ρ dt θ g

include hs in
/-- Equality for every genuine character detects comparison of continuous tests. -/
theorem integral_characterComparison_iff {φ : genuineSpace d} {A : auxiliarySpace ρ.toMonoidHom}
    (hφ : Continuous φ.val) (hA : Continuous A.val) :
    (∀ ξ : GenuineCharacter (coverExtension hl).inl,
      ∫ q, auxiliaryCharacterProduct ρ A (characterComparison hl ρ ξ) q
          ∂auxiliaryQuotientMeasure dt =
        ∫ p, φ.val p * (ξ.val p : ℂ) ∂rootCoverMeasure dt hl) ↔
      A = auxiliaryComparison ρ.toMonoidHom hl φ := by
  constructor
  · intro h
    obtain ⟨g, rfl⟩ := (genuineEquiv hl).surjective φ
    have hg := (genuineEquiv_continuous_iff hl g).mp hφ
    rw [auxiliaryComparison_lift, ← auxiliaryCharacterMatch_iff ρ dt hs hA hg]
    intro θ
    have he : characterComparison hl ρ (genuineCharacterEquiv hl θ) = auxiliaryDual ρ θ := by
      simp [characterComparison]
    rw [← he, h]
    exact integral_genuineEquiv hl dt θ hg
  · rintro rfl ξ
    exact integral_characterComparison hl ρ dt φ ξ hφ

section Disconnected

variable {K : Type} [NontriviallyNormedField K] [ProperSpace K] [TotallyDisconnectedSpace K]

theorem charactersSeparate_nonarchimedeanTorus (b : K) [Fact (¬ IsSquare b)] :
    CharactersSeparate (Torus b) := by
  have : TotallyDisconnectedSpace (Torus b) := by
    refine ⟨fun S _ hS x hx y hy => ?_⟩
    have h := hS.image _ ((extensionCoordinates b).continuous.comp
      (Units.continuous_val.comp (torus_val_continuous b))).continuousOn
    exact Subtype.ext (Units.ext ((extensionCoordinates b).injective
      (h.subsingleton (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hy))))
  exact charactersSeparate_of_totallyDisconnected

end Disconnected

end Langlands.Endoscopy.EllipticSL2
