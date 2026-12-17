import Langlands.Endoscopy.Generic.ShelstadProof
import Langlands.Endoscopy.Generic.ShelstadApplication

/-! # Application of spectral ratios to the archimedean conjecture -/

namespace Langlands.Endoscopy.Generic
open Langlands.Archimedean

theorem continuousConjecture_of_spectral_ratios : ShelstadApplicationStatement := by
  intro F _ _ _ 𝔤 _ _ M _ I G _ _ _ _ w W _ _ P J _ _ S _ _ C d E _ _ R η X t Δ
    hinj hsurj hrel hnorm i₀ h₀ hρ
  exact (shelstad w.U w.χ (fun a => DerivativeSmoothVectors.representation I (R a))
    η (C.proj ∘ t) Δ hinj hsurj hrel
    (fun x a h => hnorm x a ((isGeneric_iff_continuousFunctional I _ w.U w.χ).mpr h))
    i₀ ((isGeneric_iff_continuousFunctional I _ w.U w.χ).mp h₀)).2.2 d.ρ hρ

end Langlands.Endoscopy.Generic
