import Langlands.Endoscopy.GenericIntertwining.SameLeviConjugationStatement
import Langlands.Representation.Plancherel.NestedStandardIntertwiningIntegral

/-! # Proof of the conjugation of same-Levi integrals by a Weyl lift

`L(x̃) ∘ J_{R|Q}(π) = J_{x̃Rx̃⁻¹|x̃Qx̃⁻¹}(xπ) ∘ L(x̃)`, by the change of variables
`u = x̃ v x̃⁻¹` in the weak same-Levi integrals and uniqueness of weak integrals
against the smooth dual of `π` (AGIKMS §A.6, proof of Proposition 1.7.2).
-/

noncomputable section

open MeasureTheory

namespace Langlands.Endoscopy.GenericIntertwining

open HarmonicAnalysis.SmoothWeakIntegral

universe u v

theorem sameLeviConjugation : SameLeviConjugationStatement.{u, v} := by
  intro G _ _ _ _ V _ _ D E x Q R Q' R' h h' π hM hπ _ _ ν ν' φ hφ hν J J' hJ hJ'
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  apply Subtype.ext
  funext g
  obtain ⟨K, hK, hs⟩ := hJ f (x.rep⁻¹ * g)
  obtain ⟨H, hH, ht⟩ := hJ' (h.left π 1 f) g
  have ht₀ := (hasIntegral_comp_continuousMulEquiv_iff π x.levi.symm ν' H _).mp ht
  have hHK : (fun q => H (φ q)) = K := by
    funext q
    induction q using Quotient.inductionOn with
    | h v =>
      rw [hφ, hH, hK, Lift.Transports.left_eval, one_smul]
      congr 1
      group
  have ht' : HasIntegral π ν (fun q => H (φ q))
      (R'.toParabolic.eval (x.act π) (J' (h.left π 1 f)) g) := by
    intro ℓ
    refine ⟨hν.integrable_comp_of_integrable (ht₀ ℓ).1, ?_⟩
    have hm := (ht₀ ℓ).1.aestronglyMeasurable
    rw [← hν.map_eq] at hm
    rw [← integral_map hν.measurable.aemeasurable hm, hν.map_eq]
    exact (ht₀ ℓ).2
  rw [hHK] at ht'
  have he := hs.unique (Plancherel.StandardIntertwining.compactCofinal hM) hπ ht'
  change R'.toParabolic.eval (x.act π) (h'.left π 1 (J f)) g =
    R'.toParabolic.eval (x.act π) (J' (h.left π 1 f)) g
  rw [Lift.Transports.left_eval, one_smul]
  exact he

end Langlands.Endoscopy.GenericIntertwining
