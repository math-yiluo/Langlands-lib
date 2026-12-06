import Langlands.Analysis.Meromorphic.ScalarIdentity
import Langlands.Covering.GenuineBorelConstantTerm
import Langlands.Covering.GenuineBorelFlatFamilies

/-! # Covered Borel intertwining in the compact picture -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Covering.GenuineAutomorphic

open Langlands.Analysis.Meromorphic Langlands.GeneralLinear Langlands.Global
open MeasureTheory NumberField PrimitiveAdelicHeight
open scoped Manifold

universe u v

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type v} [Group E]
  {p : E →* AdelicGL K r} {s : RationalGL K r →* E}

/-- Right multiplication by an element of the standard compact subgroup preserves an Iwasawa
diagonal. -/
theorem IsBorelIwasawaDiagonal.mul_right_of_mem_standardCompact
    {x k : AdelicGL K r} {t : Fin r → Ideles K} (hx : IsBorelIwasawaDiagonal x t)
    (hk : k ∈ standardCompact K r) : IsBorelIwasawaDiagonal (x * k) t := by
  obtain ⟨β, κ, ⟨h, hβ, hκ⟩, ht⟩ := hx
  exact ⟨β, κ * k, ⟨by rw [h, mul_assoc], hβ, (standardCompact K r).mul_mem hκ hk⟩, ht⟩

/-- Forming a flat family commutes with right translation by an element over the standard compact
subgroup. -/
theorem flatBorelFamily_comp_right_of_mem_standardCompact (p : E →* AdelicGL K r)
    (ν : Fin r → ℂ) (f : E → ℂ) {h : E} (hh : p h ∈ standardCompact K r) :
    flatBorelFamily p (fun x => f (x * h)) ν = fun x => flatBorelFamily p f ν (x * h) := by
  funext x
  obtain ⟨t, ht⟩ := exists_isBorelIwasawaDiagonal (p x)
  have hxt : IsBorelIwasawaDiagonal (p (x * h)) t := by
    rw [map_mul]
    exact ht.mul_right_of_mem_standardCompact hh
  rw [isFlatBorelFamily_flatBorelFamily p _ ν x t ht,
    isFlatBorelFamily_flatBorelFamily p f ν (x * h) t hxt]

variable [TopologicalSpace E]
  (U : UnipotentLiftFamily p s) (μ : @Measure (Adeles K) (borel (Adeles K)))
  (w : Equiv.Perm (Fin r))

/-- The coordinate intertwining integral commutes with right translation. -/
theorem borelIntertwiningIntegral_comp_right (f : E → ℂ) (g h : E) :
    borelIntertwiningIntegral U μ w (fun x => f (x * h)) g =
      borelIntertwiningIntegral U μ w f (g * h) := by
  simp only [borelIntertwiningIntegral, borelIntertwiningIntegrand, mul_assoc]

/-- The intertwining integral of a flat section with the Weyl-transformed Iwasawa height
divided out, as in the compact picture of the target induction. -/
def borelFlatIntertwiningInCompactPicture (ν : Fin r → ℂ) (f : E → ℂ) (g : E) : ℂ :=
  (borelHeightCharacter (ν ∘ w.symm) (exists_isBorelIwasawaDiagonal (p g)).choose)⁻¹ *
    borelIntertwiningIntegral U μ w (flatBorelFamily p f ν) g

/-- The compact-picture formula can use any Iwasawa diagonal. -/
theorem borelFlatIntertwiningInCompactPicture_eq
    (ν : Fin r → ℂ) (f : E → ℂ) {g : E} {t : Fin r → Ideles K}
    (ht : IsBorelIwasawaDiagonal (p g) t) :
    borelFlatIntertwiningInCompactPicture U μ w ν f g =
      (borelHeightCharacter (ν ∘ w.symm) t)⁻¹ *
        borelIntertwiningIntegral U μ w (flatBorelFamily p f ν) g := by
  have hd := (exists_isBorelIwasawaDiagonal (p g)).choose_spec
  simp only [borelFlatIntertwiningInCompactPicture, borelHeightCharacter, hd.norm_eq ht]

/-- The compact-picture intertwining integral commutes with right translation by an element
over the standard compact subgroup. -/
theorem borelFlatIntertwiningInCompactPicture_comp_right_of_mem_standardCompact
    (ν : Fin r → ℂ) (f : E → ℂ) (g : E) {h : E} (hh : p h ∈ standardCompact K r) :
    borelFlatIntertwiningInCompactPicture U μ w ν (fun x => f (x * h)) g =
      borelFlatIntertwiningInCompactPicture U μ w ν f (g * h) := by
  obtain ⟨t, ht⟩ := exists_isBorelIwasawaDiagonal (p g)
  have hgt : IsBorelIwasawaDiagonal (p (g * h)) t := by
    rw [map_mul]
    exact ht.mul_right_of_mem_standardCompact hh
  rw [borelFlatIntertwiningInCompactPicture_eq U μ w ν _ ht,
    borelFlatIntertwiningInCompactPicture_eq U μ w ν _ hgt,
    flatBorelFamily_comp_right_of_mem_standardCompact p ν f hh,
    borelIntertwiningIntegral_comp_right]

/-- Meromorphic continuations of the compact-picture integral inherit the right covariance on
their common domain of holomorphy. -/
theorem eqOn_borelFlatIntertwiningContinuation_comp_right_of_mem_standardCompact
    (f : E → ℂ) (g : E) {h : E} (hh : p h ∈ standardCompact K r)
    {a b : (Fin r → ℂ) → ℂ} {W V : Set (Fin r → ℂ)} (hW : IsOpen W) (hne : W.Nonempty)
    (ha : IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) a V)
    (hb : IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) b V)
    (haW : Set.EqOn a (fun ν =>
      borelFlatIntertwiningInCompactPicture U μ w ν (fun x => f (x * h)) g) W)
    (hbW : Set.EqOn b (fun ν => borelFlatIntertwiningInCompactPicture U μ w ν f (g * h)) W) :
    Set.EqOn a b V := by
  have heq : Set.EqOn a b (W ∩ (V ∩ V)) := by
    intro ν hν
    rw [haW hν.1, hbW hν.1]
    exact borelFlatIntertwiningInCompactPicture_comp_right_of_mem_standardCompact U μ w ν f g hh
  simpa only [Set.inter_self] using ha.eqOn_of_eqOn_open hb hW hne heq

end Langlands.Covering.GenuineAutomorphic
