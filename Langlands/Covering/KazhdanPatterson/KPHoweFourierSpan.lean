import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupCharacteristicHoweRestriction
import Langlands.HarmonicAnalysis.Bicharacter.CompactOpenDuality
import Langlands.HarmonicAnalysis.Bicharacter.FourierRestriction
import Langlands.HarmonicAnalysis.SchwartzBruhatBoxDecomposition

/-! # Finite span on a common neighborhood from uniform Fourier vanishing -/

noncomputable section

namespace Langlands.KazhdanPatterson

open HarmonicAnalysis HarmonicAnalysis.UnitConjugation MeasureTheory Set Function

set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {A : Type*} [NormedRing A] [ProperSpace A] [SecondCountableTopology A]
  [MeasurableSpace A] [BorelSpace A] [CompactOpenExhaustion A]
  (μ : Measure A) [μ.IsAddHaarMeasure] {e : A → A → ℂ} (he : IsSelfDualBicharacter e)

/-- The subspace on supported tests obtained by restricting Fourier transforms
on lattice-invariant tests and applying Fourier inversion. -/
def kpHoweFourierSpace (M : AddSubgroup A) (hMo : IsOpen (M : Set A)) (hMc : IsCompact (M : Set A))
    (W : Submodule ℂ (Module.Dual ℂ (latticeInvariantTests M))) :
    Submodule ℂ (Module.Dual ℂ (SchwartzBruhat.supportedIn (he.annihilator (M : Set A) : Set A))) := by
  let J := he.annihilator (M : Set A)
  let B := ((bicharacterFourierSB μ he).comp
    (Hecke.TestFunction.pullback (Homeomorph.neg A)).toLinearMap).comp
    (SchwartzBruhat.supportedIn (J : Set A)).subtype
  have hB (f : SchwartzBruhat.supportedIn (J : Set A)) : B f ∈ latticeInvariantTests M := by
    let r := Hecke.TestFunction.pullback (Homeomorph.neg A) f.val
    have hr : support (r : A → ℂ) ⊆ J := by
      intro x hx
      have hn : -x ∈ J := f.property (-x) hx
      change x ∈ J
      simpa only [neg_neg] using J.neg_mem hn
    have hJM : he.annihilator (J : Set A) = M := compactOpenDoubleAnnihilator he M μ hMo hMc
    intro t ht x
    exact bicharacterFourierSB_annihilatorInvariant μ he J r hr t (hJM.symm ▸ ht) x
  exact W.map (B.codRestrict _ hB).dualMap

theorem kpHoweFourierSpace_finite (M : AddSubgroup A) (hMo : IsOpen (M : Set A))
    (hMc : IsCompact (M : Set A)) (W : Submodule ℂ (Module.Dual ℂ (latticeInvariantTests M)))
    [FiniteDimensional ℂ W] : FiniteDimensional ℂ (kpHoweFourierSpace μ he M hMo hMc W) := by
  unfold kpHoweFourierSpace
  exact Module.Finite.map _ _

theorem mem_kpHoweFourierSpace (M : AddSubgroup A) (hMo : IsOpen (M : Set A))
    (hMc : IsCompact (M : Set A)) (W : Submodule ℂ (Module.Dual ℂ (latticeInvariantTests M)))
    (D : Distribution A) (h : restrictToLatticeTests M ((bicharacterFourierSB μ he).dualMap D) ∈ W) :
    D.comp (SchwartzBruhat.supportedIn (he.annihilator (M : Set A) : Set A)).subtype ∈
      kpHoweFourierSpace μ he M hMo hMc W := by
  obtain ⟨c, hc, hInv⟩ := exists_pos_bicharacterFourier_bicharacterFourier μ he
  refine ⟨_, W.smul_mem (c : ℂ)⁻¹ h, ?_⟩
  apply LinearMap.ext
  intro f
  let r := Hecke.TestFunction.pullback (Homeomorph.neg A) f.val
  have hF : bicharacterFourierSB μ he (bicharacterFourierSB μ he r) = (c : ℂ) • f.val := by
    apply Subtype.ext
    funext x
    change bicharacterFourier μ e (bicharacterFourier μ e (r : A → ℂ)) x = (c : ℂ) * f.val x
    rw [hInv _ r.property x]
    change (c : ℂ) * f.val (- -x) = _
    rw [neg_neg]
  change (c : ℂ)⁻¹ * D (bicharacterFourierSB μ he (bicharacterFourierSB μ he r)) = D f.val
  rw [hF, map_smul, smul_eq_mul, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hc.ne')]

variable {F : Type*} [NontriviallyNormedField F] [NormedAlgebra F A]
  [FiniteDimensional F A] [CompleteSpace F] [IsUltrametricDist F] [IsUltrametricDist A]

/-- The parameter `δ` may be fixed before choosing the original lattice and the frequency bound. -/
theorem kpHoweFourierSpan (Γ : Subgroup Aˣ) (d : F) (hd : 1 < ‖d‖)
    (hFin : SubgroupCharacteristicConicFiniteness Γ F) :
    ∃ δ > (0 : ℝ), ∀ (L : AddSubgroup A) (hLo : IsOpen (L : Set A)) (hLc : IsCompact (L : Set A))
        (b : ℝ), 0 < b →
      ∃ (J : AddSubgroup A), IsOpen (J : Set A) ∧ IsCompact (J : Set A) ∧
        ∃ W : Submodule ℂ (Module.Dual ℂ (SchwartzBruhat.supportedIn (J : Set A))),
          FiniteDimensional ℂ W ∧ ∀ D : Distribution A,
            IsSubgroupConjugationInvariant Γ ((bicharacterFourierSB μ he).dualMap D) →
            (∀ x : A, b < ‖x‖ → x ∉ characteristicCone F δ →
              D (bicharacterFourierSB μ he (latticeCosetTest L hLo hLc x)) = 0) →
            D.comp (SchwartzBruhat.supportedIn (J : Set A)).subtype ∈ W := by
  obtain ⟨δ, hδ, hEnlarge⟩ := hFin
  refine ⟨δ, hδ, fun L hLo hLc b hb => ?_⟩
  obtain ⟨M, hMo, hMc, hLM, hM⟩ := hEnlarge L hLo hLc
  obtain ⟨b₁, _, hConst⟩ := largeCharacteristicCoset (A := A) d δ hd hδ M hMc
  let B := {x : A | max b b₁ < ‖x‖ ∧ x ∉ characteristicCone F δ}
  let W := (subgroupVanishingOnLatticeCosets Γ M hMo hMc B).map (restrictToLatticeTests M)
  have hW : FiniteDimensional ℂ W := hM (max b b₁) (hb.trans_le (le_max_left _ _))
  refine ⟨he.annihilator (M : Set A), he.isOpen_annihilator hMc,
    he.isCompact_annihilator_compactOpen M hMo hMc, kpHoweFourierSpace μ he M hMo hMc W,
    kpHoweFourierSpace_finite μ he M hMo hMc W, ?_⟩
  intro D hInv hVan
  apply mem_kpHoweFourierSpace
  refine ⟨_, ?_, rfl⟩
  apply (mem_subgroupVanishingOnLatticeCosets Γ M hMo hMc B _).mpr
  refine ⟨hInv, fun x hx => latticeCosetTest_eq_zero_of_le hLM hLo hLc hMo hMc _ x ?_⟩
  intro l hl
  obtain ⟨hnorm, hφ⟩ := hConst x ((le_max_right _ _).trans_lt hx.1) hx.2 l hl
  apply hVan (x + l)
  · rw [hnorm]
    exact (le_max_left _ _).trans_lt hx.1
  · change ¬ (characteristicSize F (x + l) : ℝ) < δ * ‖x + l‖
    rw [hφ, hnorm]
    exact hx.2

end Langlands.KazhdanPatterson
