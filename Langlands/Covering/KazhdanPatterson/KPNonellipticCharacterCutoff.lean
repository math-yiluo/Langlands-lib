import Langlands.Covering.KazhdanPatterson.KPNonellipticWindow
import Langlands.Covering.KazhdanPatterson.KPCharacterBound
import Langlands.Covering.KazhdanPatterson.KPEllipticCharacterCutoff
import Langlands.BaseChange.Norm

/-! # Removing the regular nonelliptic part of the window pairing -/

noncomputable section

namespace Langlands.KazhdanPatterson

open BaseChange JacquetLanglands MeasureTheory
open NormalizedTwoCocycle.Extension (projection inl)
open scoped Classical

attribute [local instance] trivialCoefficientAction

section Cutoff

variable {F : Type} [Field F] {n r : ℕ}
  (G : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))

/-- The extension by zero of the regular nonelliptic character. -/
def kpNonellipticCharacterCutoff (Θ : G.Extension → ℂ) : G.Extension → ℂ :=
  {g | IsRegularSemisimple (projection G g) ∧ ¬ IsRegularElliptic (projection G g)}.indicator Θ

variable [TopologicalSpace G.Extension] [IsTopologicalGroup G.Extension]
  [T2Space G.Extension] [LocallyCompactSpace G.Extension] [TotallyDisconnectedSpace G.Extension]
  {V : Type} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ G.Extension V} {hρ : IsAdmissible ρ}

theorem kpNonellipticCharacterCutoff_genuine (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (hgen : ∀ a v, ρ (inl G a) v = (ε.val a : ℂ) • v) (Θ : G.Extension → ℂ)
    (hΘ : ∀ g, IsRegularSemisimple (projection G g) → HasCharacterValue ρ hρ g (Θ g))
    (a : rootsOfUnity n F) (g : G.Extension) :
    kpNonellipticCharacterCutoff G Θ (inl G a * g) =
      (ε.val a : ℂ) * kpNonellipticCharacterCutoff G Θ g := by
  simp only [kpNonellipticCharacterCutoff, Set.indicator, Set.mem_ofPred_eq,
    map_mul, NormalizedTwoCocycle.Extension.projection_inl, one_mul]
  split
  · rename_i hg
    exact (hΘ (inl G a * g) (by simpa using hg.1)).unique
      (hasCharacterValue_mul_left_of_scalar (hΘ _ hg.1) (hgen a))
  · exact (mul_zero _).symm

theorem kpNonellipticCharacterCutoff_conj (Θ : G.Extension → ℂ)
    (hΘ : ∀ g, IsRegularSemisimple (projection G g) → HasCharacterValue ρ hρ g (Θ g))
    (x g : G.Extension) :
    kpNonellipticCharacterCutoff G Θ (x⁻¹ * g * x) = kpNonellipticCharacterCutoff G Θ g := by
  simp only [kpNonellipticCharacterCutoff, Set.indicator, Set.mem_ofPred_eq,
    map_mul, map_inv, BaseChange.isRegularSemisimple_conj_iff, BaseChange.isRegularElliptic_conj_iff]
  split
  · next hg => exact (hΘ _ (by rw [map_mul, map_mul, map_inv,
      BaseChange.isRegularSemisimple_conj_iff]; exact hg.1)).unique ((hΘ _ hg.1).conjugate x)
  · rfl

end Cutoff

/-- If the nonelliptic orbital integrals of the test function vanish, the elliptic
pairing is absolutely convergent and has the value of the full pairing. -/
theorem integral_kpEllipticCharacterCutoff_eq_full
    (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
    (r : ℕ) (hr : 0 < r) (c : ℤ)
    (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
    (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F)
    (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) :
    let G : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F) :=
      (steinbergKPCocycle hc ψ n hn hA H 0).pointwiseMul (determinantTwist H c)
    ∀ (D : LocalSplitData (projection G)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)),
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := LocalFieldTopology.t2Space F
    haveI := LocalFieldTopology.generalLinear_t2Space F r
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    letI : MeasurableSpace G.Extension := borel G.Extension
    haveI : BorelSpace G.Extension := ⟨rfl⟩
    ∀ (μ : Measure G.Extension) [μ.IsHaarMeasure] {V : Type} [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ G.Extension V) (hρ : IsAdmissible ρ),
      (∀ a v, ρ (inl G a) v = (ε.val a : ℂ) • v) →
      ∀ Θ Θe f : G.Extension → ℂ,
      (∀ g, IsRegularSemisimple (projection G g) → HasCharacterValue ρ hρ g (Θ g)) →
      (∀ g, IsRegularElliptic (projection G g) → HasCharacterValue ρ hρ g (Θe g)) →
      (∀ a g, f (inl G a * g) = ((ε.val a)⁻¹ : ℂˣ) * f g) →
      HasZeroKPNonellipticOrbits G μ f →
      Integrable (fun g => Θ g * (kpDeterminantWindow G).indicator f g) μ →
      let w := (kpDeterminantWindow G).indicator f
      Integrable (fun g => kpEllipticCharacterCutoff G Θe g * w g) μ ∧
      (∫ g, kpEllipticCharacterCutoff G Θe g * w g ∂μ) = ∫ g, Θ g * w g ∂μ := by
  intro G D ε
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  let : MeasurableSpace G.Extension := borel G.Extension
  have : BorelSpace G.Extension := ⟨rfl⟩
  intro μ _ V _ _ ρ hρ hgen Θ Θe f hΘ hΘe hf horb hi w
  let E := {g | IsRegularElliptic (projection G g)}
  have hE : IsOpen E := (isOpen_regularElliptic F r).preimage D.continuous_projection
  have heq (g) (hg : IsRegularElliptic (projection G g)) : Θe g = Θ g :=
    (hΘe g hg).unique (hΘ g hg.1)
  have hie : Integrable (fun g => kpEllipticCharacterCutoff G Θe g * w g) μ := by
    refine (hi.indicator hE.measurableSet).congr (Filter.Eventually.of_forall fun g => ?_)
    by_cases hg : IsRegularElliptic (projection G g)
    · simp only [E, Set.indicator, Set.mem_ofPred_eq, kpEllipticCharacterCutoff, ite_eq_left hg, heq g hg, w]
    · simp only [E, Set.indicator, Set.mem_ofPred_eq, kpEllipticCharacterCutoff, ite_eq_right hg, zero_mul]
  refine ⟨hie, ?_⟩
  have hdiff : (fun g => Θ g * w g - kpEllipticCharacterCutoff G Θe g * w g) =ᵐ[μ]
      fun g => kpNonellipticCharacterCutoff G Θ g * w g := by
    filter_upwards [ae_regularSemisimple_projection G D hn μ] with g hg
    by_cases he : IsRegularElliptic (projection G g)
    · simp only [kpNonellipticCharacterCutoff, kpEllipticCharacterCutoff, Set.indicator,
        Set.mem_ofPred_eq, he, not_true, and_false, ite_false, ite_true, heq g he, sub_self, zero_mul]
    · simp only [kpNonellipticCharacterCutoff, kpEllipticCharacterCutoff, Set.indicator,
        Set.mem_ofPred_eq, ite_eq_right he, ite_eq_left (And.intro hg he), zero_mul, sub_zero]
  have hz := integral_kpNonellipticWindow_eq_zero F n hζ hn hA H hH r hr c hc ψ hψ D ε μ
    (kpNonellipticCharacterCutoff G Θ) f (kpNonellipticCharacterCutoff_genuine G ε hgen Θ hΘ)
    (kpNonellipticCharacterCutoff_conj G Θ hΘ)
    (fun g hg => Set.indicator_of_notMem (fun h => h.2 hg) _) hf horb
    ((hi.sub hie).congr hdiff)
  have h := (integral_congr_ae hdiff).trans hz
  rw [integral_sub hi hie] at h
  exact (sub_eq_zero.mp h).symm

end Langlands.KazhdanPatterson
