import Langlands.Endoscopy.EllipticSL2.SplitOrbit
import Langlands.Endoscopy.EllipticSL2.SimultaneousImage
import Langlands.Analysis.Local.QuotientAutomorphismProof

/-! # Diagonal conjugation differences preserve split regular orbital integrals -/

noncomputable section

open scoped MatrixGroups
open MeasureTheory MeasureTheory.Measure Langlands.HarmonicAnalysis
  Langlands.QuotientIntegration Langlands.TraceFormula

namespace Langlands.Endoscopy.EllipticSL2

attribute [local instance] sl2_locallyCompact sl2_secondCountable orbitBorel
attribute [local instance high] orbitMeasurable

variable {F : Type} [NontriviallyNormedField F] {δ : SL(2, F)} {t : Fˣ}

/-- Dilation followed by an inner automorphism. The correcting element can be
chosen to fix the centralizer of any regular split matrix pointwise. -/
def adjustedDilation (a : Fˣ) (w : SL(2, F)) : SL(2, F) ≃ₜ* SL(2, F) where
  toMulEquiv := (dilateEquiv a).toMulEquiv.trans (MulAut.conj w)
  continuous_toFun := (continuous_const.mul (dilate_continuous a)).mul continuous_const
  continuous_invFun := (dilateEquiv a).symm.continuous.comp
    ((continuous_const.mul continuous_id).mul continuous_const)

theorem exists_adjustedDilation (ht : (t : F) ≠ ↑t⁻¹) (h : δ.val.trace = (t : F) + ↑t⁻¹)
    (a : Fˣ) : ∃ w : SL(2, F), ∀ x ∈ orbitCentralizer δ, adjustedDilation a w x = x := by
  obtain ⟨g,hg⟩ := conj_splitRep ht h
  refine ⟨g * (dilate a g)⁻¹, fun x hx => ?_⟩
  have hx' : g⁻¹ * x * g ∈ orbitCentralizer (splitRep t) := by
    rw [orbitCentralizer, twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff] at hx ⊢
    rw [← hg]
    calc _ = g⁻¹ * (x * δ) * g := by group
         _ = _ := by rw [hx]; group
  have he := dilate_centralizer_splitRep ht a hx'
  rw [map_mul, map_mul, map_inv] at he
  change (g * (dilate a g)⁻¹) * dilate a x * (g * (dilate a g)⁻¹)⁻¹ = x
  calc _ = g * ((dilate a g)⁻¹ * dilate a x * dilate a g) * g⁻¹ := by group
       _ = _ := by rw [he]; group

variable [ProperSpace F] {ν : Measure (orbitQuotient δ)}

theorem integrable_splitOrbit [IsFiniteMeasureOnCompacts ν]
    (ht : (t : F) ≠ ↑t⁻¹) (h : δ.val.trace = (t : F) + ↑t⁻¹)
    {f : SL(2, F) → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable (twistedOrbitFunction (MonoidHom.id _) δ f) ν := by
  have he := splitOrbit_closedEmbedding ht h
  have hEq : twistedOrbitFunction (MonoidHom.id _) δ f =
      f ∘ twistedOrbitFunction (MonoidHom.id _) δ id := by
    funext q
    induction q using Quotient.inductionOn with
    | h g => rfl
  rw [hEq]
  exact (hf.comp he.continuous).integrable_of_hasCompactSupport (hc.comp_isClosedEmbedding he)

/-- The regular split orbital integral as a linear functional on group tests. -/
def splitOrbitLinear (ν : Measure (orbitQuotient δ)) [IsFiniteMeasureOnCompacts ν]
    (ht : (t : F) ≠ ↑t⁻¹) (h : δ.val.trace = (t : F) + ↑t⁻¹) :
    SchwartzBruhat (SL(2, F)) →ₗ[ℂ] ℂ where
  toFun f := orbitalIntegral δ ν f
  map_add' f g := by
    have he : twistedOrbitFunction (MonoidHom.id _) δ (⇑(f + g)) =
        fun q => twistedOrbitFunction (MonoidHom.id _) δ f q +
          twistedOrbitFunction (MonoidHom.id _) δ g q := by
      funext q
      induction q using Quotient.inductionOn with
      | h x => rfl
    unfold orbitalIntegral twistedOrbitalIntegral
    rw [he]
    exact integral_add (integrable_splitOrbit ht h f.continuous f.hasCompactSupport)
      (integrable_splitOrbit ht h g.continuous g.hasCompactSupport)
  map_smul' c f := by
    have he : twistedOrbitFunction (MonoidHom.id _) δ (⇑(c • f)) =
        fun q => c * twistedOrbitFunction (MonoidHom.id _) δ f q := by
      funext q
      induction q using Quotient.inductionOn with
      | h x => rfl
    unfold orbitalIntegral twistedOrbitalIntegral
    rw [he]
    exact integral_const_mul c _

variable [CharZero F] [MeasurableSpace (SL(2, F))] [BorelSpace (SL(2, F))]
  {μ : Measure (SL(2, F))} [μ.IsHaarMeasure]

theorem adjustedDilation_preserving (μ : Measure (SL(2, F))) [μ.IsHaarMeasure]
    (a : Fˣ) (w : SL(2, F)) : MeasurePreserving (adjustedDilation a w) μ μ := by
  have := sl2_rightInvariant μ
  exact (measurePreserving_mul_right μ w⁻¹).comp
    ((measurePreserving_mul_left μ w).comp (dilate_preserving μ a))

variable {dc : Measure (orbitCentralizer δ)} [dc.IsHaarMeasure] [dc.IsMulRightInvariant]

theorem orbitalIntegral_dilate_split (ht : (t : F) ≠ ↑t⁻¹) (h : δ.val.trace = (t : F) + ↑t⁻¹)
    (hν : IsCompatible (orbitCentralizer δ) μ dc ν) (a : Fˣ) (f : SL(2, F) → ℂ) :
    orbitalIntegral δ ν (f ∘ dilate a) = orbitalIntegral δ ν f := by
  obtain ⟨w,hw⟩ := exists_adjustedDilation ht h a
  let α := adjustedDilation a w
  let C := orbitCentralizer δ
  have hC : IsClosed (C : Set (SL(2, F))) := by
    rw [show C = Subgroup.centralizer {δ} from twistedCentralizer_id δ]
    exact Set.isClosed_centralizer _
  let _ : LocallyCompactSpace (orbitCentralizer δ) := hC.locallyCompactSpace
  have : TopologicalSpace.PseudoMetrizableSpace (orbitCentralizer δ) :=
    Topology.IsInducing.subtypeVal.pseudoMetrizableSpace
  have : dc.Regular := Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure dc
  have hα (x : SL(2, F)) : α x ∈ C ↔ x ∈ C := by
    constructor
    · intro hx
      rwa [show x = α x from α.injective (hw (α x) hx).symm]
    · intro hx
      rwa [show α x = x from hw x hx]
  have hδ : α δ = δ := hw δ (by
    rw [orbitCentralizer, twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff])
  have he : subgroupAutomorphism C α hα = ContinuousMulEquiv.refl C := by
    ext x : 1
    exact Subtype.ext (hw x x.property)
  have hm : mulEquivHaarChar α = 1 := by
    rw [mulEquivHaarChar_eq μ]
    have aux (ρ : Measure (SL(2, F))) [ρ.IsHaarMeasure] (heq : ρ = μ) :
        haarScalarFactor μ ρ = 1 := by
      subst ρ
      exact haarScalarFactor_self μ
    exact aux _ (adjustedDilation_preserving μ a w).map_eq
  let β := quotientAutomorphism C α hα
  have hβ : MeasurePreserving β ν ν := by
    refine ⟨β.continuous.measurable, ?_⟩
    rw [show β = quotientAutomorphism C α hα from rfl,
      hν.map_quotientAutomorphism C hC α hα, he, mulEquivHaarChar_refl, hm]
    simp
  let φ := twistedOrbitFunction (MonoidHom.id _) δ f
  have hφ : twistedOrbitFunction (MonoidHom.id _) δ (f ∘ dilate a) =
      fun q => φ (rightTranslate C w (β q)) := by
    funext q
    induction q using Quotient.inductionOn with
    | h x =>
      change f (dilate a (x⁻¹ * δ * x)) = f ((α x * w)⁻¹ * δ * (α x * w))
      apply congrArg f
      calc _ = w⁻¹ * α (x⁻¹ * δ * x) * w := by
                  change _ = w⁻¹ * (w * dilate a (x⁻¹ * δ * x) * w⁻¹) * w
                  group
           _ = _ := by rw [map_mul, map_mul, map_inv, hδ]; group
  unfold orbitalIntegral twistedOrbitalIntegral
  rw [hφ]
  exact (hβ.integral_comp β.toMeasurableEquiv.measurableEmbedding (φ ∘ rightTranslate C w)).trans
    ((hν.right_invariant w).integral_comp (rightTranslate C w).toMeasurableEquiv.measurableEmbedding φ)

theorem orbitalIntegral_split_eq_of_sub_mem (ht : (t : F) ≠ ↑t⁻¹)
    (h : δ.val.trace = (t : F) + ↑t⁻¹) (hν : IsCompatible (orbitCentralizer δ) μ dc ν)
    {f f₀ : SchwartzBruhat (SL(2, F))} (hf : f - f₀ ∈ differences dilateTest) :
    orbitalIntegral δ ν f = orbitalIntegral δ ν f₀ := by
  have := hν.regular.toIsFiniteMeasureOnCompacts
  have he := differences_le_ker dilateTest (splitOrbitLinear ν ht h)
    (fun a g => orbitalIntegral_dilate_split ht h hν a g) hf
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at he
  exact he

end Langlands.Endoscopy.EllipticSL2
