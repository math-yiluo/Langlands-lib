import Langlands.BaseChange.Unitary.SimilitudeChartQuotientMeasureProof
import Langlands.BaseChange.Unitary.SimilitudeProductMatching
import Batteries.Tactic.OpenPrivate

/-! # Linear forms from regular stable orbital integrals -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000

open Langlands.HarmonicAnalysis Langlands.Hecke.TestFunction Langlands.TraceFormula
open Langlands.Shimura.KottwitzLocal (ConjugacyRepresentatives)
open MeasureTheory

namespace Langlands.BaseChange.Unitary

attribute [local instance high] SimilitudeModel.borelMeasurableSpace leftQuotientMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace leftQuotient_borelSpace

section Linear

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {τ : G →* G} {μ : Measure G} {X : Set G}

/-- Finite representatives and integrable orbital measures on a fibre. -/
structure ChartOrbitalFamily (τ : G →* G) (μ : Measure G) (X : Set G) where
  reps : ConjugacyRepresentatives τ X
  measures : RegularOrbitalMeasures τ μ X
  integrable (x : X) (f : SchwartzBruhat G) :
    Integrable (chartOrbitLinear τ x.val f) (measures.quotient x)

namespace ChartOrbitalFamily

variable (r : ChartOrbitalFamily τ μ X)

/-- Summing the quotient integrals, with weight one at each representative. -/
def stableLinear : SchwartzBruhat G →ₗ[ℂ] ℂ where
  toFun f := ∑ i, ∫ z, chartOrbitLinear τ (r.reps.rep i).val f z ∂r.measures.quotient (r.reps.rep i)
  map_add' f g := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_add, Pi.add_apply]
    exact integral_add (r.integrable _ f) (r.integrable _ g)
  map_smul' a f := by
    simp only [map_smul, Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, integral_smul]

theorem stableLinear_apply (f : SchwartzBruhat G) : r.stableLinear f =
    r.reps.signedOrbitalIntegral r.measures (fun _ => 1) f := by
  simp only [ConjugacyRepresentatives.signedOrbitalIntegral, one_mul]
  rfl

/-- Restrict the stable sum to the spherical subspace at `K`. -/
def spherical (K : Subgroup G) : ↥(biInvariant K K) →ₗ[ℂ] ℂ :=
  r.stableLinear.comp (biInvariant K K).subtype

end ChartOrbitalFamily
end Linear

open private centralizerIdEquiv from Langlands.BaseChange.Unitary.SimilitudeRegularFundamentalLemma

namespace UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (D : UnramifiedSimilitudeDatum F n)
  {γ : D.base.G}

/-- Compatible families obtained from one measure on the ordinary centralizer. -/
structure StableFamilies {γ : D.base.G} (hγ : D.base.IsRegularSemisimple γ)
    (μ : Measure (D.base.centralizer γ)) where
  ordinary : ChartOrbitalFamily (MonoidHom.id D.base.G) D.base.normalizedHaar
    {x | D.base.IsStablyConjugate γ x}
  twisted : ChartOrbitalFamily D.action.toMonoidHom D.upper.normalizedHaar
    {δ | D.IsNormOf γ δ}
  hF : ∀ x : {x | D.base.IsStablyConjugate γ x}, {h : D.base.H //
    MulAut.conj h (D.base.matrixUnit γ) = D.base.matrixUnit x.val}
  hL : ∀ δ : {δ | D.IsNormOf γ δ}, {h : D.upper.H //
    MulAut.conj h (D.upper.matrixUnit (D.baseChange γ)) = D.upper.matrixUnit (D.norm δ.val)}
  transportF (x) : ordinary.measures.centralizer x = μ.map
    ((D.base.centralizerConj hγ (hF x).val (hF x).property x.property.1).trans
      (centralizerIdEquiv D.base x.val) : D.base.centralizer γ → _)
  transportL (δ) : twisted.measures.centralizer δ = μ.map ⇑(D.twistedCentralizerConj hγ
    (hL δ).val (hL δ).property δ.property.1)

/-- Choose orbital measures with a prescribed centralizer normalization. -/
theorem nonempty_stableFamilies (hγ : D.base.IsRegularSemisimple γ)
    (μ : Measure (D.base.centralizer γ)) [μ.IsHaarMeasure] : Nonempty (D.StableFamilies hγ μ) := by
  obtain ⟨r⟩ := D.base.nonempty_ordinaryRepresentatives hγ
  obtain ⟨s⟩ := D.nonempty_twistedRepresentatives hγ
  obtain ⟨o, p, ho, hp⟩ := D.exists_regularOrbitalMeasures hγ μ
    (fun x => ⟨x.property.2.choose, x.property.2.choose_spec⟩)
    (fun δ => ⟨δ.property.2.choose, δ.property.2.choose_spec⟩)
  obtain ⟨hi,hj⟩ := unramifiedSimilitudeRegularOrbitalIntegrability D
  refine ⟨⟨⟨r,o,?_⟩, ⟨s,p,?_⟩, _, _, ho, hp⟩⟩
  · intro x f
    have hx : D.base.IsRegularSemisimple x.val := by
      rw [SimilitudeModel.IsRegularSemisimple, ← x.property.2.choose_spec]
      exact D.base.unitary.isRegularSemisimple_conj hγ _
    exact hi x.val hx f _ (o.haar x) (o.rightInvariant x) _ (o.compatible x)
  · intro δ φ
    have hδ : D.upper.IsRegularSemisimple (D.norm δ.val) := by
      rw [SimilitudeModel.IsRegularSemisimple, ← δ.property.2.choose_spec]
      exact D.upper.unitary.isRegularSemisimple_conj (D.regular_baseChange hγ) _
    exact hj δ.val hδ φ _ (p.haar δ) (p.rightInvariant δ) _ (p.compatible δ)

variable {D} {hγ : D.base.IsRegularSemisimple γ} {μ : Measure (D.base.centralizer γ)}

theorem StableFamilies.eq_of_matching [μ.IsHaarMeasure] (r : D.StableFamilies hγ μ)
    {f : SchwartzBruhat D.base.G} {φ : SchwartzBruhat D.upper.G} (h : RegularStableMatching D f φ) :
    r.ordinary.stableLinear f = r.twisted.stableLinear φ := by
  rw [ChartOrbitalFamily.stableLinear_apply, ChartOrbitalFamily.stableLinear_apply]
  exact ((h γ hγ).2.2 r.ordinary.reps r.twisted.reps μ inferInstance r.hF r.hL).2
    r.ordinary.measures r.twisted.measures ⟨r.transportF, r.transportL⟩ |>.2.2

end UnramifiedSimilitudeDatum

/-- The product identity for stable orbital sums at regular elements, for
independent relative cyclic extensions over the local base fields. -/
theorem stable_prod_of_core {I : Type*} [Fintype I] {F : I → Type*}
    [∀ i, Field (F i)] [∀ i, CharZero (F i)] [∀ i, TopologicalSpace (F i)]
    [∀ i, ValuativeRel (F i)] [∀ i, IsNonarchimedeanLocalField (F i)] {n : ℕ} [NeZero n]
    (D : ∀ i, UnramifiedSimilitudeDatum (F i) n)
    (core : ∀ i f φ, IsNormPair (D i) f φ → RegularStableMatching (D i) f φ)
    {γ : ∀ i, (D i).base.G} {hγ : ∀ i, (D i).base.IsRegularSemisimple (γ i)}
    {μ : ∀ i, Measure ((D i).base.centralizer (γ i))} [∀ i, (μ i).IsHaarMeasure]
    (r : ∀ i, (D i).StableFamilies (hγ i) (μ i))
    {m k : ℕ} (a : Fin m → ∀ i, biInvariant (D i).base.K.subgroup (D i).base.K.subgroup)
    (b : Fin k → ∀ i, biInvariant (D i).upper.K.subgroup (D i).upper.K.subgroup)
    (hs : ∀ χ : ∀ i, (D i).base.UnramifiedCharacter,
      (∑ j, ∏ i, (D i).base.satakeTransform (a j i).val (χ i).val) =
        ∑ j, ∏ i, (D i).upper.satakeTransform (b j i).val ((χ i).val.comp (D i).torusNorm)) :
    (∑ j, ∏ i, (r i).ordinary.stableLinear (a j i).val) =
      ∑ j, ∏ i, (r i).twisted.stableLinear (b j i).val :=
  matching_prod_of_core D core (fun i => (r i).ordinary.spherical (D i).base.K.subgroup)
    (fun i => (r i).twisted.spherical (D i).upper.K.subgroup)
    (fun i _ _ h => (r i).eq_of_matching h) a b hs

end Langlands.BaseChange.Unitary
