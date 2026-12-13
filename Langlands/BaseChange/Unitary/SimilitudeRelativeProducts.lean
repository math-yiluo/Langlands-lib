import Langlands.BaseChange.Unitary.SimilitudeAmbientFamilies

/-! # Stable matching in a product of relative similitude groups -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 250000

open Langlands.BaseChange Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.HarmonicAnalysis Langlands.Hecke.TestFunction MeasureTheory MeasureTheory.Measure

namespace Langlands.BaseChange.Unitary.RelativeProduct

attribute [local instance high] SimilitudeModel.borelMeasurableSpace leftQuotientMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace leftQuotient_borelSpace

variable {I : Type*} [Fintype I] [DecidableEq I] {F : I → Type*}
    [∀ i, Field (F i)] [∀ i, CharZero (F i)] [∀ i, TopologicalSpace (F i)]
    [∀ i, ValuativeRel (F i)] [∀ i, IsNonarchimedeanLocalField (F i)] {n : ℕ} [NeZero n]
    (D : ∀ i, UnramifiedSimilitudeDatum (F i) n)

abbrev P₀ := ∀ i, (D i).base.G
abbrev Pₑ := ∀ i, (D i).upper.G

def action : MulAut (Pₑ D) := MulEquiv.piCongrRight fun i => (D i).action

def ν₀ : P₀ D →* ∀ i, (F i)ˣ :=
  MonoidHom.pi fun i => (D i).base.multiplier.comp (Pi.evalMonoidHom _ i)

def νₑ : Pₑ D →* ∀ i, (D i).extension.Lˣ :=
  MonoidHom.pi fun i => (D i).upper.multiplier.comp (Pi.evalMonoidHom _ i)

def ordinaryFibre (γ : P₀ D) : Set (P₀ D) := {x | ∀ i, (D i).base.IsStablyConjugate (γ i) (x i)}

def twistedFibre (γ : P₀ D) : Set (Pₑ D) := {δ | ∀ i, (D i).IsNormOf (γ i) (δ i)}

local instance scF (i : I) : SecondCountableTopology (D i).base.G :=
  (D i).base.secondCountableTopology_G
local instance scL (i : I) : SecondCountableTopology (D i).upper.G :=
  (D i).upper.secondCountableTopology_G
local instance haarF (i : I) : (D i).base.normalizedHaar.IsHaarMeasure := by
  unfold SimilitudeModel.normalizedHaar
  infer_instance
local instance haarL (i : I) : (D i).upper.normalizedHaar.IsHaarMeasure := by
  unfold SimilitudeModel.normalizedHaar
  infer_instance
local instance rightF (i : I) : (D i).base.normalizedHaar.IsMulRightInvariant :=
  (unramifiedSimilitudeHaarUnimodular (D i)).1
local instance rightL (i : I) : (D i).upper.normalizedHaar.IsMulRightInvariant :=
  (unramifiedSimilitudeHaarUnimodular (D i)).2

variable {D} {γ : P₀ D} {hγ : ∀ i, (D i).base.IsRegularSemisimple (γ i)}
    {μ : ∀ i, Measure ((D i).base.centralizer (γ i))}
    (r : ∀ i, (D i).StableFamilies (hγ i) (μ i))

open ChartOrbitalFamily

def ordinary : ChartOrbitalFamily (MonoidHom.id (P₀ D))
    (Measure.pi fun i => (D i).base.normalizedHaar) (ordinaryFibre D γ) :=
  product (fun _ _ => rfl) (fun _ => Iff.rfl) (fun _ => continuous_id) (fun i => (r i).ordinary)

def twisted : ChartOrbitalFamily (action D).toMonoidHom
    (Measure.pi fun i => (D i).upper.normalizedHaar) (twistedFibre D γ) :=
  product (fun _ _ => rfl) (fun _ => Iff.rfl) (fun i => (D i).continuous_action)
    (fun i => (r i).twisted)

omit [Fintype I] [DecidableEq I] [NeZero n] in
theorem ordinary_multiplier (x : ordinaryFibre D γ) : ν₀ D x.val = ν₀ D γ :=
  funext fun i => (x.property i).1.symm

theorem twisted_multiplier (b : ∀ i, (D i).extension.Lˣ)
    (hb : ∀ i j, (D i).upper.multiplier ((r i).twisted.reps.rep j).val = b i) (k) :
    νₑ D ((twisted r).reps.rep k).val = b := by
  funext i
  obtain ⟨j,hj⟩ := product_rep (τ := (action D).toMonoidHom) (Y := twistedFibre D γ)
    (fun _ _ => rfl) (fun _ => Iff.rfl) (fun l => (D l).continuous_action)
    (fun l => (r l).twisted) k i
  exact (congrArg (D i).upper.multiplier hj).trans (hb i j)

variable [∀ i, (μ i).IsHaarMeasure]

/-- The two product families match on finite expansions satisfying the product Satake identity. -/
theorem matching (core : ∀ i f φ, IsNormPair (D i) f φ → RegularStableMatching (D i) f φ)
    {m k : ℕ} (a : Fin m → ∀ i, biInvariant (D i).base.K.subgroup (D i).base.K.subgroup)
    (b : Fin k → ∀ i, biInvariant (D i).upper.K.subgroup (D i).upper.K.subgroup)
    (hs : ∀ χ : ∀ i, (D i).base.UnramifiedCharacter,
      (∑ j, ∏ i, (D i).base.satakeTransform (a j i).val (χ i).val) =
        ∑ j, ∏ i, (D i).upper.satakeTransform (b j i).val ((χ i).val.comp (D i).torusNorm)) :
    (ordinary r).stableLinear (∑ j, SchwartzBruhat.piTensor fun i => (a j i).val) =
      (twisted r).stableLinear (∑ j, SchwartzBruhat.piTensor fun i => (b j i).val) := by
  rw [_root_.map_sum, _root_.map_sum]
  refine Eq.trans ?_ ((stable_prod_of_core D core r a b hs).trans (Eq.symm ?_))
  · exact Finset.sum_congr rfl fun j _ => product_stableLinear (τ := MonoidHom.id (P₀ D))
      (Y := ordinaryFibre D γ) (fun _ _ => rfl) (fun _ => Iff.rfl) (fun _ => continuous_id)
      (fun i => (r i).ordinary) (fun i => (a j i).val)
  · exact Finset.sum_congr rfl fun j _ => product_stableLinear (τ := (action D).toMonoidHom)
      (Y := twistedFibre D γ) (fun _ _ => rfl) (fun _ => Iff.rfl) (fun i => (D i).continuous_action)
      (fun i => (r i).twisted) (fun i => (b j i).val)

end Langlands.BaseChange.Unitary.RelativeProduct
