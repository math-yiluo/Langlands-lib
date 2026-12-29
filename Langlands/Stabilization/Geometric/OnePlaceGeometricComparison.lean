import Langlands.Stabilization.Geometric.RecursiveCentralSources
import Langlands.Stabilization.Geometric.OnePlaceExtensionClasses
import Langlands.Stabilization.Geometric.UnipotentBlockPositions

/-! # The simultaneous geometric comparison with one added place -/

noncomputable section
open Langlands.Global Filter
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

universe s z

namespace Langlands.Stabilization.Geometric

open CoefficientCase CoefficientCase.IdentityAuxiliaries

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{0,0,0,0} F} {p : A.ζ.Part A.V} {S : Finset (Place F)}
    {M : CoefficientSystem.{0,0,0,0} F} {X : M.Resolved}

namespace CoefficientCase.IdentityAuxiliaries

variable {H : A.IdentityAuxiliaries p} {R : StableLevel A p S}
    {K : ∀ e, StableLevel (H.aux e) (H.q e) S}

/-- Common lift tests and the one-place matrix data on the positions of the
same family. Omitted positions can have zero old or added factors. -/
structure AddedPlace (X : M.Resolved) (L : H.Sources R K) (q : FinitePlace F) where
  positions : H.OrbitPositions R K
  blocks : positions.Blocks L X
  tests : Set A.T.space
  span : Submodule.span ℂ tests = ⊤
  lifts : ∀ f ∈ tests, ∃ T : H.Matched R K f, (∀ b i, (blocks.common T b i).Nonempty) ∧
    (∀ a, L.base.position (L.base.parameters a) ∉ Set.range positions.levi →
      Nonempty (RamifiedIntegral q (R.indexRow a).value) ∨ (T.base.indexFactor a).Represents none) ∧
    (∀ a, L.position (L.flagParameters a) ∉ Set.range positions.group →
      H.indexStable R K a = 0 ∨ (T.indexFactor a).Represents none)
  model : ∀ b, blocks.selection.geometry.OnePlace.{0,0,0,0,0} q b
  stable : ∀ b, (model b).StableRows

end CoefficientCase.IdentityAuxiliaries

namespace CoefficientSystem.Resolved.RawFamilies

variable {P : X.RawFamilies} {hl : UnipotentRawLiftsStatement.{0,0,0,0,0}}
    {hf : UnipotentFactorizationStatement.{0,0,0,0,0}}
    {hr : UnipotentRestrictionStatement.{0,0,0,0,0,0}}

namespace IdentityFamily

variable (D : P.IdentityFamily hl hf hr S) (hi : UnipotentInductionStatement.{0,0,0,0})
    (hm : ∀ {B}, B ∈ X.cases → B.C.proper.Matches)

include hm in
theorem allMatching (c : X.AtIdentity S A p) (q : FinitePlace F) (hc : D.Ready c q) :
    (D.level hi c q hc).AllMatching := by
  let I := D.interval c q hc.1 hc.2.1 hc.2.2
  exact ⟨hm I.full.member,fun i => hm (I.sub i).member⟩

/-- The one-place comparison is only required at the current setting and
its direct auxiliaries, with the cofinite domain depending on the setting. -/
def AddedPlaces : Prop :=
  ∀ {B a} (c : X.AtIdentity S B a), ∀ᶠ q in cofinite, ∀ (hc : D.Ready c q)
    (kc : ∀ e, D.Ready (D.down hi c e) q), Nonempty (AddedPlace X (D.sources hi c q hc kc) q)

include hm in
theorem classes_of_addedPlaces (h : D.AddedPlaces hi) : D.HasClasses hi := by
  intro B a c
  filter_upwards [h c] with q hq
  intro hc kc
  obtain ⟨Y⟩ := hq hc kc
  have ht := D.testLaws hi c q hc kc transferRows (hm c.member)
  exact ⟨Y.blocks.selection.geometry,
    Y.blocks.columns q ht (D.allMatching hi hm c q hc) Y.tests Y.span Y.lifts,
    fun b => ⟨(Y.stable b).classes⟩⟩

end IdentityFamily

variable {U : M.CentralActions} (J : ∀ {B} (hb : B ∈ X.cases), X.CaseInputs U hb)
    (E : ∀ {B}, B ∈ X.cases → (∃ q : FinitePlace F, Sum.inr q ∈ B.V) →
      X.FiniteExpansions.{0,0,0,0,s,z} B)

/-- Comparison at all original levels of a simultaneous solution. The
finite-place trace data and the added-place geometry have separate domains. -/
theorem ArchimedeanIntervals.compare_of_addedPlaces
    (hc : ConjugacyMeasureStatement.{0})
    (hm : UnipotentInducedMeasureStatement.{0,0,0,0,0})
    (hint : UnipotentInterpolationStatement.{0,0,0})
    (I : P.ArchimedeanIntervals hl hr)
    (h : (I.family (shiftRealization (fun hb => (J hb).shifts) E)).AddedPlaces unipotentInduction)
    (hs : M.Inputs) :
    (∃! b, M.IsSolution b) ∧ ∀ b, M.IsSolution b → ∀ i : ↥M.settings,
      (M.families i (b i)).UnipotentComparison ∧ (M.families i (b i)).EllipticComparison := by
  let D := I.family (shiftRealization (fun hb => (J hb).shifts) E)
  have hD : D.HasClasses unipotentInduction :=
    D.classes_of_addedPlaces unipotentInduction (fun hb => (J hb).transfer) h
  exact I.simultaneous_of_shifts (fun hb => (J hb).shifts) E hc hm hint hD hs

end CoefficientSystem.Resolved.RawFamilies
end Langlands.Stabilization.Geometric
