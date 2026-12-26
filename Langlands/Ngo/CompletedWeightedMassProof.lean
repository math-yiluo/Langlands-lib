import Langlands.Ngo.CompletedWeightedMass
import Langlands.Ngo.CompletedLieMassProof
import Langlands.Ngo.Counting.OrbitClassChangeProof
import Langlands.Ngo.Counting.CompletedOrbitClassProof
import Langlands.AlgebraicGeometry.SmoothPointedGeometricConnectedness
import Langlands.GroupScheme.Dilatation.StructureReduction

/-! # The completed mass formula with the inverse dual weight -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory Topology MulAction
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open Langlands.GroupScheme.GaloisPointComparison Langlands.GroupScheme.GaloisCocycle
open Langlands.GroupScheme.ActionStabilizer Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo
open Nonstandard Nonstandard.ReductiveLieOrbit Endoscopy.LocalDuality
open Counting TwistedCoset GroupoidCardinality Endoscopy.StableOrbit
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion BaseChange.Unitary
open GroupTheory

open Endoscopy.Weighted Endoscopy.TwistedConjugacy
universe u v

attribute [local instance] fieldL algebraL galoisL closedL topL ringL t2L RelativeVector.affine

namespace CompletedWeightedMass

private theorem atProof {α : Prop} {P : α → Prop} (h : ∃ a, P a) (a : α) : P a :=
  h.choose_spec

private theorem pointed {F : Type u} [Field F] (H : GroupScheme (Spec (.of F)))
    [Smooth H.X.hom] [ConnectedSpace H.X.left] : GeometricallyConnected H.X.hom :=
  Langlands.AlgebraicGeometry.geometricallyConnected_of_smooth_connected_section H.X.hom
    η[H.X].left (Over.w η[H.X])

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] {J : CommGroupScheme (Spec (.of k))}

private theorem modelConnected (hJ : IsTorus J.toGrp) (𝓙 : IntegralModel ↥𝒪[k] k J.toGrp)
    [Smooth 𝓙.group.X.hom] [ConnectedSpace (integralSpecialFibre k 𝓙.group).X.left] :
    GeometricallyConnected 𝓙.group.X.hom := by
  have := hJ.isConnectedReductive_of_fieldSplitting.smooth
  have := hJ.isConnectedReductive_of_fieldSplitting.connectedSpace
  have : Smooth (integralSpecialFibre k 𝓙.group).X.hom := by
    change Smooth (Limits.pullback.snd 𝓙.group.X.hom (IntegralModel.residueBaseMap ↥𝒪[k]))
    infer_instance
  exact 𝓙.hasGeometricallyConnectedFibres_of_generic_special (pointed J.toGrp)
    (pointed (integralSpecialFibre k 𝓙.group))

local notation "S" => SeparableClosure k
local notation "Y" => torusAction k (SeparableClosure k) J

set_option maxHeartbeats 900000 in
private theorem weights {K : Type u} [Field K] [Algebra k K]
    (r : TorusH1 k K J ≃* TorusH1 k S J)
    {P : Type v} [CommGroup P] (s : P ≃* P)
    (b : TorusH1 k S J ≃* CommGroup.torsion (TwistCoinvariants s))
    (C : TwistCoinvariants s ≃* Multiplicative (Y).Coinvariants)
    (hd : IsTwistCharacterComparison k S J s b C) :
    (∀ χ, ∃ ξ, IsTransportedParameter k K J r χ ξ) ∧
    ∀ χ ξ, IsTransportedParameter k K J r χ ξ →
      ∀ z a, ((r.trans b) z).val = GroupTheory.twistClass s a →
        χ z = onCoinvariants Y ξ⁻¹ (C (GroupTheory.twistClass s a)) := by
  obtain ⟨d, hd₁, _, hw⟩ := hd.1.exists
  have he (ξ : fixedDual Y) (z : TorusH1 k K J) :
      onCoinvariants Y ξ⁻¹ (C (b (r z)).val) = torsionRestriction Y ξ (d (r z)) := by
    have eq := DFunLike.congr_fun (hw ξ) (b (r z))
    change onCoinvariants Y ξ⁻¹ (C (b (r z)).val) = torsionRestriction Y ξ (d (b.symm (b (r z)))) at eq
    rw [b.symm_apply_apply] at eq
    exact eq
  constructor
  · intro χ
    obtain ⟨ξ, hξ⟩ := hd.2 (χ.comp r.symm.toMonoidHom)
    refine ⟨ξ, fun z v => ?_⟩
    have eq := DFunLike.congr_fun hξ (b (r z))
    change onCoinvariants Y ξ⁻¹ (C (b (r z)).val) = χ (r.symm (b.symm (b (r z)))) at eq
    rw [he, b.symm_apply_apply, r.symm_apply_apply] at eq
    rw [← eq]
    exact hd₁ ξ (r z) v
  · intro χ ξ hξ z a ha
    rw [← ha, MulEquiv.trans_apply, he]
    exact ((hd₁ ξ (r z) (χ z)).2 ((hξ z _).1 rfl)).symm

private theorem transfer {K L : Type u} [Field K] [Field L] [Algebra k K] [Algebra k L]
    (e : K ≃ₐ[k] SeparableClosure k) {ρ : Gal(L/k)} {P : Type v} [CommGroup P]
    {s : P ≃* P} {φ : rationalPoints (baseChanged k L J.toGrp) →* P}
    {b : TorusH1 k S J ≃* CommGroup.torsion (TwistCoinvariants s)}
    {C : TwistCoinvariants s ≃* Multiplicative (Y).Coinvariants}
    (ht : AgreesOnTransporters k S L ρ J s φ b)
    (hd : IsTwistCharacterComparison k S J s b C) :
    ∃ r : TorusH1 k K J ≃* TorusH1 k S J,
      CarriesOrbitCocycles e J r ∧
      (∀ χ, ∃ ξ, IsTransportedParameter k K J r χ ξ) ∧
      AgreesOnTransporters k K L ρ J s φ (r.trans b) ∧
      ∀ χ ξ, IsTransportedParameter k K J r χ ξ →
        ∀ z a, ((r.trans b) z).val = GroupTheory.twistClass s a →
          χ z = (((onCoinvariants Y ξ⁻¹).comp C.toMonoidHom).comp (GroupTheory.twistClass s)) a := by
  obtain ⟨r, ⟨hr, hr'⟩, _⟩ := orbitClassChange.{u,v} k K S e J
  have hw := weights r s b C hd
  exact ⟨r, hr, hw.1, hr' L ρ P s φ b ht, hw.2⟩

end CompletedWeightedMass

set_option maxHeartbeats 230000 in
theorem completedWeightedMass : CompletedWeightedMassStatement.{u,v} := by
  intro k _ _ _ _ Fr hFr L ρ
  have mass := completedLieMass.{u,v} k Fr hFr
  let hρ := mass.choose
  have hm := mass.choose_spec
  refine ⟨hρ, ?_⟩
  intro J _ _ hJ d 𝓙 _ _ _ _ H σ U y c s Y
  have : GeometricallyConnected 𝓙.group.X.hom := CompletedWeightedMass.modelConnected hJ 𝓙
  have hs : 𝓙.IsSmooth := inferInstanceAs (Smooth 𝓙.group.X.hom)
  have hb := (CompletedWeightedMass.atProof (completedOrbitClass k Fr hFr) hρ J hJ 𝓙 hs).choose_spec
  let b : TorusH1 k (SeparableClosure k) J ≃* CommGroup.torsion (TwistCoinvariants s) := by
    with_reducible_and_instances exact hb.choose
  let C : TwistCoinvariants s ≃* Multiplicative Y.Coinvariants := by
    with_reducible_and_instances exact hb.choose_spec.choose
  have hd := hb.choose_spec.choose_spec.2.2.1
  have ht := hb.choose_spec.choose_spec.2.2.2
  refine ⟨by with_reducible_and_instances exact C, ?_⟩
  intro e
  have hchange := CompletedWeightedMass.transfer e ht hd
  let r := hchange.choose
  have htrans := hchange.choose_spec.2.2.1
  have hw := hchange.choose_spec.2.2.2
  refine ⟨r, by with_reducible_and_instances exact hchange.choose_spec.1,
    by with_reducible_and_instances exact hchange.choose_spec.2.1, ?_⟩
  intro V hV htest M act τ hτ finite D hD ha
  have hm' := hm J hJ d 𝓙
  have hm'' := hm' V hV htest
  have hfin := @hm'' M (by with_reducible_and_instances exact act) τ
    (by with_reducible_and_instances exact hτ) (by with_reducible_and_instances exact finite)
    (by with_reducible_and_instances exact D) (by with_reducible_and_instances exact hD)
    (by with_reducible_and_instances exact ha)
  refine ⟨by with_reducible_and_instances exact hfin.choose, ?_⟩
  let : TopologicalSpace (rationalPoints J.toGrp) := rationalPointTopology k J.X
  let : MeasurableSpace (rationalPoints J.toGrp) := borel _
  intro dt _ vol
  have hcount := hfin.choose_spec dt
  refine ⟨by with_reducible_and_instances exact hcount.1, ?_⟩
  intro χ ξ hξ f ω
  have hw' := hcount.2 (by with_reducible_and_instances exact r.trans b)
    (by with_reducible_and_instances exact htrans) χ (by with_reducible_and_instances exact ω)
    (by with_reducible_and_instances exact fun a => congrArg f (Counting.twistClass_apply s a))
    (by with_reducible_and_instances exact hw χ ξ hξ)
  with_reducible_and_instances exact hw'

end Langlands.Ngo
