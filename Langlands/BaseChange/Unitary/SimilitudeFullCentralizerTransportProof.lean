import Langlands.BaseChange.Unitary.SimilitudeFullCentralizerTransport

/-! # Product transport and scalar extension for full centralizers -/

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 2200
set_option quotPrecheck false

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField
open _root_.Algebra
open Langlands.ClassFieldTheory.Global
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.TraceFormula Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj Classical CompactlySupported ENNReal NumberField TensorProduct

namespace Langlands.BaseChange.Unitary

set_option maxHeartbeats 1800000

private def prodRight {P Q : Type} [Group P] [Group Q] [TopologicalSpace P] [TopologicalSpace Q]
    (A : Type) [Group A] [TopologicalSpace A] (e : P ≃ₜ* Q) : (A × P) ≃ₜ* (A × Q) where
  toFun := fun z => (z.1, e z.2)
  invFun := fun z => (z.1, e.symm z.2)
  left_inv z := by simp
  right_inv z := by simp
  map_mul' z w := by simp
  continuous_toFun := continuous_fst.prodMk (e.continuous.comp continuous_snd)
  continuous_invFun := continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)

private theorem prodRight_transport {P Q A R S : Type} [Group P] [Group Q] [Group A]
    [Group R] [Group S] [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace A]
    [TopologicalSpace R] [TopologicalSpace S] [MeasurableSpace P] [MeasurableSpace Q]
    [MeasurableSpace A] [MeasurableSpace R] [MeasurableSpace S]
    [BorelSpace P] [BorelSpace Q] [BorelSpace A] [BorelSpace R] [BorelSpace S]
    [SecondCountableTopology A]
    (E : (A × P) ≃ₜ* R) (E' : (A × Q) ≃ₜ* S) (e : P ≃ₜ* Q)
    (α : Measure A) (mu : Measure P) [SFinite mu] (nu : Measure Q) (he : Measure.map e mu = nu) :
    Measure.map (E.symm.trans ((prodRight A e).trans E')) (Measure.map E (α.prod mu)) =
      Measure.map E' (α.prod nu) := by
  let d := E.symm.trans ((prodRight A e).trans E')
  have hd : Measurable d := d.continuous.measurable
  have hE : Measurable E := E.continuous.measurable
  have hE' : Measurable E' := E'.continuous.measurable
  have hm : Measurable e := e.continuous.measurable
  have h : d ∘ E = E' ∘ Prod.map id e := by
    funext z
    change E' (prodRight A e (E.symm (E z))) = E' (Prod.map id e z)
    rw [ContinuousMulEquiv.symm_apply_apply]
    rfl
  have hprod := Measure.map_prod_map α mu measurable_id hm
  rw [Measure.map_id, he] at hprod
  rw [Measure.map_map hd hE, h, hprod, Measure.map_map hE' (measurable_id.prodMap hm)]

/-- The extended isomorphism transports the product measures and acts by
conjugation on points after arbitrary coefficient changes. -/
theorem similitudeFullCentralizerTransport : SimilitudeFullCentralizerTransport := by
  intro k _ _ G H _ _ _ _ T A X Y i i' j θ β l hc hj x y mu hmu nu ht E E' hE hE'
  obtain ⟨e, hm, _, he⟩ := ht
  let : SigmaCompactSpace (twistedCentralizer (MonoidHom.id X) x) :=
    (isClosed_twistedCentralizer (MonoidHom.id X) continuous_id x).sigmaCompactSpace
  let : SigmaFinite mu := SigmaFinite.of_isFiniteMeasureOnCompacts _
  let := positiveSecondCountableTopology k T PUnit (splitTorus.gmIso (Spec (CommRingCat.of k)))
  let d := E.symm.trans ((prodRight A e).trans E')
  refine ⟨d, prodRight_transport E E' e _ _ _ hm, ?_⟩
  intro S _ _ f m c h a
  obtain ⟨⟨r, z⟩, rfl⟩ := E.surjective a
  have hd : d (E (r,z)) = E' (r, e z) := by
    change E' (prodRight A e (E.symm (E (r,z)))) = _
    rw [ContinuousMulEquiv.symm_apply_apply]
    rfl
  have hcentral : Commute (m (positivePointMap k H T i' r)) c := by
    let t := GroupScheme.affinePointMap T.toGrp (CommAlgCat.ofHom f) r.val
    have hnat : m (positivePointMap k H T i' r) =
        GroupScheme.affinePointsTarget T.toGrp i' (CommAlgCat.of k S) t :=
      DFunLike.congr_fun (GroupScheme.affinePointsTarget_naturality T.toGrp i' (CommAlgCat.ofHom f)) r.val
    rw [hnat]
    exact commute_of_mem_center (hc _ t) c
  rw [hd, hE, hE', map_mul j, map_mul m, map_mul m, hj]
  dsimp only
  rw [← mul_assoc, hcentral.symm.inv_left.eq, mul_assoc, mul_assoc]
  have hz := he f c h z
  simp only [mul_assoc] at hz
  exact congrArg (m (positivePointMap k H T i' r) * ·) hz

end Langlands.BaseChange.Unitary
