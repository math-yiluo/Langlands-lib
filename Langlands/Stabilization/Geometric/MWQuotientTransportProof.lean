import Langlands.Stabilization.Geometric.MWQuotientTransport
import Langlands.Endoscopy.Weighted.QuotientUnitTransport
import Langlands.AlgebraicGeometry.PointTopology.RepresentedSubgroup

/-! # Transporting the Haar and Weil measures of weighted rows -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory TopologicalSpace
open scoped CategoryTheory.MonObj Classical ENNReal
open Langlands.Global Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.QuotientIntegration Langlands.Endoscopy.Weighted

namespace Langlands.Stabilization

open Descent.GeometricCoefficients.Input Langlands.Stabilization.Geometric Geometric.WeightedOrbital

namespace QuotientTransport

private theorem fromHaar {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (e : G ≃ₜ* G) {dg : Measure G} (hdg : MeasurePreserving e dg dg)
    (K L : Set G) (ho : IsOpen L) (hK : e ⁻¹' L = K)
    (R S : Row G) (c : ℝ≥0∞) (hR : R.WeilNormalized dg K c) (hS : S.WeilNormalized dg L c)
    (he : ∀ x, e x ∈ S.H ↔ x ∈ R.H) (hp : S.element = e R.element) (hd : S.disc = R.disc)
    (hw : ∀ x, S.weight (S.proj (e x)) = R.weight (R.proj x)) :
    Nonempty (R.Transport S e.toMulEquiv) := by
  let : MeasurableSpace (LeftQuotient R.H) := R.measurable
  let : MeasurableSpace (LeftQuotient S.H) := S.measurable
  obtain ⟨-, br, dh, hh, rh, um, hr⟩ := hR
  obtain ⟨hs, bs, dt, ht, rt, un, hs'⟩ := hS
  let E := subgroupContinuousMulEquiv e R.H S.H he
  let Q := unitQuotientEquiv e he
  have : LocallyCompactSpace S.H := hs.locallyCompactSpace
  have : SecondCountableTopology S.H := Topology.IsInducing.subtypeVal.secondCountableTopology
  have hdht : dh.map E = dt := by
    refine map_haar_of_unit_mul E dh dt _ (ho.preimage continuous_subtype_val).measurableSet c ?_ un
    rw [← hK] at um
    exact um
  have h := isCompatible_map_equiv e R.H S.H E (fun _ => rfl) Q (fun _ => rfl) dg dh R.measure hr
  simp only [hdg.map_eq, hdht] at h
  refine ⟨hp, hd, Q.toMeasurableEquiv, fun _ => rfl, ⟨Q.continuous.measurable, h.unique hs hs'⟩, ?_⟩
  exact fun q => Quotient.inductionOn q hw

variable {F : Type} [Field F] [NumberField F] {v : FinitePlace F}

private theorem continuousPoint (U : Units v) (m : rationalPoints U.D.adj) :
    letI := U.pointTopology
    Continuous (U.D.hp.innerAction.act m) := by
  have := U.D.hp.isConnectedReductive.isAffineHom
  have := isAffine_of_isAffineHom U.G.X.hom
  let t := Over.mkIdTerminal (X := Spec (CommRingCat.of (AtPlace F (.inr v))))
  let a := U.D.hp.innerAction
  let b : U.G.X ⟶ U.G.X := a.act (t.from U.G.X ≫ m) (𝟙 U.G.X)
  have h : (fun x : rationalPoints U.G => x ≫ b) = a.act m := by
    funext x
    change x ≫ a.act _ (𝟙 U.G.X) = _
    rw [a.naturality, Category.comp_id, ← Category.assoc,
      t.hom_ext (x ≫ t.from U.G.X) (𝟙 _), Category.id_comp]
  rw [← h]
  exact continuous_rationalPointMap _ b

private theorem lc (U : Units v) :
    letI := U.pointTopology
    LocallyCompactSpace (rationalPoints U.G) := by
  have := U.D.hp.isConnectedReductive.isAffineHom
  have := isAffine_of_isAffineHom U.G.X.hom
  have := U.D.hp.isConnectedReductive.smooth
  let : ValuativeRel (AtPlace F (.inr v)) := FiniteCompletion.valuativeRel v
  have : IsNonarchimedeanLocalField (AtPlace F (.inr v)) :=
    FiniteCompletion.isNonarchimedeanLocalField v
  exact rationalPoint_locallyCompactSpace (AtPlace F (.inr v)) U.G

private theorem preserves (haar : HarmonicAnalysis.AdjointInnerHaarStatement.{0}) (U : Units v) :
    letI := U.D.measurable
    MeasurePreserving U.act U.D.dg U.D.dg := by
  let := U.pointTopology
  let := U.D.measurable
  have := U.D.borel
  have := U.D.haar
  let : ValuativeRel (AtPlace F (.inr v)) := FiniteCompletion.valuativeRel v
  have : IsNonarchimedeanLocalField (AtPlace F (.inr v)) :=
    FiniteCompletion.isNonarchimedeanLocalField v
  exact ⟨(continuousPoint U U.m).measurable, haar _ U.G U.D.adj U.D.p U.D.hp U.D.dg U.m⟩

end QuotientTransport

open QuotientTransport in
theorem mwQuotientTransport : MWQuotientTransportStatement := by
  intro haar F _ _ V W U dg
  let top (v : ↥(added V W)) := (U v).pointTopology
  let ms (v : ↥(added V W)) := (U v).D.measurable
  have tg (v : ↥(added V W)) := (U v).pointGroup
  have sc (v : ↥(added V W)) := (U v).pointCountable
  have bs (v : ↥(added V W)) : BorelSpace (rationalPoints (U v).G) := (U v).D.borel
  have cl (v : ↥(added V W)) := lc (U v)
  have ha (v : ↥(added V W)) : (U v).D.dg.IsHaarMeasure := (U v).D.haar
  have sf (v : ↥(added V W)) : SigmaFinite (U v).D.dg := inferInstance
  have h : MeasurePreserving (tupleAction U) dg dg :=
    measurePreserving_pi (fun v => (U v).D.dg) (fun v => (U v).D.dg)
      (f := fun v => (U v).act) fun v => preserves haar (U v)
  refine ⟨h, ?_⟩
  intro hU R S c hr hs he hp hd hw
  let e : PointTuple U ≃ₜ* PointTuple U :=
    { tupleAction U with
      continuous_toFun := continuous_pi fun v =>
        (continuousPoint (U v) (U v).m).comp (continuous_apply v)
      continuous_invFun := continuous_pi fun v =>
        (continuousPoint (U v) (U v).m⁻¹).comp (continuous_apply v) }
  refine fromHaar e h _ _ ?_ ?_ R S c hr hs he hp hd hw
  · simpa only [Set.pi, Set.mem_univ, forall_const, SetLike.mem_coe] using
      isOpen_set_pi (s := fun v => ((U v).K' : Set (rationalPoints (U v).G))) Set.finite_univ
        (fun v _ => (hU v).2)
  · ext x
    apply forall_congr'
    intro v
    change (U v).act (x v) ∈ ((U v).K' : Set _) ↔ x v ∈ ((U v).K : Set _)
    rw [← (hU v).1]
    constructor
    · rintro ⟨y, hy, ey⟩
      exact ((U v).D.hp.innerAction.pointAut _ (U v).m).injective ey ▸ hy
    · exact fun hx => ⟨_, hx, rfl⟩

end Langlands.Stabilization
