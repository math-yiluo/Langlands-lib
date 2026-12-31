import Langlands.Stabilization.Local.WeightedPadic.FiniteChartTransport
import Langlands.Stabilization.Local.WeightedPadic.SchemeParabolic
import Langlands.Stabilization.Local.WeightedPadic.SemistandardCompactProof
import Langlands.Stabilization.Local.WeightedPadic.EllipticLeviProof
import Langlands.GroupScheme.Rational.ParabolicAmbientTransport
import Langlands.GroupScheme.Rational.ParabolicLeviTorusConjugation
import Langlands.GroupScheme.Rational.MaximalSplitTorusConjugacyProof
import Langlands.GroupScheme.Rational.RootKernelIdentityWeights
import Langlands.Endoscopy.SimultaneousTransfer.StableCovariance

/-! # Moving a measured inducing chart into semistandard position -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic.Generation
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer TraceFormula.Local.ConstantTerm
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} {C D E : Chart X}
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ X.G}

local notation "G₀" => rationalPoints X.G
local notation "α₀" => rationalPoints.mapEquiv X.α

namespace ChartMove

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem tangent_id {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom] :
    Lie.targetMapLinear (𝟙 H) F = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Additive.toMul.injective
  apply Subtype.ext
  exact Category.comp_id _

/-- The Levi identification also identifies the two tangent spaces. -/
theorem dimension (a : ChartMove C D) : Lie.dimension D.N.G = Lie.dimension C.N.G := by
  let e : Additive (lieKernel D.N.G F) ≃ₗ[F] Additive (lieKernel C.N.G F) :=
    LinearEquiv.ofLinearMap (Lie.targetMapLinear a.e.hom F) (Lie.targetMapLinear a.e.inv F)
    (by rw [← Lie.targetMapLinear_comp, Iso.inv_hom_id, tangent_id])
    (by rw [← Lie.targetMapLinear_comp, Iso.hom_inv_id, tangent_id])
  exact e.finrank_eq

set_option maxHeartbeats 800000 in
/-- Compose a change of Levi coordinates and origin with the global conjugation. -/
def after (a : ChartMove C D) (d : ChartMove D E) : ChartMove C E where
  e := d.e ≪≫ a.e
  g := a.g * d.g
  b := rationalPoints.map a.e.hom d.b * a.b
  levi m := by
    have h : rationalPoints.map (d.e ≪≫ a.e).hom m =
        rationalPoints.map a.e.hom (rationalPoints.map d.e.hom m) := by
      simp only [rationalPoints.map_apply, Iso.trans_hom, Grp.comp_hom_hom, Category.assoc]
    rw [h, a.levi, d.levi]; group
  radical u := by
    rw [show a.g * d.g * u * (a.g * d.g)⁻¹ = a.g * (d.g * u * d.g⁻¹) * a.g⁻¹ by group,
      a.radical, d.radical]
  origin := by
    have h : C.Q.L.chart.j (rationalPoints.map a.e.hom d.b * a.b) =
        C.Q.L.chart.i (rationalPoints.map a.e.hom d.b) * C.Q.L.chart.j a.b := C.Q.L.chart.left _ _
    have hd := d.origin
    rw [D.Q.L.origin] at hd
    rw [h, a.levi, a.origin, map_mul]
    calc
      _ = a.g * (D.Q.L.chart.i d.b * D.Q.L.z) * (α₀ a.g)⁻¹ := by group
      _ = _ := by rw [hd]; group
  twist := by
    rw [Iso.trans_hom, ← Category.assoc, d.twist, Category.assoc]
    change d.e.hom ≫ (D.N.α.hom ≫ (D.N.G.innerIso d.b).hom) ≫ a.e.hom =
      (d.e.hom ≫ a.e.hom) ≫ C.N.α.hom ≫ (C.N.G.innerIso _).hom
    rw [Category.assoc D.N.α.hom, innerIso_hom_comp, ← Category.assoc D.N.α.hom,
      a.twist, innerIso_mul_hom]
    simp only [adjointAt, Iso.trans_hom, Category.assoc, rationalPoints.map_apply]

end ChartMove

namespace Chart

abbrev incl (C : Chart X) := C.Q.L.levi ≫ C.Q.L.incl

def Positioned (i : T.toGrp ⟶ X.G) (C : Chart X) : Prop := ∃ f : T.toGrp ⟶ C.N.G, f ≫ C.incl = i

private theorem movedPoint (C : Chart X) (g : G₀) (m : rationalPoints C.N.G) :
    rationalPoints.map (C.incl ≫ (X.G.innerIso g).inv) m =
      g⁻¹ * C.Q.L.chart.i m * g := by
  rw [← innerIso_inv_hom, C.Q.L.points]
  simp only [rationalPoints.map_apply, Grp.comp_hom_hom, ← Category.assoc, incl]
  rw [comp_innerIso_hom, constantPoint_self, inv_inv]

private theorem move_square {M : GroupScheme (Spec (CommRingCat.of F))} (f : M ⟶ X.G)
    (β : M ≅ M) (g z : G₀) (h : β.hom ≫ f = f ≫ (adjointAt X.α z).hom) :
    β.hom ≫ f ≫ (X.G.innerIso g).inv = (f ≫ (X.G.innerIso g).inv) ≫
      (adjointAt X.α ((rationalTwist X.α).conj g z)).hom := by
  apply (cancel_mono (X.G.innerIso g).hom).mp
  simp only [Category.assoc, adjointAt_conj, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id, h]

private def moved (C : Chart X) (g : G₀) :
    SchemeParabolic X C.N (C.incl ≫ (X.G.innerIso g).inv) ((rationalTwist X.α).conj g C.Q.L.z) where
  P := C.Q.L.P
  U := C.Q.L.U
  incl := C.Q.L.incl ≫ (X.G.innerIso g).inv
  levi := C.Q.L.levi
  radical := C.Q.L.radical
  parabolic := C.Q.L.parabolic.comp_iso (X.G.innerIso g).symm
  rational := C.Q.L.rational
  unipotent := C.Q.L.unipotent
  decomposition := C.Q.L.decomposition
  inclusion := (Category.assoc _ _ _).symm
  twist := move_square _ _ _ _ C.Q.L.twist
  action := C.Q.L.action
  square m := by
    have h : rationalPoints.map (C.incl ≫ (X.G.innerIso g).inv) m *
        (rationalTwist X.α).conj g C.Q.L.z = (rationalTwist X.α).conj g (C.Q.L.chart.j m) := by
      rw [C.movedPoint, C.Q.L.origin]
      change g⁻¹ * C.Q.L.chart.i m * g * (g⁻¹ * C.Q.L.z * α₀ g) =
        g⁻¹ * (C.Q.L.chart.i m * C.Q.L.z) * α₀ g
      group
    rw [h, ← Category.assoc C.Q.L.radical]
    exact move_square _ _ _ _ (C.Q.L.square m)

private theorem movedRadical (C : Chart X) (g u : G₀) :
    g * u * g⁻¹ ∈ C.Q.L.chart.U ↔ u ∈ (C.moved g).points := by
  have he (v : rationalPoints C.Q.L.U) :
      rationalPoints.map ((C.moved g).radical ≫ (C.moved g).incl) v =
        g⁻¹ * rationalPoints.map (C.Q.L.radical ≫ C.Q.L.incl) v * g := by
    change rationalPoints.map (C.Q.L.radical ≫ C.Q.L.incl ≫ (X.G.innerIso g).inv) v = _
    rw [← innerIso_inv_hom]
    simp only [rationalPoints.map_apply, Grp.comp_hom_hom, ← Category.assoc]
    rw [comp_innerIso_hom, constantPoint_self, inv_inv]
  rw [C.Q.L.range]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v, ?_⟩
    rw [he, hv]; group
  · rintro ⟨v, hv⟩
    refine ⟨v, ?_⟩
    rw [← hv, he v]; group

open private SourceChartNormalization.closedProduct from
  Langlands.Stabilization.Local.WeightedPadic.SourceChartNormalizationProof
open private TraceCriterion.EllipticRealization.measured from
  Langlands.Stabilization.Local.WeightedPadic.EllipticLeviProof

private theorem normalize [CharZero F] (C : Chart X) (P : LeviCoordinates X.α C.N.α)
    (hf : ∀ g, ∃ (n : rationalPoints C.N.G) (u : P.chart.U) (k : P.chart.K),
      g = P.chart.i n * u.val * k.val) :
    ∃ (L : LeviCoordinates X.α C.N.α) (Y : Source C.N.α),
      Y.Converges ∧ SourceRestriction L X.D Y ∧ L.levi ≫ L.incl = P.levi ≫ P.incl ∧
      L.z = P.z ∧ L.chart.U = P.chart.U := by
  let I : IwasawaChart G₀ (rationalPoints C.N.G) := {
    i := P.chart.i
    U := P.chart.U
    K := P.chart.K
    closed := P.chart.closed
    compact := P.chart.compact
    normal := fun n u hu => P.chart.levi_conj_mem n ⟨u, hu⟩
    levi := SourceChartNormalization.closedProduct X C.N P
    factor := by
      intro g
      obtain ⟨n, u, k, h⟩ := hf g
      exact ⟨n, u, u.property, k, k.property, h⟩ }
  obtain ⟨_, ⟨du, hdu, dk, hdk, rfl⟩, h⟩ := I.exists_productHaar X.D.dg Measure.haar
  let : LocallyCompactSpace P.chart.U := P.chart.closed.locallyCompactSpace
  let : SecondCountableTopology P.chart.U := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let L : LeviCoordinates X.α C.N.α := { P with
    chart := { P.chart with
      du := du
      dk := dk
      haarU := hdu
      haarK := hdk
      modulus := fun m => ParabolicChart.change_haar P.chart.du du
        (P.chart.adU m).continuous.measurable (P.chart.modulus m) } }
  have hiw : L.chart.Iwasawa X.D.dg Measure.haar := by
    unfold IwasawaChart.IsIwasawaMeasure IwasawaChart.iwasawaMap at h
    simp only [mul_assoc] at h
    exact h
  obtain ⟨Y, d, hY⟩ := TraceCriterion.EllipticRealization.measured X L hiw
  exact ⟨L, Y, d, hY, rfl, rfl, rfl⟩

private theorem admissible (C : Chart X) (g : G₀) (L : LeviCoordinates X.α C.N.α)
    (Y : Source C.N.α) (d : Y.Converges) (h : SourceRestriction L X.D Y)
    (hi : L.levi ≫ L.incl = C.incl ≫ (X.G.innerIso g).inv) :
    AdmissibleCharacter ({ G := C.N.G, α := C.N.α, D := Y, d := d } : SourceSpace F) := by
  have hw : Y.ω = C.N.D.ω := by
    rw [h.character, C.Q.measures.character]
    apply MonoidHom.ext
    intro m
    change X.D.ω (L.chart.i m) = X.D.ω (C.Q.L.chart.i m)
    rw [L.points, hi, C.movedPoint, map_mul, map_mul, map_inv, mul_comm (X.D.ω g)⁻¹,
      inv_mul_cancel_right]
  change (∀ m, ‖(Y.ω m : ℂ)‖ = 1) ∧ ∀ z ∈ Subgroup.center (rationalPoints C.N.G),
    rationalPoints.mapEquiv C.N.α z = z → Y.ω z = 1
  rw [hw]
  exact C.character

set_option maxHeartbeats 800000 in
/-- Rebuild compatible orbital measures on the conjugated chart. -/
theorem position [CharZero F] (C : Chart X) (hi : IsMaximalSplitTorus i) :
    ∃ D : Chart X, Positioned i D ∧ Nonempty (ChartMove C D) := by
  obtain ⟨S, j, hj, f, hf⟩ := ParabolicLeviTorus.exists_maximalSplitTorus_factor
    parabolicDynamic X.D.reductive C.Q.L.parabolic C.Q.L.rational
  obtain ⟨g, e, he⟩ := (maximalSplitTorusConjugacy F X.G X.D.reductive).1 T S i j hi hj
  obtain ⟨K, hK, -⟩ := semistandardCompact X.D.reductive i hi
  let P := (C.moved g).toCoordinates K hK.maximal.1 hK.maximal.2.1
  obtain ⟨L, Y, d, hY, hL, hz, hu⟩ := C.normalize P (hK.factor P)
  have hiL := hL.trans (C.moved g).inclusion
  let N : SourceSpace F := { G := C.N.G, α := C.N.α, D := Y, d := d }
  let D : Chart X := {
    N := N
    character := C.admissible g L Y d hY hiL
    Q := ⟨L, hY⟩
    space := C.space
    lattice := C.lattice
    full := C.full
    d := C.d }
  refine ⟨D, ⟨e.hom ≫ f, ?_⟩, ⟨⟨Iso.refl C.N.G, g, 1, ?_, ?_, ?_, ?_⟩⟩⟩
  · change (e.hom ≫ f) ≫ L.levi ≫ L.incl = i
    rw [hiL, ← Category.assoc, Category.assoc e.hom f, incl, hf, ← he,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · intro m
    change C.Q.L.chart.i (rationalPoints.map (𝟙 C.N.G) m) = g * L.chart.i m * g⁻¹
    rw [L.points, hiL, C.movedPoint, ← mul_assoc, mul_inv_cancel_left, mul_inv_cancel_right]
    simp [rationalPoints.map_apply]
  · intro u
    change g * u * g⁻¹ ∈ C.Q.L.chart.U ↔ u ∈ L.chart.U
    rw [hu]
    exact C.movedRadical g u
  · change C.Q.L.chart.j 1 = g * L.z * (α₀ g)⁻¹
    rw [C.Q.L.origin, map_one, one_mul, hz]
    change C.Q.L.z = g * (g⁻¹ * C.Q.L.z * α₀ g) * (α₀ g)⁻¹
    group
  · change C.N.α.hom ≫ 𝟙 C.N.G = 𝟙 C.N.G ≫ (adjointAt C.N.α 1).hom
    rw [adjointAt, Iso.trans_hom, innerIso_one_hom, Category.id_comp]

end Chart
end Langlands.Stabilization.Local.WeightedPadic.Generation
