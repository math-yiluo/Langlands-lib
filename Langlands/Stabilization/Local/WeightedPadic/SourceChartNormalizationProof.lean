import Langlands.Stabilization.Local.WeightedPadic.SourceChartNormalization
import Langlands.Endoscopy.Weighted.RaoTerminalProof
import Langlands.GroupScheme.Rational.ReductiveParabolicContraction
import Langlands.BruhatTits.Unipotent.CocharacterContraction
import Langlands.TraceFormula.Local.ConstantTerm.IwasawaProof

/-! # Transporting source measures to a new parabolic chart -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer TraceFormula.Local.ConstantTerm
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M N : SourceSpace F}

namespace SourceChartNormalization

private def PreservesAt (X N : SourceSpace F) (P : LeviCoordinates X.α N.α)
    (p : Regular N.α) (q : Regular X.α) : Prop :=
    ∃ e : neutralPoints (N.D.model p).i ≃ₜ* neutralPoints (X.D.model q).i,
      (∀ a, (e a).val = P.chart.i a.val) ∧
      MeasurePreserving e (N.D.neutral p).dh (X.D.neutral q).dh

/-- These two conditions depend only on the embeddings of the group and twisted space. -/
private def Compatible (X N : SourceSpace F) (P : LeviCoordinates X.α N.α) : Prop :=
  N.D.ω = X.D.ω.comp P.chart.i.toMonoidHom ∧
  ∀ p : P.regular, PreservesAt X N P p.val (P.ambient p)

private theorem same (L : SourceLevi X M) (P : LeviCoordinates X.α M.α)
    (hi : P.levi ≫ P.incl = L.L.levi ≫ L.L.incl) (hj : P.chart.j = L.L.chart.j) :
    Compatible X M P := by
  have eq : ∀ m, P.chart.i m = L.L.chart.i m := fun m => by rw [P.points, hi, L.L.points]
  constructor
  · rw [L.measures.character]
    exact MonoidHom.ext fun m => congrArg X.D.ω (eq m).symm
  intro p
  have hp : p.val ∈ L.L.regular := by
    change Nonempty (RegularModel X.α (L.L.chart.j p.val.val))
    rw [← hj]
    exact p.property
  have ha : P.ambient p = L.L.ambient ⟨p.val, hp⟩ :=
    Subtype.ext (congrFun hj p.val.val)
  rw [ha]
  obtain ⟨e, he, hμ⟩ := L.measures.common ⟨p.val, hp⟩
  exact ⟨e, fun a => (he a).trans (eq a.val).symm, hμ⟩

private theorem nested (L : SourceLevi X M) (Q : SourceLevi M N)
    (P : LeviCoordinates X.α N.α) (h : L.L.Nested Q.L P) : Compatible X N P := by
  have eq (n) : P.chart.i n = L.L.chart.i (Q.L.chart.i n) := by
    rw [P.points, h.inclusion, L.L.points, Q.L.points]
    simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
  constructor
  · rw [Q.measures.character, L.measures.character]
    exact MonoidHom.ext fun n => congrArg X.D.ω (eq n).symm
  intro p
  rw [← h.ambient p]
  obtain ⟨e, he, hμ⟩ := Q.measures.common ⟨p.val, h.regular p⟩
  obtain ⟨f, hf, hν⟩ := L.measures.common ⟨_, h.upper p⟩
  refine ⟨e.trans f, ?_, hν.comp hμ⟩
  intro a
  exact (hf (e a)).trans ((congrArg L.L.chart.i (he a)).trans (eq a.val).symm)

open GroupScheme.Dynamic BruhatTits.DynamicUnipotentContainment in
private theorem trivialOnRadical (X N : SourceSpace F) (P : LeviCoordinates X.α N.α) :
    P.chart.U ≤ X.D.ω.ker := by
  obtain ⟨ψ, _, _, hp⟩ := P.exists_invariantCocharacter
  let χ := ψ ≫ P.levi ≫ P.incl
  have h := range_comp_radical_eq_unipotent_of_reductive P.reductive χ P.incl hp
    P.radical P.unipotent.1
  have hu : P.chart.U = unipotentPoints χ := P.range.trans
    (congrArg (fun H : SubgroupFunctor X.G => H.carrier (Over.mk (𝟙 _))) h)
  rw [hu]
  intro a ha
  obtain ⟨t, ht⟩ := exists_unit_tendsto_pow_zero (F := F)
  have hlim := (tendsto_cocharPoint_pow_conj χ t ht ⟨a, ha⟩).comp
    (tendsto_id.prodMk (tendsto_const_nhds (x := (⟨a, ha⟩ : unipotentPoints χ))))
  have hc : Tendsto (fun _ : ℕ => (X.D.ω a : ℂ)) atTop (𝓝 (X.D.ω 1 : ℂ)) := by
    refine ((X.D.continuous.tendsto 1).comp hlim).congr fun n => ?_
    change (X.D.ω (cocharPoint χ t ^ n * a * (cocharPoint χ t ^ n)⁻¹) : ℂ) = _
    rw [map_mul, map_mul, map_inv, mul_comm _ (X.D.ω a), mul_inv_cancel_right]
  rw [map_one] at hc
  exact Units.ext (tendsto_nhds_unique tendsto_const_nhds hc)

/-- Move the origin back to the identity after undoing its adjoint action on the radical. -/
private theorem closedProduct (X N : SourceSpace F) (P : LeviCoordinates X.α N.α) :
    IsClosedEmbedding (fun q : rationalPoints N.G × P.chart.U => P.chart.i q.1 * q.2.val) := by
  let e := (Homeomorph.refl (rationalPoints N.G)).prodCongr (P.chart.adU 1).symm.toHomeomorph
  let f := Homeomorph.mulRight (P.chart.j 1)⁻¹
  let g := fun q : rationalPoints N.G × P.chart.U =>
    (rationalTwist X.α).right (P.chart.j q.1) q.2.val
  have h : (fun q : rationalPoints N.G × P.chart.U => P.chart.i q.1 * q.2.val) =
      f ∘ g ∘ e := by
    funext ⟨m, a⟩
    change P.chart.i m * a.val = (rationalTwist X.α).right (P.chart.j m)
      ((P.chart.adU 1).symm a).val * (P.chart.j 1)⁻¹
    have hm := P.chart.left m 1
    change P.chart.j (m * 1) = _ at hm
    rw [mul_one] at hm
    rw [hm, (rationalTwist X.α).commute, (rationalTwist X.α).right_eq_left_ad,
      ← P.chart.restrict, ContinuousMulEquiv.apply_symm_apply]
    change P.chart.i m * a.val = P.chart.i m * (a.val * P.chart.j 1) * (P.chart.j 1)⁻¹
    rw [← mul_assoc, mul_inv_cancel_right]
  rw [h]
  exact f.isClosedEmbedding.comp (P.chart.product.comp e.isClosedEmbedding)

/-- Keep the original radical measure, moving the scalar between Haar measures to `K`. -/
private theorem iwasawaFixedRadical (X N : SourceSpace F) (P : LeviCoordinates X.α N.α)
    (K : Subgroup (rationalPoints X.G)) (hc : IsCompact (K : Set (rationalPoints X.G)))
    (hf : ∀ g, ∃ (n : rationalPoints N.G) (u : P.chart.U) (k : K),
      g = P.chart.i n * u.val * k.val) :
    ∃ dk : Measure K, dk.IsHaarMeasure ∧ X.D.dg = (N.D.dg.prod (P.chart.du.prod dk)).map
      (fun q : rationalPoints N.G × (P.chart.U × K) => P.chart.i q.1 * (q.2.1.val * q.2.2.val)) := by
  let C : IwasawaChart (rationalPoints X.G) (rationalPoints N.G) := {
    i := P.chart.i
    U := P.chart.U
    K := K
    closed := P.chart.closed
    compact := hc
    normal := fun n a ha => P.chart.levi_conj_mem n ⟨a, ha⟩
    levi := closedProduct X N P
    factor := by
      intro g
      obtain ⟨n, a, k, h⟩ := hf g
      exact ⟨n, a, a.property, k, k.property, h⟩ }
  obtain ⟨ν, ⟨du, hdu, dk, hdk, rfl⟩, hf'⟩ := C.exists_productHaar X.D.dg N.D.dg
  let : LocallyCompactSpace C.U := P.chart.closed.locallyCompactSpace
  let : SecondCountableTopology C.U := IsEmbedding.subtypeVal.secondCountableTopology
  let : CompactSpace C.K := isCompact_iff_compactSpace.mp hc
  let c := Measure.haarScalarFactor du P.chart.du
  have hpos : 0 < c := Measure.haarScalarFactor_pos_of_isHaarMeasure du P.chart.du
  have hdu' : du = c • P.chart.du := Measure.isMulLeftInvariant_eq_smul du P.chart.du
  refine ⟨c • dk, Measure.IsHaarMeasure.nnreal_smul dk hpos.ne', ?_⟩
  have he : du.prod dk = P.chart.du.prod (c • dk) := by
    rw [hdu', Measure.prod_smul_left, Measure.prod_smul_right]
  rw [hf', he]
  congr 1
  funext q
  exact mul_assoc _ _ _

private theorem normalize (X N : SourceSpace F) (P : LeviCoordinates X.α N.α)
    (h : Compatible X N P) : CanNormalizeChart X N P := by
  intro K hc hf
  obtain ⟨dk, hdk, hw⟩ := iwasawaFixedRadical X N P K hc hf
  let R : LeviCoordinates X.α N.α := { P with
    chart := { P.chart with K := K, compact := hc, dk := dk, haarK := hdk } }
  have hr : SourceRestriction R X.D N.D :=
    ⟨hw, h.1, trivialOnRadical X N P, h.2⟩
  refine ⟨⟨R, hr⟩, Iso.refl P.P, ?_, rfl, rfl, rfl, rfl⟩
  exact Category.id_comp P.incl

end SourceChartNormalization

open SourceChartNormalization in
/-- Normalize the chosen compact factor for unchanged and composite embeddings. -/
theorem sourceChartNormalization : SourceChartNormalizationStatement.{u} := by
  intro F _ _ _ _ _ X M L
  exact ⟨fun P hi hj => normalize X M P (same L P hi hj),
    fun {N} Q P h => normalize X N P (nested L Q P h)⟩

end Langlands.Stabilization.Local.WeightedPadic
