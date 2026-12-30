import Langlands.Stabilization.Local.TwistedNormalization
import Langlands.Stabilization.Local.TwistedArthurProof
import Langlands.Endoscopy.SimultaneousTransfer.NestedLevi
import Langlands.Endoscopy.Weighted.LocalHeightWeightProof

/-! # Comparing both descriptions of the twisted regular weight -/

noncomputable section
namespace Langlands.Stabilization.Local.Twisted
open _root_.CategoryTheory GroupScheme Endoscopy Endoscopy.SimultaneousTransfer
open Endoscopy.Weighted Plancherel TraceFormula.Local MeasureTheory QuotientIntegration
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj NNReal
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe v
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F} {L : SourceLevi X M}

private theorem regular_equi (H : Geometry L) : H.Equi := by
  intro p
  let A := H.D.parabolic H.D.base
  let S := (X.D.model (H.ambient p)).toSemisimpleModel
  have h : SubgroupFunctor.range S.i ≤ SubgroupFunctor.range (A.levi ≫ A.incl) := by
    rw [S.represents.2]
    exact A.fixed_le_levi p.val.val (H.ambient p).property
  have hA : (SubgroupFunctor.range (A.levi ≫ A.incl)).IsRepresentedBy (A.levi ≫ A.incl) :=
    ⟨A.leviClosed.mono_overHom, rfl⟩
  refine ⟨identityComponentι S.Z ≫ hA.liftOfLE S.i h, ?_⟩
  rw [Category.assoc, hA.liftOfLE_comp]

private theorem preserves (A : LeviCoordinates X.α M.α) :
    SubgroupFunctor.range (A.incl ≫ (adjointAt X.α A.z).hom) =
      SubgroupFunctor.range A.incl := by
  have : IsIso (subgroupMultiplication A.levi A.radical) := A.decomposition
  have hs := A.square 1
  rw [A.origin, map_one, one_mul] at hs
  apply le_antisymm
  · intro T x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    rw [Grp.comp_hom_hom, ← Category.assoc]
    exact LeviCentralizerProof.mapsRange A.levi A.radical A.incl A.twist hs
      (SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩)
  · intro T x hx
    have h := LeviCentralizerProof.mapsRange A.levi A.radical A.incl (σM := M.α.symm)
      (σU := (A.action 1).symm) (τ := (adjointAt X.α A.z).symm)
      (LeviCentralizerProof.inv_square A.twist) (LeviCentralizerProof.inv_square hs) hx
    obtain ⟨y, hy⟩ := SubgroupFunctor.mem_range.mp h
    refine SubgroupFunctor.mem_range.mpr ⟨y, ?_⟩
    rw [Grp.comp_hom_hom, ← Category.assoc, hy]
    simp only [Iso.symm_hom, Category.assoc, ← Grp.comp_hom_hom, Iso.inv_hom_id,
      Grp.id_hom_hom, Category.comp_id]

namespace Aligned
variable {H : Geometry L} {D : ArthurData.{v} L} {e : D.V ≃ₗ[ℝ] H.V} {c : ℝ≥0}
  (B : Aligned H D e c)
include B

private theorem occurs (i : H.I) :
    ∃ a : D.fixed, SubgroupFunctor.range (H.D.parabolic i).incl =
      SubgroupFunctor.range (D.chambers.chart a.val).p := by
  let A := H.D.parabolic i
  obtain ⟨a, ha⟩ := D.chambers.complete A.P A.incl A.levi A.parabolic A.rational (B.inclusion i)
  have hz : A.z = L.L.z := by
    have hj : A.chart.j 1 = L.L.chart.j 1 := by rw [show A.chart.j =
      L.L.chart.j by rw [H.D.sameSpace i, H.base]]
    simpa only [A.origin, L.L.origin, map_one, one_mul] using hj
  refine ⟨⟨a, ?_⟩, ha.symm⟩
  change SubgroupFunctor.range ((D.chambers.chart a).p ≫ (adjointAt X.α L.L.z).hom) = _
  rw [ha, ← hz, ← preserves A]
  apply le_antisymm
  · intro T x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    have hy : y ≫ (D.chambers.chart a).p.hom.hom ∈ (SubgroupFunctor.range A.incl).carrier T :=
      ha.le T (SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩)
    obtain ⟨z, hz'⟩ := SubgroupFunctor.mem_range.mp hy
    exact SubgroupFunctor.mem_range.mpr ⟨z, by rw [Grp.comp_hom_hom, Grp.comp_hom_hom,
      ← Category.assoc, hz', Category.assoc]⟩
  · intro T x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    have hy : y ≫ A.incl.hom.hom ∈ (SubgroupFunctor.range (D.chambers.chart a).p).carrier T :=
      ha.ge T (SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩)
    obtain ⟨z, hz'⟩ := SubgroupFunctor.mem_range.mp hy
    exact SubgroupFunctor.mem_range.mpr ⟨z, by rw [Grp.comp_hom_hom, Grp.comp_hom_hom,
      ← Category.assoc, hz', Category.assoc]⟩

private theorem radical_zero (i : H.I) (a : D.fixed)
    (ha : SubgroupFunctor.range (H.D.parabolic i).incl =
      SubgroupFunctor.range (D.chambers.chart a.val).p)
    (n : (H.D.parabolic i).chart.U) (k : (H.D.parabolic i).chart.K) :
    (D.chambers.chart a.val).height (n.val * k.val) = 0 := by
  let A := H.D.parabolic i
  let C := D.chambers.chart a.val
  have hk : k.val ∈ D.model.integralPoints := by
    rw [← B.compact, ← H.base, ← H.D.sameCompact i]
    exact k.property
  have hn : n.val ∈ (rationalPoints.map (A.radical ≫ A.incl)).range :=
    A.range ▸ n.property
  obtain ⟨u, hu⟩ := hn
  let R : (SubgroupFunctor.range C.p).IsRepresentedBy C.p :=
    ⟨C.parabolic.isClosedSubgroup.mono_overHom, rfl⟩
  let φ := R.liftOfLE A.incl ha.le
  have hφ : φ ≫ C.p = A.incl := R.liftOfLE_comp A.incl ha.le
  let b := rationalPoints.map (A.radical ≫ φ) u
  have hb : rationalPoints.map C.p b = n.val := by
    rw [← hu, ← hφ]
    simp only [b, rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
  rw [C.height_eq _ b (by rw [hb, inv_mul_cancel_left]; exact hk)]
  have he : rationalPoints.map C.retract b =
      rationalPoints.map ((A.radical ≫ φ) ≫ C.retract) u := by
    simp only [b, rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
  rw [he]
  apply AddMonoidHom.ext
  intro χ
  have hχ : characterRestrict ((A.radical ≫ φ) ≫ C.retract) χ = 0 :=
    congrArg Additive.ofMul (A.unipotent.1.isUnipotent.hom_eq_zero_of_isSplitTorus
      isSplitTorus_gm (((A.radical ≫ φ) ≫ C.retract) ≫ χ.toMul))
  unfold valuationHeight
  simp only [AddMonoidHom.neg_apply, AddMonoidHom.comp_apply,
    ← rationalCharacterValuation_characterRestrict, hχ, map_zero, neg_zero,
    AddMonoidHom.zero_apply]

private theorem vertex_eq (i : H.I) (a : D.fixed)
    (ha : SubgroupFunctor.range (H.D.parabolic i).incl =
      SubgroupFunctor.range (D.chambers.chart a.val).p) (g : rationalPoints X.G) :
    -H.D.height i g =
      Real.log (LocalField.residueCardinality F : ℝ) • e (D.vertex g a) := by
  obtain ⟨m, n, k, rfl⟩ := H.D.factor i g
  rw [H.D.height_eq]
  unfold ArthurData.vertex LocalParabolics.vertex
  rw [mul_assoc, (H.D.parabolic i).points, B.inclusion, LocalParabolic.height_mul,
    B.radical_zero i a ha, add_zero]
  have he : (localHeight M.G m).toAdd =
      Real.log (LocalField.residueCardinality F : ℝ) • valuationHeight M.G m := by
    ext χ
    exact ((localHeightWeight.{0,0,0,0} M.G).1 m χ).2
  rw [he, map_smul, B.projection, map_neg, map_neg, smul_neg]

private theorem range_eq (g : rationalPoints X.G) :
    Set.range (fun i => -H.D.height i g) =
      Set.range (fun a : D.fixed =>
        Real.log (LocalField.residueCardinality F : ℝ) • e (D.vertex g a)) := by
  apply le_antisymm
  · rintro _ ⟨i, rfl⟩
    obtain ⟨a, ha⟩ := B.occurs i
    exact ⟨a, (B.vertex_eq i a ha g).symm⟩
  · rintro _ ⟨a, rfl⟩
    obtain ⟨i, hi⟩ := B.complete a
    exact ⟨i, B.vertex_eq i a hi g⟩

private theorem raw_eq [CharZero F] (h : H.Equi) (p : L.L.regular) (f : X.tests.Test) :
    H.raw h p f = (volumeFactor D c : ℂ) * D.integral p f := by
  refine (twistedArthur.{v,0,0} D).2.2.2.1 H h e c
    ⟨B.compact, ?_, B.range_eq, B.positive, B.measure⟩ p f
  apply le_antisymm
  · rintro _ ⟨i, rfl⟩
    obtain ⟨a, ha⟩ := B.occurs i
    exact ⟨a, ha.symm⟩
  · rintro _ ⟨a, rfl⟩
    exact B.complete a

end Aligned

theorem twistedNormalization : TwistedNormalizationStatement.{v} := by
  intro F _ _ _ _ _ X M L H D e c B
  obtain ⟨a, _⟩ := B.occurs H.D.base
  refine ⟨regular_equi H, ⟨a.val, a.property⟩, B.range_eq, B.raw_eq, ?_⟩
  intro hn t C h
  unfold Geometry.Compatible RegularIntegral
  simp only [B.raw_eq, hn, Complex.ofReal_one, one_mul]

end Langlands.Stabilization.Local.Twisted
