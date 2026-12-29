import Langlands.Endoscopy.Weighted.FacetMotion
import Langlands.Endoscopy.Weighted.FacetNormalizerTransfer
import Langlands.Endoscopy.Weighted.FacetSplitTorusFactor
import Langlands.Geometry.Building.FullValidity.Assignment
import Langlands.Geometry.Building.KPApartmentCoefficientChart
import Langlands.Geometry.Building.UnramifiedZeroTransport
import Langlands.GroupScheme.Rational.MaximalSplitTorusConjugacyProof

/-! # Moving the distinguished split torus into a chart apartment -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Chart

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Geometry.Building
open scoped CategoryTheory.MonObj RationalLie ValuativeRel

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 120000

variable {F : Type u} [Field F]

private theorem conjugate_normalizes_range
    {G : GroupScheme (Spec (CommRingCat.of F))}
    {S T : CommGroupScheme (Spec (CommRingCat.of F))}
    {j : S.toGrp ⟶ G} {a : T.toGrp ⟶ G} {d : rationalPoints G} (e : S.toGrp ≅ T.toGrp)
    (he : j ≫ (G.innerIso d).hom = e.hom ≫ a) (n : normalizerPoints j) :
    d * n.val * d⁻¹ ∈ Subgroup.normalizer ((rationalPoints.map a).range : Set (rationalPoints G)) := by
  have hmap (s : rationalPoints S.toGrp) :
      d * rationalPoints.map j s * d⁻¹ = rationalPoints.map a (rationalPoints.map e.hom s) := by
    have h := congrArg (fun f => rationalPoints.map f s) he
    simp only [rationalPoints.map_comp_apply, rationalPoints_map_innerIso] at h
    exact h
  have hconj (m : normalizerPoints j) (z : rationalPoints G)
      (hz : z ∈ (rationalPoints.map a).range) :
      (d * m.val * d⁻¹) * z * (d * m.val * d⁻¹)⁻¹ ∈ (rationalPoints.map a).range := by
    obtain ⟨t, rfl⟩ := hz
    let s := rationalPoints.map e.inv t
    have ht : rationalPoints.map a t = d * rationalPoints.map j s * d⁻¹ := by
      rw [hmap]
      dsimp only [s]
      rw [← rationalPoints.map_comp_apply e.inv e.hom, e.inv_hom_id]
      simp only [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id]
    rw [ht, show d * m.val * d⁻¹ * (d * rationalPoints.map j s * d⁻¹) * (d * m.val * d⁻¹)⁻¹ =
        d * (m.val * rationalPoints.map j s * m.val⁻¹) * d⁻¹ by group,
      normalizerPoints_conj_map j m, hmap]
    exact ⟨_, rfl⟩
  rw [Subgroup.mem_normalizer_iff]
  intro z
  refine ⟨hconj n z, fun hz => ?_⟩
  have h := hconj n⁻¹ _ hz
  rw [Subgroup.coe_inv, show d * n.val⁻¹ * d⁻¹ *
      (d * n.val * d⁻¹ * z * (d * n.val * d⁻¹)⁻¹) * (d * n.val⁻¹ * d⁻¹)⁻¹ = z by group] at h
  exact h

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

/-- Compatibility of a single apartment translation with both the rational
normalizer and the cocharacter lattice of the distinguished split torus. -/
structure IsApartmentConjugator (C : Chart R P) (Bd : KPBuildingDatum C.G)
    (d : rationalPoints C.G) : Prop where
  normalizes : ∀ n : normalizerPoints Bd.base.i, C.NormalizesSplitTorus (d * n.val * d⁻¹)
  inApartment : ∀ ν : cocharacterLattice Bd.base.S, ∃ w,
    C.InApartment ((CommGroupScheme.groupHom ν ≫ Bd.base.i) ≫ (C.G.innerIso d).hom) w

/-- Conjugation to a maximal split torus in the chart gives both compatibilities. -/
theorem exists_apartment_conjugator (C : Chart R P) (Bd : KPBuildingDatum C.G)
    (hA : C.MaxApartment) : ∃ d : rationalPoints C.G, C.IsApartmentConjugator Bd d := by
  obtain ⟨T, hT, a, ha, hs⟩ := hA
  obtain ⟨d, e, he⟩ := (maximalSplitTorusConjugacy F C.G C.redG).1
    Bd.base.S T Bd.base.i a Bd.base.isMaximalSplitTorus ha
  refine ⟨d, fun n => ⟨T, hT, a, ha, hs, conjugate_normalizes_range e he n⟩, ?_⟩
  intro ν
  rw [Category.assoc, he, ← Category.assoc]
  exact ⟨_, C.inApartment_restrict ha hs (Additive.ofMul (CommGroupScheme.groupHom ν ≫ e.hom))⟩

end Langlands.Endoscopy.Weighted.Facet.Chart
