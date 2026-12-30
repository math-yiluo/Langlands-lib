import Langlands.Endoscopy.Weighted.FacetFixerOpenCompact
import Langlands.AlgebraicGeometry.PointTopology.RepresentedSubgroup
import Langlands.GroupScheme.Dynamic.RepresentedStructure
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! # The dynamic unipotent radical meets a full fixer in a compact open set

Let `C` be a chart realizing a transport at a position `v`, `ν` a cocharacter of `C.G`, and
`u : U → C.G` a representative of the dynamic unipotent subgroup `U_{C.G}(ν)`. The rational
points `b` of `U` with `u(b)` in the full fixer of `v` form a compact open neighbourhood of
the identity of `U(F)`. Hence every Haar measure on `U(F)` gives this set a finite positive
mass. -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Nonstandard _root_.Topology
open scoped ValuativeRel CategoryTheory.MonObj

universe i x y r u

attribute [local instance] fixerTopology

variable {D : BasedDatum.{i,x,y}} {I R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

/-- The map on rational points of a representative of the dynamic unipotent subgroup is a
closed embedding for the point topologies. -/
theorem isClosedEmbedding_unipotent_map (C : Chart R P)
    (ν : (GroupScheme.Gm (Spec (CommRingCat.of F))).toGrp ⟶ C.G)
    [IsAffineHom (Dynamic.Affine.unipotentScheme ν).X.hom]
    {U : GroupScheme (Spec (CommRingCat.of F))} [IsAffine U.X.left] (u : U ⟶ C.G)
    (hu : (Dynamic.unipotent ν).IsRepresentedBy u) :
    letI : TopologicalSpace (rationalPoints U) := rationalPointTopology F U.X
    IsClosedEmbedding (rationalPoints.map u) := by
  let : TopologicalSpace (rationalPoints U) := rationalPointTopology F U.X
  have : IsClosedImmersion u.hom.hom.left :=
    Dynamic.Affine.isClosedSubgroup_of_isRepresentedBy_unipotent ν hu
  exact isClosedEmbedding_rationalPointMap F u.hom.hom

/-- **The radical part of a full fixer is compact and open.** For a chart realizing a
transport at a position `v` and a representative `u : U → C.G` of the dynamic unipotent
subgroup of a cocharacter, the set of rational points `b` of `U` with `u(b)` fixing `v` is
open and compact in the point topology of `U(F)`. -/
theorem isOpen_isCompact_fixer_unipotent {W : Words I} {t : Transport R k}
    {v : ToralPoint D ℚ} {N : ℕ}
    (hN : WaldspurgerGood N (ringChar k)) (hrank : Module.finrank ℤ D.X ≤ N)
    (hv : t.Position v) (C : Chart R P) (hC : C.Realizes t) (hW : C.NormalizedBy W)
    (ν : (GroupScheme.Gm (Spec (CommRingCat.of F))).toGrp ⟶ C.G)
    [IsAffineHom (Dynamic.Affine.unipotentScheme ν).X.hom]
    {U : GroupScheme (Spec (CommRingCat.of F))} [IsAffine U.X.left] (u : U ⟶ C.G)
    (hu : (Dynamic.unipotent ν).IsRepresentedBy u) :
    letI : TopologicalSpace (rationalPoints U) := rationalPointTopology F U.X
    IsOpen {b : rationalPoints U | C.Fixes v (rationalPoints.map u b)} ∧
      IsCompact {b : rationalPoints U | C.Fixes v (rationalPoints.map u b)} := by
  let : TopologicalSpace (rationalPoints U) := rationalPointTopology F U.X
  obtain ⟨ho, hk⟩ := fullFixerTopology hN hrank hW hC hv
  have he := isClosedEmbedding_unipotent_map C ν u hu
  exact ⟨ho.preimage he.continuous, he.isCompact_preimage hk⟩

/-- **Finite positive mass of the radical part of a full fixer.** In the situation of
`isOpen_isCompact_fixer_unipotent`, every Haar measure on `U(F)` gives the set of rational
points `b` with `u(b)` fixing `v` a finite positive mass. -/
theorem measureReal_fixer_unipotent_pos {W : Words I} {t : Transport R k}
    {v : ToralPoint D ℚ} {N : ℕ}
    (hN : WaldspurgerGood N (ringChar k)) (hrank : Module.finrank ℤ D.X ≤ N)
    (hv : t.Position v) (C : Chart R P) (hC : C.Realizes t) (hW : C.NormalizedBy W)
    (ν : (GroupScheme.Gm (Spec (CommRingCat.of F))).toGrp ⟶ C.G)
    [IsAffineHom (Dynamic.Affine.unipotentScheme ν).X.hom]
    {U : GroupScheme (Spec (CommRingCat.of F))} [IsAffine U.X.left] (u : U ⟶ C.G)
    (hu : (Dynamic.unipotent ν).IsRepresentedBy u) :
    letI : TopologicalSpace (rationalPoints U) := rationalPointTopology F U.X
    letI : MeasurableSpace (rationalPoints U) := borel _
    ∀ (du : Measure (rationalPoints U)) [du.IsHaarMeasure],
      0 < du.real {b | C.Fixes v (rationalPoints.map u b)} := by
  let : TopologicalSpace (rationalPoints U) := rationalPointTopology F U.X
  let : MeasurableSpace (rationalPoints U) := borel _
  intro du _
  obtain ⟨ho, hk⟩ := isOpen_isCompact_fixer_unipotent hN hrank hv C hC hW ν u hu
  have h1 : (1 : rationalPoints U) ∈ {b : rationalPoints U | C.Fixes v (rationalPoints.map u b)} := by
    change rationalPoints.map u 1 ∈ C.fixer v
    rw [map_one]
    exact (C.fixer v).one_mem
  exact ENNReal.toReal_pos_iff.mpr ⟨ho.measure_pos du ⟨1, h1⟩, hk.measure_lt_top⟩

end Langlands.Endoscopy.Weighted.Facet
