import Langlands.Endoscopy.Rigid.Global.SectionCompletion
import Langlands.Endoscopy.TransferFactor.GlobalWhittaker

/-! # Rational references in the classical adelic transfer factor -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Galois
open GroupScheme.AlgebraicFundamentalGroup GroupScheme.GaloisPointComparison
open TransferFactor Generic Parameter Data Stabilization.Elliptic
open scoped _root_.CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000

variable {F : Type} [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
  (v : Place F)

/-- Compare a component of an adelic point with a point of the group
scheme over the completion. -/
def completedLocalPoint : Langlands.Global.PlaceGroupPoints F G v ≃*
    (baseChanged F (Completion v) G).affinePoints (CommAlgCat.of (Completion v) (Completion v)) := by
  cases v with
  | inl w =>
    exact (baseChangeCoeffEquiv F (Completion (.inl w : Place F)) G).symm.trans
      (rationalCoeffEquiv _ _)
  | inr w =>
    exact (baseChangeCoeffEquiv F (Completion (.inr w : Place F)) G).symm.trans
      (rationalCoeffEquiv _ _)

variable {G} (x : rationalPoints G)

theorem completedLocalPoint_diagonal :
    completedLocalPoint G v (Langlands.Global.AdelicGroupPoints.atPlace F G v
      (TransferFactor.Global.diagonal F G (rationalCoeffEquiv F G x))) = sectionAtPlace x v := by
  have hp : Langlands.Global.AdelicGroupPoints.atPlace F G v
      (TransferFactor.Global.diagonal F G (rationalCoeffEquiv F G x)) =
      G.affinePointMap (CommAlgCat.ofHom (Algebra.ofId F (Langlands.Global.placeCompletion F v)))
        (rationalCoeffEquiv F G x) := by
    change (G.affinePointMap (CommAlgCat.ofHom (Langlands.Global.adeleProjection F v))).comp
      (Langlands.Global.AdelicGroupPoints.rational F G) _ = _
    rw [Langlands.Global.AdelicGroupPoints.rational, ← GroupScheme.affinePointMap_comp]
    congr 2
    ext
  rw [hp]
  cases v <;> rfl

variable [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
local notation "K" => AlgebraicClosure F

theorem stronglyRegular_section (a : Choice F G)
    (h : Rigid.pointCentralizer (sectionPoint K x).val ≤ pointSubgroup K a.inclusion) :
    IsStronglyRegularPoint F K (rationalCoeffEquiv F G x) := by
  have he := sectionPoint_centralizer_eq K x (T := a.torus) a.inclusion
    (centralizer_le_of_sectionPoint K x a.inclusion a.isMaximal.2.1 h)
  refine ⟨a.torus, a.inclusion, a.isMaximal, fun g => ?_⟩
  change g * (sectionPoint K x).val = (sectionPoint K x).val * g ↔ g ∈ pointSubgroup K a.inclusion
  rw [← he, Rigid.pointCentralizer, Subgroup.mem_centralizer_singleton_iff]

namespace TorusMatch

variable {S : Langlands.Endoscopy.Global.Setting F}
  {D : S.Datum} {R : Langlands.Endoscopy.Global.Realization D}
  {B : CoverDiagram S.twist.star.G} {a : CompatibleChoices B.p}
  {b : Choice F R.group.G} {e : b.lattice (AlgebraicClosure F) ≃ₗ[ℤ]
    a.source.lattice (AlgebraicClosure F)} {Z : EndoscopicCenter B a R.group b e}
  {s : Choice F S.twist.star.G} (w : TorusMatch Z s) (t : rationalPoints b.torus.toGrp)

local instance : IsAffineHom S.twist.star.G.X.hom := S.twist.star.reductive.isAffineHom
local instance : LocallyOfFiniteType S.twist.star.G.X.hom := by
  have := S.twist.star.reductive.smooth
  infer_instance
local instance : IsAffineHom R.group.G.X.hom := R.group.reductive.isAffineHom
local instance : LocallyOfFiniteType R.group.G.X.hom := by
  have := R.group.reductive.smooth
  infer_instance

variable (Q : TransferFactor.Global.TransferData F S.twist.star.G R.group.G S.W S.Wv)
  (ha : IsAdmissibleEmbedding Q.dG Q.dH Q.ℓ.toAddMonoidHom s.inclusion b.inclusion w.u.inv)

local notation "γ" => rationalCoeffEquiv F R.group.G (rationalPoints.map b.inclusion t)
local notation "δ" => rationalCoeffEquiv F S.twist.star.G (w.originalSection t)

/-- The rational admissible embedding for the quasi-split reference. -/
def classicalImage : TransferFactor.Global.TorusImage Q γ where
  a := ⟨s.torus, s.inclusion, s.isMaximal⟩
  b := ⟨b.torus, b.inclusion, b.isMaximal⟩
  f := w.u.symm
  admissible := ha
  t := rationalCoeffEquiv F _ t
  point := (rationalCoeffEquiv_map F b.inclusion t).symm

theorem classicalImage_point :
    (w.classicalImage t Q ha).a.point (w.classicalImage t Q ha).image = δ := by
  rw [originalSection, rationalCoeffEquiv_map F s.inclusion,
    rationalCoeffEquiv_map F (CommGroupScheme.groupHom w.u.inv)]
  rfl

include ha in
/-- The completed images of the rational sections are in the classical
image locus for the trivial twist. -/
theorem isAdelicImage_diagonal
    (hs : Rigid.pointCentralizer (sectionPoint K (w.originalSection t)).val ≤
      pointSubgroup K s.inclusion)
    (hb : Rigid.pointCentralizer (sectionPoint K (rationalPoints.map b.inclusion t)).val ≤
      pointSubgroup K b.inclusion)
    {p : TransferFactor.Global.LiftedTwist F S.twist.star.G S.twist.star.G}
    [IsAffineHom p.cover.X.hom] [LocallyOfFiniteType p.cover.X.hom]
    (d : TransferFactor.Global.WhittakerData p Q) :
    TransferFactor.Global.IsAdelicImage p Q γ (TransferFactor.Global.diagonal F _ δ) := by
  refine ⟨w.classicalImage t Q ha, ⟨stronglyRegular_section _ b hb, ?_⟩, 1, ?_⟩
  · rw [classicalImage_point]
    exact stronglyRegular_section _ s hs
  · rw [TransferFactor.Global.ConjugatesTo, map_one, one_mul, inv_one, mul_one,
      d.diagonal_eq, classicalImage_point]

end TorusMatch
end Langlands.Endoscopy.Rigid.Global
