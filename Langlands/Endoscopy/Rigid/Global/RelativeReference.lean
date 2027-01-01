import Langlands.Endoscopy.Rigid.Global.WhittakerReference
import Langlands.Endoscopy.Rigid.Global.GlobalSection
import Langlands.Stabilization.Elliptic.FirstObstructionPoints

/-! # A rational reference for the relative transfer factor on the inner form -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Galois TwistedConjugacy
open GroupScheme.AlgebraicFundamentalGroup Generic Parameter Data CoverDiagram
open GroupScheme.GaloisPointComparison TransferFactor TransferFactor.Global
open Stabilization.Elliptic Langlands.Global
open scoped _root_.CategoryTheory.MonObj TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 250000

variable {F : Type} [Field F] [NumberField F] {G H : GroupScheme (Spec (CommRingCat.of F))}
local notation "K" => AlgebraicClosure F
local notation "M" => (AlgebraicClosure F ⊗[F] Adeles F)

/-- Naturality of the geometric isomorphism on the diagonal of the adeles. -/
theorem twistedPoint_diagonal (p : LiftedTwist F H G) (x : rationalPoints H) :
    p.twistedPoint (TransferFactor.Global.diagonal F H (rationalCoeffEquiv F H x)) =
      geometricDiagonal F G (isoPoints p.ψ (sectionPoint K x).val) := by
  have h : TensorGaloisPoint.extend F K (Adeles F) H
      (AdelicGroupPoints.rational F H (rationalCoeffEquiv F H x)) =
      geometricDiagonal F H (sectionPoint K x).val := by
    change Lie.affineMap H (Algebra.TensorProduct.includeRight : Adeles F →ₐ[F] M)
      (Lie.affineMap H (Algebra.ofId F (Adeles F)) _) =
      Lie.affineMap H (Algebra.TensorProduct.includeLeft : K →ₐ[F] M)
      (Lie.affineMap H (Algebra.ofId F K) _)
    rw [← Lie.affineMap_comp, ← Lie.affineMap_comp,
      Subsingleton.elim ((Algebra.TensorProduct.includeRight : Adeles F →ₐ[F] M).comp
        (Algebra.ofId F (Adeles F))) ((Algebra.TensorProduct.includeLeft : K →ₐ[F] M).comp
        (Algebra.ofId F K))]
  have hn := p.ψ.naturality (RegularDatum.adelicStructure F) (𝟙 _) (sectionPoint K x).val
  rw [Category.comp_id] at hn
  change p.ψ.toFun (RegularDatum.adelicStructure F) (TensorGaloisPoint.extend F K (Adeles F) H
    (AdelicGroupPoints.rational F H (rationalCoeffEquiv F H x))) = _
  rw [h]
  exact hn

namespace CoverDiagram

variable {ιF : PlaceEmbeddings F (AlgebraicClosure F)} {B : CoverDiagram G}
  {ψ : LocalGroupIso G H (pointTest F (AlgebraicClosure F))}
  {hH : IsConnectedReductive H} {hψ : IsGeometricInner ψ}
  {E : PExtension ιF} {W : LocalExtensions F} (C : B.Family hH hψ E W)
  (hG : IsQuasiSplit G)

/-- Restrict the global rigid cocycle along a section of the gerbe to
obtain the lifts used in the Langlands–Shelstad comparison. -/
def relativeTwist : LiftedTwist F H G where
  reductive := hH
  quasiSplit := hG
  derived := B.derived
  cover := B.sc
  derivedInclusion := B.d
  covering := B.π
  isCover := B.cover
  ψ := ψ.symm
  u σ := C.lift.val.val.val ((GlobalSection.ofExtension E).s σ)
  realizes σ x := by
    let e := (GlobalSection.ofExtension E).s σ
    let z := B.sc.affinePointsTarget B.toGroup (CommAlgCat.of F K) (C.lift.val.val.val e)
    have hd : TwistDiscrepancy ψ (E.proj e) z :=
      (hψ.representative B.quotient hH B.toGroup).discrepancy _ _ (C.lift.property e)
    rw [show E.proj e = σ from (GlobalSection.ofExtension E).proj σ] at hd
    have he := hd.smul_apply ((isoPoints ψ).symm x)
    rw [MulEquiv.apply_symm_apply] at he
    exact (isoPoints ψ).symm_apply_eq.mpr he

local notation "π₀" => B.sc.affinePointsTarget B.toGroup (CommAlgCat.of F K)

theorem relativeTwist_conjugates (x : rationalPoints H) (y : rationalPoints G)
    (g : B.sc.affinePoints (CommAlgCat.of F K))
    (hg : isoPoints ψ (π₀ g * (sectionPoint K y).val * (π₀ g)⁻¹) = (sectionPoint K x).val) :
    let p := relativeTwist C hG
    let h := p.coverMap (geometricDiagonal F B.sc g⁻¹)
    h * p.twistedPoint (TransferFactor.Global.diagonal F H (rationalCoeffEquiv F H x)) * h⁻¹ =
      geometricDiagonal F G (sectionPoint K y).val := by
  have he : isoPoints (relativeTwist C hG).ψ (sectionPoint K x).val =
      π₀ g * (sectionPoint K y).val * (π₀ g)⁻¹ := (isoPoints ψ).symm_apply_eq.mpr hg.symm
  have hp : (relativeTwist C hG).coverMap (geometricDiagonal F B.sc g) =
      geometricDiagonal F G (π₀ g) := by
    rw [LiftedTwist.coverMap, affinePointsTarget_apply, affinePointsTarget_apply,
      RegularDatum.geometricDiagonal_apply, RegularDatum.geometricDiagonal_apply, Category.assoc]
    rfl
  dsimp only
  rw [twistedPoint_diagonal, he, map_inv, map_inv, hp, map_mul, map_mul, map_inv]
  group

end CoverDiagram

namespace TorusMatch

variable {S : Langlands.Endoscopy.Global.Setting F}
  {D : S.Datum} {R : Langlands.Endoscopy.Global.Realization D}
  {B : CoverDiagram S.twist.star.G} {a : CompatibleChoices B.p}
  {b : Choice F R.group.G} {e : b.lattice (AlgebraicClosure F) ≃ₗ[ℤ]
    a.source.lattice (AlgebraicClosure F)} {Z : EndoscopicCenter B a R.group b e}
  {s : Choice F S.twist.star.G} (w : TorusMatch Z s) (t : rationalPoints b.torus.toGrp)
  {ψ : LocalGroupIso S.twist.star.G H (pointTest F (AlgebraicClosure F))}
  {hH : IsConnectedReductive H} {hψ : IsGeometricInner ψ}
  {E : PExtension (settingEmbeddings S)} {W : LocalExtensions F}
  (C : B.Family hH hψ E W) (x : rationalPoints H)

local instance : IsAffineHom S.twist.star.G.X.hom := S.twist.star.reductive.isAffineHom
local instance : LocallyOfFiniteType S.twist.star.G.X.hom := by
  have := S.twist.star.reductive.smooth
  infer_instance
local instance : IsAffineHom R.group.G.X.hom := R.group.reductive.isAffineHom
local instance : LocallyOfFiniteType R.group.G.X.hom := by
  have := R.group.reductive.smooth
  infer_instance

/-- The rational pair determining the relative normalization on the inner form. -/
def relativeReference (Q : TransferData F S.twist.star.G R.group.G S.W S.Wv)
    (ha : IsAdmissibleEmbedding Q.dG Q.dH Q.ℓ.toAddMonoidHom s.inclusion b.inclusion w.u.inv)
    (hs : Rigid.pointCentralizer (sectionPoint K (w.originalSection t)).val ≤
      pointSubgroup K s.inclusion)
    (hb : Rigid.pointCentralizer (sectionPoint K (rationalPoints.map b.inclusion t)).val ≤
      pointSubgroup K b.inclusion)
    (hc : ∃ u : S.twist.star.G.affinePoints (CommAlgCat.of F K),
      isoPoints ψ (u * (sectionPoint K (w.originalSection t)).val * u⁻¹) = (sectionPoint K x).val) :
    TransferFactor.Global.Reference (relativeTwist C S.twist.quasiSplit) Q where
  γH := rationalCoeffEquiv F R.group.G (rationalPoints.map b.inclusion t)
  γG := rationalCoeffEquiv F H x
  image := by
    obtain ⟨g, hg⟩ := B.exists_sc_conjugator (sectionPoint K (w.originalSection t))
      (sectionPoint K x) hc
    refine ⟨w.classicalImage t Q ha, ⟨stronglyRegular_section _ b hb, ?_⟩,
      geometricDiagonal F B.sc g⁻¹, ?_⟩
    · rw [classicalImage_point]
      exact stronglyRegular_section _ s hs
    · rw [ConjugatesTo, classicalImage_point]
      exact relativeTwist_conjugates C S.twist.quasiSplit x (w.originalSection t) g hg

end TorusMatch
end Langlands.Endoscopy.Rigid.Global
