import Langlands.AlgebraicGeometry.EtaleTargetOpen
import Langlands.GroupScheme.IntegralModel.Multiplicative
import Langlands.Ngo.Hitchin.CameralNormalization
import Langlands.Ngo.Hitchin.GmFrames
import Langlands.Ngo.Hitchin.NormalizationMultidegree
import Langlands.Ngo.Hitchin.PicardProduct
import Langlands.Ngo.Hitchin.SpectralCover
import Langlands.Ngo.Hitchin.SpectralNormalization

/-! # Normalization strata and Picard groups of the linear spectral curves -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.AlgebraicSpace
open Langlands.AlgebraicGeometry.SchemeFiberGeometry
open Langlands.AlgebraicGeometry.Picard Langlands.GroupScheme
open scoped ENat

namespace Langlands.Ngo.Hitchin

attribute [local instance] isAffineHom_gm smooth_gm

/-- The affine framed kernel has dimension `d`. On multiplicative torsors,
component coordinates are the degrees of the associated line on the
components of the normalization. -/
def SpectralPicardFormula {k : Type u} [Field k] (E : GmFrameEquivalence.{u})
    (Y : Over (Spec (CommRingCat.of k))) (d : ℕ) : Prop :=
  ∃ (Z : Scheme.{u}) (_ : IsLocallyNoetherian Z) (ξ : Z ⟶ Y.left),
    IsCurveNormalization ξ ∧
    (∀ M : LineBundle Z, ∃ L : LineBundle Y.left, Nonempty ((LineBundle.pullback ξ).obj L ≅ M)) ∧
    (∃ R : NormalizationKernel.Representation Y.hom ξ,
      topologicalKrullDim R.group.X.left = (d : WithBot ℕ∞)) ∧
    ∃ e : picardComponents Y (Gm Y.left) ≃+ (_root_.ConnectedComponents Z → ℤ),
      ∀ P : GmTorsor Y.left, e (picardClass Y (Gm Y.left) P) =
        normalizationMultidegree Y ξ ((E.equiv Y.left).inverse.obj P).of

/-- Ngô §5.1 on the scheme representing sections of the positive-rank
spectral coefficient bundle, restricted to generically regular parameters. -/
def LinearSpectralStrataStatement : Prop :=
  ∀ (k : Type u) [Field k] (X : Over (Spec (CommRingCat.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [GeometricallyConnected X.hom],
    StacksIsProjective X.hom →
    ∀ (D : LineBundle X.left) (n : ℕ) (A : Over (Spec (CommRingCat.of k)))
      [LocallyOfFiniteType A.hom] [QuasiCompact A.hom]
      (e : (schemeYoneda _).obj A ≅ base X (Spectral.coefficientBundle D (n + 1))),
    letI : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
    let rs := etaleTargetOpen (Spectral.incidenceMap D n).left
    let U := regularBase X rs (evaluation X e)
    let a := regularParameter X rs (evaluation X e)
    let Y := Spectral.curve X a
    IsGenericallyEtaleCurveCover (Spectral.π X a) (projection X U) ∧
    ∃ (B : Scheme.{u}) (p : B ⟶ U.left) (M : NormalizationFamily Y.hom p)
      (δ : U.left → ℕ) (E : GmFrameEquivalence.{u}),
      M.IsUniversal ∧ StacksIsProjective M.proj ∧ IsSeparated p ∧
      LocallyOfFiniteType (p ≫ U.hom) ∧ QuasiCompact (p ≫ U.hom) ∧
      BijectiveOnGeometricPoints p ∧
      IsLocallyConstant (geometricFiberComponentCount M.proj) ∧
      IsSpectralDelta Y.hom δ ∧ IsLocallyConstant (fun b : B => δ (p b)) ∧
      (Set.range δ).Finite ∧
      (∀ d : ℕ, IsClosed {s | d ≤ δ s} ∧ IsLocallyClosed (deltaStratum (A := U.left) δ d)) ∧
      ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (CommRingCat.of K) ⟶ U.left),
        SpectralPicardFormula E (Over.mk (pullback.snd Y.hom s)) (δ (s (IsLocalRing.closedPoint K)))

end Langlands.Ngo.Hitchin
