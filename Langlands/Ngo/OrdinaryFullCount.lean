import Langlands.Ngo.OrdinaryCount
import Langlands.Ngo.OrdinaryKottwitz
import Langlands.Ngo.FullPicardWeight

/-! # The ordinary comparison on both full Picard quotients -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.GroupScheme Langlands.GroupScheme.GaloisCocycle
open scoped CategoryTheory.MonObj ValuativeRel

open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard
namespace Langlands.Ngo
open Nonstandard Nonstandard.ReductiveLieOrbit Counting
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion BaseChange.Unitary
universe u i y

attribute [local instance] OrdinaryPair.baseField OrdinaryPair.finite OrdinaryPair.field
  OrdinaryPair.valuation OrdinaryPair.topology OrdinaryPair.localField OrdinaryPair.algebra
  fieldL algebraL galoisL closedL cameral_isAffine cameral_locallyOfFiniteType

open ToralTwist
attribute [local instance] PinnedOrbit.affine

namespace KostantOrbit
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {D : BasedDatum.{i,u,y}} {k : Type u} [Field k] [Algebra k ↥𝒪[F]]
  {ρ : EtaleRightTorsor (Spec (.of ↥𝒪[F])) (basedAutomorphisms D.datum D.base)}
  {A : ToralTwist (Spec.algebraMap k ↥𝒪[F]) ρ (basedAutomorphisms D.datum D.base).subtype}
  {W : A.Weyl} {c : Over.mk (Spec.algebraMap ↥𝒪[F] F) ⟶ A.base.bundle}
  {J : CameralTorus W c} {s : ReductiveLieOrbit J.group}
  {P : PinnedOrbit (A := D) A (J := J) s} (K : KostantOrbit P)
  (a : Over.mk (𝟙 (Spec (.of ↥𝒪[F]))) ⟶ A.base.bundle)
  (ha : c.left = Spec.algebraMap ↥𝒪[F] F ≫ a.left)

/-- The full pullback of the integral section centralizer with its given
generic identification. -/
def IsSectionModel (U : IntegralModel ↥𝒪[F] F J.group.toGrp) : Prop :=
  ∃ (hf : IsAffineHom K.pair.centralizer.X.hom) (hs : Smooth K.pair.centralizer.X.hom),
    U = K.sectionModel a ha hf hs

end KostantOrbit

/-- With the full Picard actions, the ordinary comparison amounts to descent
of the inverse parameter and one weighted count. The Haar factors still use
the two relative identity components. -/
def OrdinaryFullCountStatement : Prop :=
  ∀ P : OrdinaryPair.{u,i,y},
    Nonempty (P.s.L ≃ₐ[P.F] SeparableClosure P.F) ∧
    ∃ ξ, (∀ (e : P.s.L ≃ₐ[P.F] SeparableClosure P.F) ψ, P.IsCompletedParameter e ψ ↔ ψ = ξ) ∧
    ∃ Fr : Gal(SeparableClosure P.F/P.F),
    LocalGalois.SepClosed.absoluteResidueHom P.F (SeparableClosure P.F) Fr =
      Galois.FiniteField.geometricFrobenius 𝓀[P.F] ∧
    let L := CompletedField P.F
    let ρ := completedFieldAut P.F (Fr.restrictNormal (inertiaFixedField P.F))
    ∃ hρ : ∀ z : L, ρ z ∈ Set.range (algebraMap ↥𝒪[L] L) ↔ z ∈ Set.range (algebraMap ↥𝒪[L] L),
    ∃ (M M' : IntegralModel ↥𝒪[P.F] P.F P.J.group.toGrp)
      (N N' : IntegralModel ↥𝒪[P.F] P.F P.K.group.toGrp),
    P.ambient.IsNeutralModel (P.section₀ ≫ P.ν) P.generic_transfer M ∧
    P.ambient.IsSectionModel (P.section₀ ≫ P.ν) P.generic_transfer M' ∧
    P.endoscopic.IsNeutralModel P.section₀ P.generic N ∧
    P.endoscopic.IsSectionModel P.section₀ P.generic N' ∧
    ∃ (A : CosetFibre P.s M L ρ hρ) (B : CosetFibre P.t N L ρ hρ),
      (∃ (hM : M.IsSmooth) (_hc : GeometricallyConnected M.group.X.hom),
        A.HasKottwitzCoordinates P.J.torus.isTorus hM) ∧
    ∃ (U : A.FullFibre M') (V : B.FullFibre N'),
      0 < U.stable.re ∧ 0 < V.stable.re ∧
      (A.TrivialOnModel M' ξ ↔ ∃! χ, A.DescendsTo M' ξ χ) ∧
      letI : TopologicalSpace (rationalPoints P.J.group.toGrp) := rationalPointTopology P.F P.J.group.X
      letI : TopologicalSpace (rationalPoints P.K.group.toGrp) := rationalPointTopology P.F P.K.group.X
      letI : MeasurableSpace (rationalPoints P.J.group.toGrp) := borel _
      letI : MeasurableSpace (rationalPoints P.K.group.toGrp) := borel _
      (∃ (dt : pointMeasure P.J.group) (du : pointMeasure P.K.group),
        dt.IsHaarMeasure ∧ du.IsHaarMeasure ∧ P.Matching dt du) ∧
      ∀ (dt : pointMeasure P.J.group) (du : pointMeasure P.K.group) [dt.IsHaarMeasure] [du.IsHaarMeasure],
        P.Matching dt du →
        let v := (dt.real (M.integralPoints : Set (rationalPoints P.J.group.toGrp)) : ℂ)
        let w := (du.real (N.integralPoints : Set (rationalPoints P.K.group.toGrp)) : ℂ)
        v ≠ 0 ∧ w ≠ 0 ∧
        (P.Comparison ↔ ∃ χ, A.DescendsTo M' ξ χ ∧
          w * U.weighted χ = (Nat.card P.k : ℂ) ^ P.exponent * (v * V.stable))

end Langlands.Ngo
