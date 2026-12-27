import Langlands.Ngo.OrdinarySingleCount
import Langlands.Ngo.KostantModels

/-! # One finite count using the two neutral section models -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open CategoryTheory AlgebraicGeometry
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
  (N : IntegralModel ↥𝒪[F] F J.group.toGrp)

/-- A smooth relative identity component of the integral section model,
with the generic identification and the integral conjugation law. -/
def IsNeutralModel : Prop :=
  ∃ (hf : IsAffineHom K.pair.centralizer.X.hom) (hs : Smooth K.pair.centralizer.X.hom)
    (φ : N.Hom (K.sectionModel a ha hf hs) (𝟙 _)),
    IsRelativeIdentityComponent (K.sectionModel a ha hf hs).group φ.hom ∧
    N.IsSmooth ∧ GeometricallyConnected N.group.X.hom ∧
    ∀ (L : Type u) [Field L] [ValuativeRel L] [Algebra F L] [ValuativeExtension F L],
      IntegralConjugation s N L

end KostantOrbit

theorem OrdinaryPair.generic_transfer (P : OrdinaryPair.{u,i,y}) :
    (P.c ≫ P.ν).left = Spec.algebraMap ↥𝒪[P.F] P.F ≫ (P.section₀ ≫ P.ν).left := by
  rw [Over.comp_left, P.generic, Category.assoc, Over.comp_left]

/-- The ordinary comparison reduces to one finite twisted mass equality on
neutral models of the two regular centralizers. -/
def OrdinaryCountStatement : Prop :=
  ∀ P : OrdinaryPair.{u,i,y},
    ∃ (M : IntegralModel ↥𝒪[P.F] P.F P.J.group.toGrp) (N : IntegralModel ↥𝒪[P.F] P.F P.K.group.toGrp),
    P.ambient.IsNeutralModel (P.section₀ ≫ P.ν) P.generic_transfer M ∧
    P.endoscopic.IsNeutralModel P.section₀ P.generic N ∧
    Nonempty (P.s.L ≃ₐ[P.F] SeparableClosure P.F) ∧
    ∃ ξ, (∀ (e : P.s.L ≃ₐ[P.F] SeparableClosure P.F) ψ, P.IsCompletedParameter e ψ ↔ ψ = ξ) ∧
    ∃ i : P.J.group.toGrp ≅ P.K.group.toGrp, Cameral.MatchesTori P.framed P.J P.K i.hom ∧
    ∃ Fr : Gal(SeparableClosure P.F/P.F),
    LocalGalois.SepClosed.absoluteResidueHom P.F (SeparableClosure P.F) Fr =
      Galois.FiniteField.geometricFrobenius 𝓀[P.F] ∧
    let L := CompletedField P.F
    let ρ := completedFieldAut P.F (Fr.restrictNormal (inertiaFixedField P.F))
    ∃ hρ : ∀ z : L, ρ z ∈ Set.range (algebraMap ↥𝒪[L] L) ↔ z ∈ Set.range (algebraMap ↥𝒪[L] L),
    let U := M.integralPoints
    let V := N.integralPoints.comap (rationalPoints.map i.hom)
    0 < U.relIndex V ∧ 0 < V.relIndex U ∧
    ∃ (A : CosetFibre P.s M L ρ hρ) (B : CosetFibre P.t N L ρ hρ),
      ∃ (h : GroupoidCardinality.IsFinite A.twists) (g : GroupoidCardinality.IsFinite B.twists),
        0 < (stableCard h).re ∧ 0 < (stableCard g).re ∧
        (P.Comparison ↔ (U.relIndex V : ℂ) * A.weighted h ξ =
          (Nat.card P.k : ℂ) ^ P.exponent * ((V.relIndex U : ℂ) * stableCard g))

end Langlands.Ngo
