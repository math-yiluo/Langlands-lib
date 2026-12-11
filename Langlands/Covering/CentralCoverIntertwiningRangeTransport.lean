import Langlands.Covering.CentralCoverEisensteinSeries
import Langlands.Global.AdelicEisensteinParabolicRangeTransport

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions

universe u v

variable {F : Type u} [Field F] [NumberField F]
  {G P P' U U' V V' : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine P.X.left] [IsAffine P'.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {p' : P' ⟶ G} [IsClosedImmersion p'.hom.hom.left]
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K) (hK' : IsIwasawaCompact p' K)
  {E : Type v} [Group E] (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E)

/-- The parameter twist of a covering section depends only on the represented inclusion
of the parabolic, with the parameter restricted along the change of presentation. -/
theorem coverParameterTwist_restrict_of_comp_eq (f : P' ⟶ P) (hf : f ≫ p = p')
    (φ : E → ℂ) (lam : ComplexCharacterParameter F P) :
    parameterTwist hK π φ lam = parameterTwist hK' π φ (parameterRestrict f lam) := by
  funext e
  have h := congrFun (hK.parameterTwist_restrict_of_comp_eq hK' f hf (fun _ => 1) lam) (π e)
  simp only [AdelicGroupPoints.IsIwasawaCompact.parameterTwist, one_mul] at h
  exact congrArg (fun z => φ e * z) h

variable [LocallyOfFiniteType G.X.hom] [IsAffine V.X.left] [IsAffine V'.X.left]
  (iU : U ⟶ P) (iU' : U' ⟶ P') (j : V ⟶ G) (j' : V' ⟶ G)
  [IsClosedImmersion j.hom.hom.left] [IsClosedImmersion j'.hom.hom.left]
  (lift : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j) →* E)
  (lift' : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j') →* E)
  (n : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)

omit [IsAffine P.X.left] [IsAffine P'.X.left]
  [IsClosedImmersion p.hom.hom.left] [IsClosedImmersion p'.hom.hom.left] in
/-- Equal represented radicals and compatible lifts identify the covering quotient
integrals when the two twists coincide. -/
def CoverIntertwiningIntegralRangeTransportStatement : Prop :=
  SubgroupFunctor.range (iU ≫ p) = SubgroupFunctor.range (iU' ≫ p') →
  SubgroupFunctor.range j = SubgroupFunctor.range j' →
  (∀ a a', a.val = a'.val → lift a = lift' a') →
  ∀ (φ : E → ℂ) (lam : ComplexCharacterParameter F P) (lam' : ComplexCharacterParameter F P'),
    parameterTwist hK π φ lam = parameterTwist hK' π φ lam' →
    intertwiningIntegral hK π σ iU j lift n φ lam = intertwiningIntegral hK' π σ iU' j' lift' n φ lam'

omit [IsAffine P.X.left] [IsAffine P'.X.left]
  [IsClosedImmersion p.hom.hom.left] [IsClosedImmersion p'.hom.hom.left] in
theorem coverIntertwiningIntegralRangeTransport : CoverIntertwiningIntegralRangeTransportStatement
    hK hK' π σ iU iU' j j' lift lift' n := by
  intro hU hV hLift φ lam lam' hTwist
  let wA := innerAdelicPoint F G n
  let integrate (A B : G.SubgroupFunctor)
      (hB : IsClosed (AdelicSubgroupPoints.adelicPoints F G B : Set (AdelicGroupPoints F G)))
      (l : AdelicSubgroupPoints.adelicPoints F G B →* E) (f : E → ℂ) (g : E) : ℂ :=
    let : IsClosed (AdelicSubgroupPoints.adelicPoints F G B : Set (AdelicGroupPoints F G)) := hB
    let S := AdelicSubgroupPoints.rationalSubgroup F G B ⊓
      (AdelicSubgroupPoints.adelicPoints F G A).comap
        ((MulAut.conj wA⁻¹).toMonoidHom.comp (AdelicSubgroupPoints.adelicPoints F G B).subtype)
    let hS : _root_.IsDiscrete (S : Set (AdelicSubgroupPoints.adelicPoints F G B)) :=
      (AdelicSubgroupPoints.isDiscrete_rationalSubgroup F G B).mono inf_le_left
    ∫ x : LeftCosetSpace S, f ((σ (rationalInnerPoint F G n))⁻¹ * l (Quotient.out x) * g)
      ∂LeftCosetSpace.discreteQuotientMeasure S hS (AdelicSubgroupPoints.normalizedHaarMeasure F G B)
  have heq {A A' B B' : G.SubgroupFunctor} (hA : A = A') (hB : B = B')
      (hClosed : IsClosed (AdelicSubgroupPoints.adelicPoints F G B : Set (AdelicGroupPoints F G)))
      (hClosed' : IsClosed (AdelicSubgroupPoints.adelicPoints F G B' : Set (AdelicGroupPoints F G)))
      (l : AdelicSubgroupPoints.adelicPoints F G B →* E)
      (l' : AdelicSubgroupPoints.adelicPoints F G B' →* E)
      (hl : ∀ a a', a.val = a'.val → l a = l' a') {f f' : E → ℂ} (hf : f = f') (g : E) :
      integrate A B hClosed l f g = integrate A' B' hClosed' l' f' g := by
    subst A' B' f'
    have hl' : l = l' := MonoidHom.ext fun x => hl x x rfl
    subst l'
    rfl
  funext g
  exact heq hU hV (AdelicSubgroupPoints.isClosed_adelicPoints_range F G j)
    (AdelicSubgroupPoints.isClosed_adelicPoints_range F G j') lift lift' hLift hTwist g

end Langlands.Covering.CentralCover
