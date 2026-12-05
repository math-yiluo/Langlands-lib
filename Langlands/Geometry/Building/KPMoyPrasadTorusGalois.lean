import Langlands.Geometry.Building.KPUnramifiedMoyPrasadQuotientStatements
import Langlands.Geometry.Building.KPWeaklyInducedTorus
import Langlands.Geometry.Building.TorusFiltration.GaloisStability
import Langlands.Geometry.Building.TorusFiltration.WeaklyInducedMoyPrasadGaloisStatement
import Langlands.GroupScheme.IntegralModel.DescendedCokernelEvaluation

/-! # Coefficient conjugation on a torus isomorphic to the base change of a torus over `F` -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "K" => inertiaFixedField F
local notation "O" => fixedFieldIntegers F

/-- `Lie.baseChangeGaloisEquiv_target` on the tangent spaces of the base changes, in the form
used by `genericLie_map_baseChange_galoisConjugate`. -/
private theorem targetMapLinear_baseChangeGaloisEquiv
    {G Q : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom Q.X.hom]
    (q : G ⟶ Q) (σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F)
    (X : Additive (lieKernel (baseChanged F (inertiaFixedField F) G) (inertiaFixedField F))) :
    Lie.targetMapLinear ((GroupScheme.baseChange (baseMap F (inertiaFixedField F))).map q)
        (inertiaFixedField F) (Lie.baseChangeGaloisEquiv F (inertiaFixedField F) G σ X) =
      Lie.baseChangeGaloisEquiv F (inertiaFixedField F) Q σ
        (Lie.targetMapLinear ((GroupScheme.baseChange (baseMap F (inertiaFixedField F))).map q)
          (inertiaFixedField F) X) :=
  Lie.baseChangeGaloisEquiv_target F (inertiaFixedField F) q σ X

set_option backward.isDefEq.respectTransparency false in
/-- Coefficient conjugation commutes with the differential of the base change of a
homomorphism defined over `F`. -/
theorem genericLie_map_baseChange_galoisConjugate
    {G Q : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom Q.X.hom]
    (q : G ⟶ Q) (σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F)
    (X : GenericLie (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G)) :
    GenericLie.map (fixedFieldIntegers F)
        ((GroupScheme.baseChange (baseMap F (inertiaFixedField F))).map q)
        (genericLieGaloisConjugate G σ X) =
      genericLieGaloisConjugate Q σ
        (GenericLie.map (fixedFieldIntegers F)
          ((GroupScheme.baseChange (baseMap F (inertiaFixedField F))).map q) X) :=
  targetMapLinear_baseChangeGaloisEquiv q σ X

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 400000 in
/-- Naturality of the weakly induced comparison on representatives: if the classes of `z` and
`X` correspond, so do the classes of their images under a homomorphism of tori. -/
theorem minimalCongruentMoyPrasadOfWeaklyInduced_map_mk
    {T V : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))}
    [IsAffine T.X.left] [IsAffine V.X.left] (hT : IsTorus T.toGrp) (hV : IsTorus V.toGrp)
    (hWeak : IsWeaklyInducedTorus F T) (hWeakV : IsWeaklyInducedTorus F V) (f : T ⟶ V)
    {r s : ℝ≥0} (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 2 * r)
    (z : minimalCongruentPoints F T hT r) (X : minimalCongruentLie F T hT r)
    (hzX : minimalCongruentMoyPrasadOfWeaklyInduced F T hT r s hr hrs hs hWeak
      (QuotientGroup.mk z) = Multiplicative.ofAdd (Submodule.Quotient.mk X)) :
    minimalCongruentMoyPrasadOfWeaklyInduced F V hV r s hr hrs hs hWeakV
        (QuotientGroup.mk (minimalCongruentPointsMap F hT hV f r z)) =
      Multiplicative.ofAdd (Submodule.Quotient.mk
        ⟨GenericLie.map (fixedFieldIntegers F) (CommGroupScheme.groupHom f) X.val,
          map_minimalCongruentLie_le F T hT hV f r (Submodule.mem_map_of_mem X.2)⟩) :=
  (minimalCongruentMoyPrasadOfWeaklyInduced_natural F T hT r s hr hrs hs hV hWeak hWeakV f
    (QuotientGroup.mk z)).trans
    (congrArg (fun y => Multiplicative.ofAdd
      (minimalCongruentLieQuotientMap F hT hV f r s (Multiplicative.toAdd y))) hzX)

variable {T : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffine T.X.left]
  {hT : IsTorus T.toGrp}
  {S : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine S.X.left]
  [IsAffine (torusUnramifiedBaseChange F S).X.left] (hS : IsTorus S.toGrp)
  (q : T.toGrp ≅ (torusUnramifiedBaseChange F S).toGrp)

local notation "TS" => torusUnramifiedBaseChange F S

/-- Coefficient conjugation of a point of `T`, transported along `q`. -/
def torusConjugate (σ : K ≃ₐ[F] K) (z : rationalPoints T.toGrp) : rationalPoints T.toGrp :=
  rationalPoints.map q.inv (rationalConjugate F K S.toGrp σ (rationalPoints.map q.hom z))

/-- Coefficient conjugation of a tangent of `T`, transported along `q`. -/
def torusLieConjugate (σ : K ≃ₐ[F] K) (X : GenericLie O T.toGrp) : GenericLie O T.toGrp :=
  GenericLie.map O q.inv (genericLieGaloisConjugate S.toGrp σ (GenericLie.map O q.hom X))

omit [IsAffine S.X.left] in
include hS in
/-- The transported coefficient conjugation preserves the minimal congruent points. -/
theorem torusConjugate_mem (σ : K ≃ₐ[F] K) {r : ℝ≥0} {z : rationalPoints T.toGrp}
    (hz : z ∈ minimalCongruentPoints F T hT r) :
    torusConjugate q σ z ∈ minimalCongruentPoints F T hT r := by
  have h1 := minimalCongruentFunctoriality F T TS hT hS.baseChange
    (Additive.ofMul q.hom : T ⟶ TS) r (Subgroup.mem_map_of_mem _ hz)
  have h2 := minimalCongruentGaloisStable F S hS r σ _ h1
  exact minimalCongruentFunctoriality F TS T hS.baseChange hT
    (Additive.ofMul q.inv : TS ⟶ T) r (Subgroup.mem_map_of_mem _ h2)

include hS in
set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 8000 in
/-- **Coefficient equivariance of the weakly induced torus comparison, transported.** Assume
the comparison of Proposition B.6.9 for weakly induced unramified base changes of tori over
`F` commutes with coefficient conjugation. If a weakly induced torus over `K` is isomorphic
to such a base change, its comparison commutes with the transported coefficient
conjugation. -/
theorem minimalCongruentMoyPrasadOfWeaklyInduced_torusConjugate
    (hGal : WeaklyInducedMoyPrasadGaloisStatement.{u})
    (hWeak : IsWeaklyInducedTorus F T) {r s : ℝ≥0} (hr : 0 < r) (hrs : r ≤ s)
    (hs : s ≤ 2 * r) (σ : K ≃ₐ[F] K)
    (z : minimalCongruentPoints F T hT r) (X : minimalCongruentLie F T hT r)
    (hzX : minimalCongruentMoyPrasadOfWeaklyInduced F T hT r s hr hrs hs hWeak
      (QuotientGroup.mk z) = Multiplicative.ofAdd (Submodule.Quotient.mk X)) :
    ∃ hX : torusLieConjugate q σ X.val ∈ minimalCongruentLie F T hT r,
      minimalCongruentMoyPrasadOfWeaklyInduced F T hT r s hr hrs hs hWeak
          (QuotientGroup.mk ⟨_, torusConjugate_mem hS q σ z.2⟩) =
        Multiplicative.ofAdd (Submodule.Quotient.mk ⟨_, hX⟩) := by
  have hTS : IsTorus (TS).toGrp := hS.baseChange
  have hWeakS : IsWeaklyInducedTorus F TS := IsWeaklyInducedTorus.of_iso F q.symm hWeak
  let f : T ⟶ TS := Additive.ofMul q.hom
  let f' : TS ⟶ T := Additive.ofMul q.inv
  -- Transport the matching classes to the base change of `S`.
  have h1 := minimalCongruentMoyPrasadOfWeaklyInduced_map_mk (T := T) (V := TS) hT hTS hWeak
    hWeakS f hr hrs hs z X hzX
  -- Conjugate there. The statement's torus proof differs from `hTS` only as a proof term, so
  -- the premises are matched at reducible transparency.
  have hG := hGal F S hS hWeakS r s hr hrs hs σ _ _ (by with_reducible exact h1)
  refine hG.elim fun hg h2 => ?_
  refine h2.elim fun hX' h3 => ?_
  -- Transport back along the inverse isomorphism.
  have h4 := minimalCongruentMoyPrasadOfWeaklyInduced_map_mk (T := TS) (V := T) hTS hT hWeakS
    hWeak f' hr hrs hs _ _ (by with_reducible exact h3)
  exact ⟨_, h4⟩

end Langlands.Geometry.Building
