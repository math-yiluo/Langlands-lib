import Langlands.Covering.KazhdanPatterson.KPTruncationCompactAverageStatement
import Langlands.Global.AdelicNormOneCuspidalPairing
import Langlands.Global.AdelicMaximalCompactFactors

noncomputable section
open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj
set_option autoImplicit false
namespace Langlands.KazhdanPatterson
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.Global
  Langlands.Global.AdelicGroupPoints Langlands.Global.ArthurTruncation
  Langlands.Global.ArthurParabolicSpaces
  Langlands.Automorphic.GroupSchemeFunctions

/-- Reproduce finitely many truncated inner products of right convolutions
by tests with finite left translate span at infinity. -/
def KPTruncatedGramFiniteStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (d : ℕ) (_hs : SmoothOfRelativeDimension d G.X.hom)
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G) [Mono i.hom.hom.left]
    (ν : cocharacterLattice T) (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (_hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
    (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
    (hρ : Function.Bijective (restrictToTorus F i ν ∅))
    (_hk : IsMaximalCompactSubgroup F G K)
    (f : AdelicGroupPoints F G → ℂ), Continuous f → IsLeftInvariantUnder F G (rationalSubgroup F G) f →
    ∀ (I : Type) [Finite I] (p : I → V T) (u v : AdelicGroupPoints F G → ℂ),
    IsAdelicTestFunction F G u → IsAdelicTestFunction F G v →
    let L := K.comap (ofInfinite F G).toMonoidHom
    let M := normOneRationalQuotientHaarMeasure F G
    let B := fun a j => normOneRationalRestriction
      (truncation hG hi D hK hρ (p j) (rightConvolution F G a f))
    (∀ j, MemLp (B u j) 2 M) → (∀ j, MemLp (B v j) 2 M) →
    ∃ u' v' : AdelicGroupPoints F G → ℂ,
      IsAdelicTestFunction F G u' ∧ IsLeftFiniteTestFunction F G L u' ∧
      IsAdelicTestFunction F G v' ∧ IsLeftFiniteTestFunction F G L v' ∧ ∀ j,
        (∫ x, B u' j x * (starRingEnd ℂ) (B v' j x) ∂M) = ∫ x, B u j x * (starRingEnd ℂ) (B v j x) ∂M

end Langlands.KazhdanPatterson
