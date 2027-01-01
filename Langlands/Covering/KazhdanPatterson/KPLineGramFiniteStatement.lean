import Langlands.Covering.KazhdanPatterson.KPRankTwoLineGram

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions Langlands.GroupScheme.RealTorusSpace
  Langlands.Global.ArthurParabolicSpaces Langlands.Global.ArthurTruncation RankTwoMoments

/-- Beyond a common threshold, a pair of smooth tests with finite left compact spans
reproduces finitely many diagonal line pairings at almost every real parameter. -/
def KPLineGramFiniteStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G) [Mono i.hom.hom.left]
    (ν : cocharacterLattice T) (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (_hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
    (J : ArthurTruncation.StandardIndex hG hi ν) (K : Subgroup (AdelicGroupPoints F G))
    (hK : ∀ S : ArthurTruncation.StandardIndex hG hi ν, IsIwasawaCompact (Standard.parabolicHom i ν S.roots) K)
    (_hk : IsMaximalCompactSubgroup F G K)
    (er : (Fin 1 → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) (Standard.parabolicHom i ν J.roots))
    (hρ : Function.Bijective (restrictToTorus F i ν ∅))
    (hK₀ : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
    (L : ∀ S : ArthurTruncation.StandardIndex hG hi ν, LeviChart hG hi S hK)
    (Z : CentreChart (F := F) (i := i)) (α : characterLattice T) (Y : V T),
    simpleRelativeRoots i ν = {α} → 0 < RealTorusSpace.eval T α Y →
    ∀ (N : ℕ) (rho : MatrixRepresentation G (Fin N)), 0 < N → IsClosedSubgroup rho →
    ∀ (I : Type) [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] (κ : ℝ)
    (E : I → ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots) → AdelicGroupPoints F G → ℂ),
    EisensteinLineExpansion hG er κ E → ∀ (u v : C_c(AdelicGroupPoints F G, ℂ)),
    IsAdelicTestFunction F G u → IsAdelicTestFunction F G v →
    let B := fun (a : C_c(AdelicGroupPoints F G, ℂ)) j x => rightConvolution F G a (E j x)
    let P := fun a b => lineGram hG hi D J hK er hρ hK₀ L Z Y (B a) (B b)
    let A := K.comap (ofInfinite F G).toMonoidHom
    ∃ R₀ : ℝ, ∀ S : Finset ℝ, (∀ R ∈ S, R₀ < R) → ∀ᵐ t ∂volume, ∀ j,
      ∃ a b : C_c(AdelicGroupPoints F G, ℂ),
        IsAdelicTestFunction F G a ∧ IsLeftFiniteTestFunction F G A a ∧
        IsAdelicTestFunction F G b ∧ IsLeftFiniteTestFunction F G A b ∧
        ∀ R ∈ S, P a b R j t = P u v R j t

end Langlands.KazhdanPatterson
