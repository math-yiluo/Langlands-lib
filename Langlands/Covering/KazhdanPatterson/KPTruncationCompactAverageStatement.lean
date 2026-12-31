import Langlands.Global.AdelicCompactKernelAverage
import Langlands.Global.AdelicWavePacketTranslationReduction
import Langlands.Global.ArthurTruncation

noncomputable section
open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj
set_option autoImplicit false
namespace Langlands.KazhdanPatterson
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.Global
  Langlands.Global.AdelicGroupPoints Langlands.Global.ArthurTruncation
  Langlands.Global.ArthurParabolicSpaces
  Langlands.Automorphic.GroupSchemeFunctions

/-- Moving a compact average through convolution and Arthur truncation.
With a finite weight the resulting kernel is left finite at infinity. -/
def KPTruncationCompactAverageStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (d : ℕ) (_hs : SmoothOfRelativeDimension d G.X.hom)
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G) [Mono i.hom.hom.left]
    (ν : cocharacterLattice T) (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (_hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
    (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
    (hρ : Function.Bijective (restrictToTorus F i ν ∅))
    (L : Subgroup (InfiniteAdelicGroupPoints F G)) [CompactSpace L] [MeasurableSpace L] [BorelSpace L]
    (m : Measure L) [IsFiniteMeasure m] [m.IsMulLeftInvariant],
    (∀ k : L, ofInfinite F G k ∈ K) →
    ∀ (w : C(L, ℂ)) (u : AdelicGroupPoints F G → ℂ), IsAdelicTestFunction F G u →
    let a := leftCompactKernelAverage m w u
    IsAdelicTestFunction F G a ∧
    (FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : L => fun t => w (k⁻¹ * t))) →
      IsLeftFiniteTestFunction F G L a) ∧
    ∀ f : AdelicGroupPoints F G → ℂ, Continuous f → IsLeftInvariantUnder F G (rationalSubgroup F G) f →
    ∀ (Tp : V T) (x : AdelicGroupPoints F G),
    let Λ := truncation hG hi D hK hρ Tp
    let b := fun k : L => Λ (rightConvolution F G u f) (x * ofInfinite F G k)
    Continuous b ∧ Λ (rightConvolution F G a f) x = ∫ k, w k * b k ∂m

end Langlands.KazhdanPatterson
