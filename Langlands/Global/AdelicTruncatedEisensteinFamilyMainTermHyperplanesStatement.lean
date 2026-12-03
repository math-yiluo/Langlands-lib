import Langlands.Global.AdelicNestedProjectedCoroots
import Langlands.Global.AdelicTruncatedEisensteinAsymptoticsStatement
import Langlands.GroupScheme.Rational.RelativeCentralDirections

/-! # Denominator hyperplanes on the locus of equal central components -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints ArthurTruncation ArthurParabolicSpaces

/-- For imaginary parameters with equal ambient central components, a projected coroot
factor in the main-term calculation has a closed zero trace with dense complement.
A Weyl conjugation on the first inducing parameter suffices. -/
def LocalTruncatedEisensteinFamilyMainTermHyperplanesStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
    {ν : cocharacterLattice T}
    (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (_hν : IsGenericCocharacter i ν)
    (D : RelativeRootReflectionData i)
    {J J' S S' SQ : Set (characterLattice T)} (_hJ : J ⊆ simpleRelativeRoots i ν)
    (_hS : S ⊆ SQ) (_hSQ : SQ ⊆ simpleRelativeRoots i ν)
    (_hlJ : IsRationalLeviSubgroup (Standard.leviToParabolic i ν J))
    (_hlS : IsRationalLeviSubgroup (Standard.leviToParabolic i ν S))
    (π : Standard.parabolicScheme i ν S ⟶ Standard.leviScheme i ν S)
    (_hπ : Standard.leviToParabolic i ν S ≫ π = 𝟙 (Standard.leviScheme i ν S))
    (π' : Standard.parabolicScheme i ν S' ⟶ Standard.leviScheme i ν S')
    {w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X}
    {c : Standard.leviScheme i ν S ⟶ Standard.leviScheme i ν J}
    (_hw : IsWeylConjugation (Standard.parabolicHom i ν J) (Standard.leviToParabolic i ν J)
      (Standard.parabolicHom i ν S) (Standard.leviToParabolic i ν S) w c)
    (c' : Standard.leviScheme i ν S' ⟶ Standard.leviScheme i ν J')
    {n n' : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν J))
    (e' : (Fin n' → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν J'))
    {α : characterLattice T} (_hα : α ∈ simpleRelativeRoots i ν) (_hαQ : α ∉ SQ),
    let H := ArthurRelative.levelProjection hG hi ν D SQ (corootVector D α)
    let Y : Set ((Fin n → ℝ) × (Fin n' → ℝ)) :=
      {x | restrictToTorus F i ν J (e x.1) - restrictToTorus F i ν J' (e' x.2) ∈
        relativeRootSpanReal i}
    let Z : Set ((Fin n → ℝ) × (Fin n' → ℝ)) :=
      {x | complexParameterPairing F (Standard.parabolicScheme i ν S)
          (weylParameter (Standard.leviToParabolic i ν J) c π (imaginaryParameter F _ (e x.1)))
          (toCharacterDual F i ν S H) +
        (starRingEnd ℂ) (complexParameterPairing F (Standard.parabolicScheme i ν S')
          (weylParameter (Standard.leviToParabolic i ν J') c' π'
            (imaginaryParameter F _ (e' x.2)))
          (toCharacterDual F i ν S' H)) = 0}
    IsClosed (Y ∩ Z) ∧ Y ⊆ closure (Y \ Z)

end Langlands.Global
