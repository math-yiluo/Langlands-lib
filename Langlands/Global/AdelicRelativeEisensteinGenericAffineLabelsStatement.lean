import Langlands.Global.AdelicRelativeBruhatExponentSigns
import Langlands.Global.AdelicRelativeEisensteinImaginaryContinuationStatement
import Langlands.Global.AdelicRelativeTruncatedInnerProductPolyExpStatement
import Langlands.Global.AdelicTruncatedEisensteinPairing
import Langlands.Global.AdelicEisensteinStandardizationReduction

/-! # Generic affine exponent labels for a relative Eisenstein series -/

noncomputable section

open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints Langlands.Analysis.Meromorphic
  ArthurTruncation ArthurParabolicSpaces

section Labels

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (D : RelativeRootReflectionData i)

local notation "Idx" => Langlands.Global.StandardIndex F G i ν
local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν

/-- For each `R ⊆ Q`, one affine list gives a polynomial-orbit expansion of the
constant term on an open dense set of imaginary parameters in the chart `e`.
The normalized offset is nonpositive on each relative fundamental coweight.
A zero real part implies variation along an imaginary parameter with zero
central component. -/
def HasRelativeEisensteinGenericAffineLabels (SQ : Finset (characterLattice T)) (I : Idx)
    (E : ComplexCharacterParameter F ((𝓕).P I) → AdelicGroupPoints F G → ℂ)
    {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F ((𝓕).P I))
    (a : ∀ R : Idx, (𝓕).AffineExponentLabels I R) : Prop :=
  ∀ R : Idx, R ≤ (𝓕).finsetIndex SQ →
    (∃ U : Set (Fin n → ℝ), IsOpen U ∧ Dense U ∧
      ∀ x ∈ U, let lam := imaginaryParameter F ((𝓕).P I) (e x)
        ∃ (v : Fin (a R).size → AdelicGroupPoints F G → ℂ) (m : ℕ),
          (∀ j, (𝓕).HasPolynomialOrbit R ((a R).label j lam) m (v j)) ∧
          (𝓕).constantTerm R (E lam) = ∑ j, v j) ∧
    HasRelativeAffineEdgeSigns hG hi hν D (SQ : Set (characterLattice T)) I R (a R)

end Labels

attribute [local instance] relativeImaginaryIsAffineHomLevi relativeImaginaryMonoSplit
  relativeImaginaryFintypeWeyl relativeImaginaryMonoRoot

set_option quotPrecheck false in
local notation "root[" sfam "," L "]" =>
  (⟨⟨(sfam).T, (sfam).i, (sfam).ν, (L).val, (sfam).f L⟩, (sfam).isCompatible L⟩ :
    ParabolicRootPresentation ((sfam).p L) ((sfam).l L) ((sfam).a L))

/-- The single-series constant-term and sign assertions used in the definedness
argument of Lapid's Proposition 5, on the Levi of a standard parabolic. -/
def RelativeEisensteinGenericAffineLabelsStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G) [Mono i.hom.hom.left]
    (ν : cocharacterLattice T) (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hν : IsGenericCocharacter i ν),
  letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let fam := StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
  ∀ (D : RelativeRootReflectionData i) (_hρ : Function.Bijective (restrictToTorus F i ν ∅))
    (K : Subgroup (AdelicGroupPoints F G)), IsMaximalCompactSubgroup F G K →
  ∀ (_hK₀ : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
    (hK : ∀ S : ArthurTruncation.StandardIndex hG hi ν,
      IsIwasawaCompact (Standard.parabolicHom i ν S.roots) K),
    (∀ (T₀ : CommGroupScheme (Spec (CommRingCat.of F))) (j : T₀ ⟶ T),
      AdelicSiegelFactors.IsSiegelAlgebraicSetup F G T i ν T₀ j →
        AdelicSiegelFactors.IsPositiveTorusCompatible F G T i ν T₀ j K) →
  ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth), IsClosedSubgroup rho → 0 < N →
  ∀ (SQ S : ArthurTruncation.StandardIndex hG hi ν) (hS : S.1 ⊆ SQ.1),
  let J := fam.finsetIndex SQ.1
  let I : Langlands.Global.StandardIndex F G i ν :=
    ⟨S.roots, fun _ hα => (mem_simpleFinset hG hi).mp (Finset.mem_powerset.mp S.2 hα)⟩
  let hIJ : I ≤ J := fun _ hα =>
    ⟨hS hα, (mem_simpleFinset hG hi).mp (Finset.mem_powerset.mp SQ.2 (hS hα))⟩
  ∀ ψ : AdelicGroupPoints F G → ℂ,
    IsSquareIntegrableInducedForm K (hK S).isCompact rho hsmooth hcalc
      (Standard.parabolicHom i ν S.roots) (Standard.unipotentToParabolic i ν S.roots)
      (Standard.leviToParabolic i ν S.roots) ψ →
  ∀ (t : StandardParabolicFamily.NestedLeviParabolic fam I J)
    (E : ComplexCharacterParameter F (fam.P I) → AdelicGroupPoints F G → ℂ)
    (DE : Set (ComplexCharacterParameter F (fam.P I))),
    (∀ {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (fam.P I)),
      IsOpen ((imaginaryParameter F (fam.P I) ∘ e) ⁻¹' DE) ∧
        Dense ((imaginaryParameter F (fam.P I) ∘ e) ⁻¹' DE)) →
    (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) DE) →
    (∃ B : ℝ, ∀ lam : ComplexCharacterParameter F (fam.P I),
      (root[fam.intrinsicStandardFamily J, fam.intrinsicStandardIndex J I hIJ]).IsRegularParameter
          ((fam.intrinsicStandardFamily J).isCompatible
            (fam.intrinsicStandardIndex J I hIJ)).splitComponent.1.isSplitSubtorus.1
          fam.maximalSplit.isSplitSubtorus.1 B (fam.intrinsicNestedParameterEquiv hIJ lam) →
        t.HasSummableRelativeSeries ((hK S).parameterTwist ψ lam) ∧
        E lam = t.relativeEisensteinSeries ((hK S).parameterTwist ψ lam)) →
    (∀ x : RealCharacterParameter F (fam.P I),
      imaginaryParameter F (fam.P I) x ∈ DE →
      fam.IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho J
        (E (imaginaryParameter F (fam.P I) x))) →
  ∀ (n : ℕ) (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (fam.P I)),
    ∃ a : ∀ R : Langlands.Global.StandardIndex F G i ν, fam.AffineExponentLabels I R,
      HasRelativeEisensteinGenericAffineLabels hG hi hν D SQ.1 I E e a

end Langlands.Global
