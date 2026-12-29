import Langlands.Global.AdelicLeviPairingKernelOfFunctions

/-! # Absolute convergence of a partly truncated pairing on a norm-one Levi -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ENNReal Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.GroupScheme.RealTorusSpace Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global.ArthurTruncation Langlands.Global.ArthurParabolicSpaces

namespace Langlands.Stabilization.Spectral

/-- With only the first form relatively truncated, the zero-twist kernel
is absolutely integrable on a rational relative parabolic fundamental
domain in the norm-one Levi. One threshold works for all proper inclusions
and both forms, with the ambient data fixed. -/
def MixedLeviCutoffStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G) [Mono i.hom.hom.left]
    (ν : cocharacterLattice T) (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i),
  ∀ hν : IsGenericCocharacter i ν,
  letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  ∀ (D : RelativeRootReflectionData i) (hρ : Function.Bijective (restrictToTorus F i ν ∅))
    (K : Subgroup (AdelicGroupPoints F G)),
    IsMaximalCompactSubgroup F G K →
  ∀ (hK₀ : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
    (_hK : ∀ S : ArthurTruncation.StandardIndex hG hi ν,
      IsIwasawaCompact (Standard.parabolicHom i ν S.roots) K),
    (∀ (T₀ : CommGroupScheme (Spec (CommRingCat.of F))) (j : T₀ ⟶ T),
      AdelicSiegelFactors.IsSiegelAlgebraicSetup F G T i ν T₀ j →
        AdelicSiegelFactors.IsPositiveTorusCompatible F G T i ν T₀ j K) →
  ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth),
    IsClosedSubgroup rho →
  ∃ c₀ : ℝ,
  let fam := StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
  ∀ (SQ SR : Finset (characterLattice T)), SQ ⊆ simpleFinset ν hG hi → SR ⊂ SQ →
  let Q := fam.finsetIndex SQ
  ∀ (hle : fam.finsetIndex SR ≤ Q) (φ ψ : AdelicGroupPoints F G → ℂ),
    IsSquareIntegrableInducedForm K hK₀.isCompact rho hsmooth hcalc
      (fam.p Q) (fam.iU Q) (fam.l Q) φ →
    IsSquareIntegrableInducedForm K hK₀.isCompact rho hsmooth hcalc
      (fam.p Q) (fam.iU Q) (fam.l Q) ψ →
  ∀ Tp : V T, (∀ α ∈ simpleRelativeRoots i ν, c₀ < eval T α Tp) →
    let R := fam.intrinsicStandardIndex Q (fam.finsetIndex SR) hle
    let p := (fam.intrinsicStandardFamily Q).p R
    (∫⁻ n in LeftCosetSpace.fundamentalDomain (parabolicRationalNormOneSubgroup p)
        (isDiscrete_parabolicRationalNormOneSubgroup p),
      ‖leviPairingKernelOf hG hi D hK₀ hρ SR SQ Tp 0
        (relativeTruncation hG hi D hK₀ hρ SR Tp φ) ψ
        (AdelicGroupPoints.map F (fam.M Q) G (fam.l Q ≫ fam.p Q) n.val) 1‖ₑ ∂Measure.haar) < ∞

end Langlands.Stabilization.Spectral
