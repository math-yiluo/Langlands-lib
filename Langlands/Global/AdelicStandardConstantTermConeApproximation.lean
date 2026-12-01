import Langlands.Global.AdelicFullSourceRelativeExpansion
import Langlands.Global.AdelicStandardWeakRemainderAssembly
import Langlands.Global.AdelicConstantTermConeApproximation

/-! # Constant-term cone approximation for a standard pair with compatible compact -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj NNReal

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions
  Langlands.Analysis.Meromorphic AdelicSiegelFactors
  Langlands.Group.RelativeWeylIndexing Langlands.Aubert.General.RationalPointFamily

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {I J : StandardIndex F G fam.i fam.ν}
  [Fintype (relativeWeylGroup fam.i)]
  {K : Subgroup (AdelicGroupPoints F G)}
  (hKI : IsIwasawaCompact (fam.p I) K)
  (hKmin : IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) K)
  (hKJ : IsIwasawaCompact (fam.p J) K)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hsmooth : SmoothOfRelativeDimension d G.X.hom)

local instance : Mono fam.i.hom.hom.left := fam.maximalSplit.isSplitSubtorus.mono
local instance : ∀ L, Mono (CommGroupScheme.groupHom (fam.f L)).hom.hom.left :=
  fun L => (fam.rootPresentation L).mono_groupHom_f

local notation "r" => fam.rootPresentation I
set_option quotPrecheck false in
local notation "hA" => (fam.isCompatible I).splitComponent.1.1.1
set_option quotPrecheck false in
local notation "hT" => fam.maximalSplit.isSplitSubtorus.1
local notation "Param" => ComplexCharacterParameter F (fam.P I)
local notation "RealParam" => RealCharacterParameter F (fam.P I)
local notation "GA" => AdelicGroupPoints F G
local notation "Fun" => GA → ℂ
local notation "calc" => adelicDifferentialCommutator_of_smooth F G hsmooth

set_option maxHeartbeats 1800000 in
/-- The cone approximation of the ordinary constant term for a standard pair
whose compact has maximal intersections with the standard Levis, assuming
the continuation, intertwining, exponent and growth inputs. -/
def StandardConstantTermConeApproximationStatement : Prop :=
  IntertwiningSquareIntegrableExpansionStatement → EisensteinImaginaryContinuationStatement →
  EisensteinUniformTemperednessStatement → EisensteinJointRootHyperplaneStatement.{0} →
  AdelicAutomorphicExponentDecompositionStatement → SquareIntegrableConstantTermExponentSignsStatement →
  IsMaximalCompactSubgroup F G K →
  (∀ L, IsMaximalCompactSubgroup F (fam.M L)
    (K.comap (map F (fam.M L) G (fam.l L ≫ fam.p L)).toMonoidHom)) →
  IsClosedSubgroup rho →
  ∀ (φ : Fun), IsSquareIntegrableInducedForm K hKI.isCompact rho hsmooth calc
    (fam.p I) (fam.iU I) (fam.l I) φ →
  ∀ (E : Param → Fun) (DE : Set Param),
    Set.range (imaginaryParameter F (fam.P I)) ⊆ DE →
    (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) DE) →
    (∃ R, ∀ lam, (r).IsRegularParameter hA hT R lam → E lam = hKI.eisensteinSeries φ lam) →
    ∀ {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealParam) (C : Set (Fin n → ℝ)), IsCompact C →
      ∀ (T₀ : CommGroupScheme (Spec (CommRingCat.of F))) (j : T₀ ⟶ fam.T),
        IsSiegelAlgebraicSetup F G fam.T fam.i fam.ν T₀ j →
        (∃ α ∈ simpleRelativeRoots fam.i fam.ν, α ∉ J.val) →
        ∀ (δ : ℝ), 0 < δ → ∀ (t : ℝ≥0ˣ) (Ω : Set GA), IsCompact Ω →
          HasConstantTermConeApproximation (i := fam.i) (ν := fam.ν) hKJ j rho C J.val δ t Ω
            (fun x => fam.constantTerm J (E (imaginaryParameter F (fam.P I) (e x))))

include hKmin in
set_option maxHeartbeats 4100000 in
theorem standardConstantTermConeApproximation :
    fam.StandardConstantTermConeApproximationStatement hKI hKJ rho hsmooth := by
  classical
  intro hExpansion hCont hTemp hJoint hDec hSign hKmax hKLevi hrho φ hφ E DE hDE hE hreg
    n e C hC T₀ j hsetup hJproper δ hδ t Ω hΩ
  let b := (fam.nonempty_standardBruhatConstantTermData I J).some
  obtain ⟨k, cell, ψ, c, S, D, hDDE, hD, hDopen, hc, hS, hSreg, hSbound⟩ :=
    b.fullSourceRelativeExpansion hKI hKmin rho hsmooth
      hExpansion hCont hTemp hKmax hKLevi hrho φ hφ E DE hDE hE hreg
  have hE' (g : GA) : IsMeromorphicInCoordinatesOn (fun lam => E lam g) D :=
    (hE g).congr_mono hDopen hDDE (fun _ _ => rfl)
  have ht : (0 : ℝ≥0) < (t : ℝ≥0) := (Units.ne_zero t).bot_lt
  let t' : ℝ≥0ˣ := Units.mk0 (min (t : ℝ≥0) 1) (lt_min ht one_pos).ne'
  have ht't : t' ≤ t := Units.val_le_val.mp (min_le_left _ _)
  have ht'1 : t' ≤ 1 := Units.val_le_val.mp (min_le_right _ _)
  rw [Subsingleton.elim (Subtype.fintype (fun w : b.Index => b.sourceIndex w ≠ I))
    b.instFintypeProperSourceIndex] at hSreg
  obtain ⟨ε, m, B, V, L, hε, hc', hL, hshift, hcont, hΦ, hcent, hpoly, hcone⟩ :=
    b.standardWeakRemainderAssembly hKmin hKJ rho hsmooth (r) hA hT j
      hDec hSign hTemp hJoint hKI hKmax hKLevi hrho φ hφ E D hD hE' hreg hsetup δ hδ
      n e C hC t' Ω hΩ k cell ψ c S hc hS hSreg (hSbound e C hC T₀ j hsetup t' Ω hΩ)
  exact HasConstantTermConeApproximation.of_coneShift hKJ j rho C J.val δ t Ω
    fam.connectedReductive hsetup J.property hJproper hδ hΩ ht't ht'1
    (fun q x => c q (imaginaryParameter F (fam.P I) (e x))) V L
    (fun q x => S q (imaginaryParameter F (fam.P I) (e x)))
    hε hc' hL hshift hcont hΦ ⟨hcent, hpoly, hcone⟩

end Langlands.Global.StandardParabolicFamily
