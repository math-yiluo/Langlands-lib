import Langlands.Global.AdelicEqualLeviBruhatPieces
import Langlands.Global.AdelicIntertwiningSquareIntegrableExpansionStatement
import Langlands.Global.AdelicEisensteinRegularComparisonPassage
import Langlands.Global.AdelicTwistedConvolution

/-! # Finite inducing families for continued equal-Levi Bruhat terms -/

noncomputable section

open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily.StandardBruhatConstantTermData

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {I J : StandardIndex F G fam.i fam.ν}
  (b : StandardBruhatConstantTermData fam I J)
  {K : Subgroup (AdelicGroupPoints F G)}
  (hKmin : IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) K)
  (hKI : IsIwasawaCompact (fam.p I) K) (hKJ : IsIwasawaCompact (fam.p J) K)
  (r : ParabolicRootPresentation (fam.p I) (fam.l I) (fam.a I))
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus (fam.A I).toGrp) (hT : IsSplitTorus r.data.T.toGrp)

local notation "Fun" => (AdelicGroupPoints F G → ℂ)
local notation "Parameter" => ComplexCharacterParameter F (fam.P I)
local notation "Imaginary" => range (imaginaryParameter F (fam.P I))

attribute [local instance] isClosedImmersion_p closedU

set_option maxHeartbeats 1300000 in
private theorem eq_twistedSum_on_imaginary {term : Parameter → Fun} {D S : Set Parameter}
    (hD : Imaginary ⊆ D) (hTerm : ∀ g, IsMeromorphicInCoordinatesOn (fun lam => term lam g) D)
    (L : Parameter →ₗ[ℂ] ComplexCharacterParameter F (fam.P J)) {k : ℕ}
    (vector : Fin k → Fun) (coeff : Fin k → Parameter → ℂ)
    (hS : Imaginary ⊆ S) (hCoeff : ∀ i, IsMeromorphicInCoordinatesOn (coeff i) S)
    (R : ℝ) (hReg : ∀ lam, r.IsRegularParameter hA hT R lam →
      term lam = ∑ i, coeff i lam • hKJ.parameterTwist (vector i) (L lam)) :
    ∀ lam ∈ Imaginary, term lam = ∑ i, coeff i lam • hKJ.parameterTwist (vector i) (L lam) := by
  intro lam hlam
  funext g
  let : FiniteDimensional ℂ Parameter := (hTerm g).1
  let A (i : Fin k) (t : Parameter) := coeff i t * hKJ.parameterTwist (vector i) (L t) g
  have hA' (i : Fin k) : IsMeromorphicInCoordinatesOn (A i) S := by
    have hP : IsMeromorphicInCoordinatesOn
        (fun t => hKJ.parameterTwist (vector i) (L t) g) univ := by
      refine isMeromorphicInCoordinatesOn_univ fun n e => ?_
      exact (differentiable_const (vector i g)).mul (hKJ.differentiable_heightPower
        (L.comp e.toLinearMap) g)
    change IsMeromorphicInCoordinatesOn (coeff i * (fun t => hKJ.parameterTwist (vector i) (L t) g)) S
    simpa only [inter_univ] using (hCoeff i).mul hP
  let U : Set Parameter := ⋂ _ : Fin k, S
  have hU : IsOpenDenseInCoordinates U :=
    isOpenDenseInCoordinates_iInter fun i => (hCoeff i).isOpenDenseInCoordinates
  have hSum : IsMeromorphicInCoordinatesOn (∑ i, A i) U :=
    IsMeromorphicInCoordinatesOn.sum Finset.univ hU fun i _ =>
      (hA' i).congr_mono hU (iInter_subset _ i) fun _ _ => rfl
  have hEq := r.eqOn_of_regularParameter hA hT fam.connectedReductive (hTerm g) hSum R (by
    intro t ht
    simpa only [A, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun (hReg t ht) g)
  simpa only [A, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
    hEq ⟨hD hlam, mem_iInter.mpr fun _ => hS hlam⟩

/-- Continue the equal-Levi piece using a finite square-integrable expansion of the
intertwining operator. The coefficient functions are holomorphic near the imaginary axis. -/
def ContinuedEqualLeviBruhatSummandStatement {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth)
    (φ : Fun) : Prop :=
  IntertwiningSquareIntegrableExpansionStatement → IsMaximalCompactSubgroup F G K →
  IsClosedSubgroup rho →
  IsSquareIntegrableInducedForm K hKI.isCompact rho hsmooth hcalc (fam.p I) (fam.iU I) (fam.l I) φ →
  ∀ (w : b.EqualLeviIndex) (term : Parameter → Fun) (D : Set Parameter),
    Imaginary ⊆ D → (∀ g, IsMeromorphicInCoordinatesOn (fun lam => term lam g) D) →
    (∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam →
      term lam = b.summand hKmin w.val.val φ lam) →
    ∃ (c : fam.M J ⟶ fam.M I) (π : fam.P J ⟶ fam.M J)
      (k : ℕ) (vector : Fin k → Fun) (coeff : Fin k → Parameter → ℂ) (S : Set Parameter),
      fam.l J ≫ π = 𝟙 (fam.M J) ∧
      IsWeylConjugation (fam.p I) (fam.l I) (fam.p J) (fam.l J) (b.lift w.val.val).val c ∧
      (∀ i, IsSquareIntegrableInducedForm K hKJ.isCompact rho hsmooth hcalc
        (fam.p J) (fam.iU J) (fam.l J) (vector i)) ∧
      Imaginary ⊆ S ∧ IsOpenDenseInCoordinates S ∧
      (∀ i, IsMeromorphicInCoordinatesOn (coeff i) S) ∧
      ∀ lam ∈ Imaginary, term lam = ∑ i, coeff i lam •
        hKJ.parameterTwist (vector i) (weylParameter (fam.l I) c π lam)

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem continuedEqualLeviBruhatSummand {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth)
    (φ : Fun) : b.ContinuedEqualLeviBruhatSummandStatement hKmin hKI hKJ r hA hT rho hsmooth hcalc φ := by
  intro hExpand hMax hrho hφ w term D hD hTerm hReg
  obtain ⟨c, π, hπ, hConj, hSummand⟩ := b.equalLeviBruhatSummand hKmin hKI hKJ w φ
    hφ.1.2.1.1 hφ.1.1 hφ.2.1
  let rJ := fam.standardPresentation J
  have hMul := rJ.isIso_subgroupMultiplication fam.connectedReductive (fam.isUnipotentRadical J)
  obtain ⟨k, vector, coeff, S, hVector, hS, hCoeff, R₁, hR₁⟩ := hExpand
    F G (fam.P I) (fam.M I) (fam.U I) (fam.P J) (fam.M J) (fam.U J) (fam.A I) (fam.A J)
    (fam.p I) (fam.iU I) (fam.l I) (fam.a I) r hA hT
    (fam.p J) (fam.iU J) (fam.l J) (fam.a J) rJ π (b.lift w.val.val).val c
    fam.connectedReductive (fam.isUnipotentRadical I) (fam.isUnipotentRadical J) hMul hπ hConj
    K hKI hKJ rho hsmooth hcalc φ hMax hrho hφ
  obtain ⟨R₀, hR₀⟩ := hReg
  let U : Set Parameter := ⋂ _ : Fin k, S
  have hU : IsOpenDenseInCoordinates U :=
    isOpenDenseInCoordinates_iInter fun i => (hCoeff i).isOpenDenseInCoordinates
  refine ⟨c, π, k, vector, coeff, U, hπ, hConj, hVector, fun lam hlam => mem_iInter.mpr (fun _ => hS hlam),
    hU, fun i => (hCoeff i).congr_mono hU (iInter_subset _ i) (fun _ _ => rfl), ?_⟩
  apply eq_twistedSum_on_imaginary hKJ r hA hT hD hTerm (weylParameter (fam.l I) c π)
    vector coeff hS hCoeff (max R₀ R₁)
  intro lam hlam
  rw [hR₀ lam (ParabolicRootPresentation.IsRegularParameter.mono r hA hT (le_max_left _ _) hlam),
    hSummand lam]
  funext g
  simp only [IsIwasawaCompact.parameterTwist, hR₁ lam
    (ParabolicRootPresentation.IsRegularParameter.mono r hA hT (le_max_right _ _) hlam),
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]

set_option maxHeartbeats 900000 in
/-- The continuation of the identity Bruhat contribution is the entire original twist. -/
theorem continuedIdentitySummand_eq_twist (b : StandardBruhatConstantTermData fam I I)
    {φ : Fun} (hc : Continuous φ)
    (hφ : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F (fam.p I) (fam.iU I) (fam.l I)) φ)
    (heq : IsSplitComponentEquivariant (fam.p I) (fam.l I) φ)
    {term : Parameter → Fun} {D : Set Parameter} (hD : Imaginary ⊆ D)
    (hTerm : ∀ g, IsMeromorphicInCoordinatesOn (fun lam => term lam g) D)
    (R : ℝ) (hReg : ∀ lam, r.IsRegularParameter hA hT R lam →
      term lam = b.withIdentityLift.summand hKmin b.withIdentityLift.identityIndex.val.val φ lam) :
    ∀ lam ∈ Imaginary, term lam = hKI.parameterTwist φ lam := by
  have h := eq_twistedSum_on_imaginary hKI r hA hT hD hTerm LinearMap.id (k := 1)
    (fun _ => φ) (fun _ _ => 1) (S := univ) (subset_univ _)
    (fun _ => by
      let : FiniteDimensional ℂ Parameter := (hTerm 1).1
      exact isMeromorphicInCoordinatesOn_const 1) R (by
      intro lam hlam
      rw [hReg lam hlam, b.identitySummand_eq_twist hKmin hKI r hc hφ heq]
      simp)
  intro lam hlam
  simpa using h lam hlam

end Langlands.Global.StandardParabolicFamily.StandardBruhatConstantTermData
