import Langlands.Global.AdelicFullSourceBruhatCovariance
import Langlands.Global.AdelicSquareIntegrableInducedNormOne
import Langlands.Global.AdelicNormOneCuspidalPairing
import Langlands.Global.AdelicWeakConstantTermComponentExtraction

/-! # Norm-one Levi tests and transport to positive slices -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter MeasureTheory Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  {K : Subgroup (AdelicGroupPoints F G)} (hKc : IsCompact (K : Set (AdelicGroupPoints F G)))
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth)

attribute [local instance] isClosedImmersion_p

local notation "Fun" => (AdelicGroupPoints F G → ℂ)
local notation "A₂" => IsSquareIntegrableInducedForm K hKc rho hsmooth hcalc (fam.p J) (fam.iU J) (fam.l J)
local notation "Q" => NormOneRationalQuotient F (fam.M J)
local notation "dK" => compactHaarProbability F G K hKc
local notation "dM" => normOneRationalQuotientHaarMeasure F (fam.M J)
local notation "dPair" => fam.squareIntegrablePairingMeasure K hKc J
local notation "I" => fam.squareIntegrablePairingIntegrand K J
local notation "leviMap" => map F (fam.M J) G (fam.l J ≫ fam.p J)

/-- An inducing form has square-integrable restrictions on the norm-one Levi quotient
for almost every right compact translate. -/
theorem ae_memLp_normOneLeviRestriction {φ : Fun} (hφ : A₂ φ) :
    ∀ᵐ k : K ∂dK, MemLp (normOneRationalRestriction (fun m => φ (leviMap m * k.val))) 2 dM := by
  let : IsFiniteMeasure dM :=
    AdelicSiegelFactors.isFiniteMeasure_normOneRationalQuotientHaarMeasure_of_connectedReductive F
      (fam.M J) (fam.isCompatible J).levi.isConnectedReductive
  have h := (fam.isSquareIntegrableInducedForm_iff_normOneLeviSquare J hKc rho hsmooth hcalc hφ.1 hφ.2.1).mp hφ
  filter_upwards [h.prod_right_ae] with k hk
  let φk (m : AdelicGroupPoints F (fam.M J)) := φ (leviMap m * k.val)
  have hc : Continuous φk := hφ.1.2.1.1.comp ((leviMap).continuous.mul_const k.val)
  have hRat : IsLeftInvariantUnder F (fam.M J) (rationalSubgroup F (fam.M J)) φk := by
    rintro _ ⟨a, rfl⟩ m
    change φ (leviMap (rational F (fam.M J) a * m) * k.val) = φ (leviMap m * k.val)
    rw [map_mul, mul_assoc]
    exact hφ.1.1 _ (Subgroup.mem_sup_right ⟨a, rfl⟩) _
  refine (memLp_two_iff_integrable_sq_norm
    (continuous_normOneRationalRestriction hc hRat).aestronglyMeasurable).mpr ?_
  simpa only [Function.comp_apply, normOneRationalRestriction, φk, normOneLeviSquare,
    ← map_comp_apply_of_hom] using hk

/-- Absolute convergence on the identity slice and zero inner Levi integrals on that slice
extend to all positive slices of a normalized split-character eigenfunction. -/
def LeviSliceOrthogonalityStatement (ψ : Fun) (χ : fam.positiveSplitComponent J → ℂ) : Prop :=
  (∀ a : fam.positiveSplitComponent J, fam.normalizedAction J a.val ψ = χ a • ψ) →
  (∀ φ : Fun, A₂ φ → Integrable (I 1 φ ψ) dPair ∧ ∀ᵐ k : K ∂dK, ∫ q, I 1 φ ψ (k, q) ∂dM = 0) →
  fam.IsSquareIntegrableOrthogonal K hKc rho hsmooth hcalc J ψ

set_option maxHeartbeats 900000 in
theorem leviSliceOrthogonality (ψ : Fun) (χ : fam.positiveSplitComponent J → ℂ) :
    fam.LeviSliceOrthogonalityStatement J hKc rho hsmooth hcalc ψ χ := by
  intro hχ h₁ φ hφ x hx
  let : IsFiniteMeasure dM :=
    AdelicSiegelFactors.isFiniteMeasure_normOneRationalQuotientHaarMeasure_of_connectedReductive F
      (fam.M J) (fam.isCompatible J).levi.isConnectedReductive
  obtain ⟨hInt, hZero⟩ := h₁ φ hφ
  let a : fam.positiveSplitComponent J := ⟨x, hx⟩
  let δ := fam.halfModulus J x
  let δinv := parameterPower F (fam.P J) (-halfModulusParameter F (fam.P J)) x
  have hcancel : δ * δinv = 1 := by
    change parameterPower F (fam.P J) (halfModulusParameter F (fam.P J)) x *
      parameterPower F (fam.P J) (-halfModulusParameter F (fam.P J)) x = 1
    rw [← InducedInnerProductIntegrable.parameterPower_add, add_neg_cancel,
      InducedInnerProductIntegrable.parameterPower_zero]
  have hψ (y : AdelicGroupPoints F G) :
      ψ (map F (fam.P J) G (fam.p J) x * y) = δ * χ a * ψ y := by
    have he := congrFun (hχ a) y
    change δinv * ψ (map F (fam.P J) G (fam.p J) x * y) = χ a * ψ y at he
    rw [mul_assoc, ← he, ← mul_assoc, hcancel, one_mul]
  have hEq : I x φ ψ = fun z => (δ * starRingEnd ℂ (δ * χ a)) * I 1 φ ψ z := by
    funext z
    let y := leviMap ((Quotient.out z.2 : normOneSubgroup F (fam.M J)) : AdelicGroupPoints F (fam.M J)) * z.1.val
    simp only [squareIntegrablePairingIntegrand, map_one, one_mul, mul_assoc]
    change φ (map F (fam.P J) G (fam.p J) x * y) *
      starRingEnd ℂ (ψ (map F (fam.P J) G (fam.p J) x * y)) =
      δ * (starRingEnd ℂ (δ * χ a) * (φ y * starRingEnd ℂ (ψ y)))
    rw [fam.splitComponentEquivariant_apply J hφ.2.1 hx, hψ, map_mul]
    ring
  have hz : (∫ z, I 1 φ ψ z ∂dPair) = 0 := by
    rw [squareIntegrablePairingMeasure, integral_prod _ hInt]
    exact (integral_congr_ae hZero).trans (by simp)
  rw [hEq]
  exact ⟨hInt.const_mul _, by rw [integral_const_mul, hz, mul_zero]⟩

namespace StandardBruhatConstantTermData

variable {fam J}

/-- For a continued full-source Bruhat term, fibrewise integration at the identity
slice and absolute convergence there suffice for orthogonality on the prescribed slices. -/
theorem continuedBruhatOrthogonal_of_identityLeviPairings {P : StandardIndex F G fam.i fam.ν}
    (b : fam.StandardBruhatConstantTermData P J) (w : b.FullSourceIndex)
    (hKmin : IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) K)
    (r : ParabolicRootPresentation (fam.p P) (fam.l P) (fam.a P))
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus (fam.A P).toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    {φ : Fun} (hφ : IsSquareIntegrableInducedForm K hKc rho hsmooth hcalc (fam.p P) (fam.iU P) (fam.l P) φ)
    {term : ComplexCharacterParameter F (fam.P P) → Fun} {D : Set (ComplexCharacterParameter F (fam.P P))}
    (hTerm : ∀ g, IsMeromorphicInCoordinatesOn (fun lam => term lam g) D)
    (R : ℝ) (hReg : ∀ lam, r.IsRegularParameter hA hT R lam → term lam = b.summand hKmin w.val φ lam)
    (lam : ComplexCharacterParameter F (fam.P P)) (hlam : lam ∈ D)
    (h₁ : ∀ ψ : Fun, A₂ ψ → Integrable (I 1 ψ (term lam)) dPair ∧
      ∀ᵐ k : K ∂dK, ∫ q, I 1 ψ (term lam) (k, q) ∂dM = 0) :
    fam.IsSquareIntegrableOrthogonal K hKc rho hsmooth hcalc J (term lam) :=
  fam.leviSliceOrthogonality J hKc rho hsmooth hcalc (term lam) (b.splitWeylCharacter w.val lam)
    (b.fullSourceBruhatCovariance_of_continuation w hKmin hφ.1.2.1.1 hφ.1.1 hφ.2.1
      r hA hT term D hTerm R hReg lam hlam) h₁

end StandardBruhatConstantTermData

end Langlands.Global.StandardParabolicFamily
