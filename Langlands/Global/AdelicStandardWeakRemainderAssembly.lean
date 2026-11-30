import Langlands.Global.AdelicProperBruhatInducedShift
import Langlands.Global.AdelicFullSourceRelativeShift
import Langlands.Global.AdelicBruhatCentralCovariance
import Langlands.Global.AdelicWeakRemainderCentralNorm
import Langlands.Global.AdelicWeakRemainderBounds
import Langlands.Global.AdelicConstantTermUniformSiegelBound
import Langlands.Global.AdelicEisensteinUniformTemperednessStatement

/-! # Assembly of the weak constant-term remainder for a standard pair -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily.StandardBruhatConstantTermData

open GroupScheme AdelicGroupPoints AdelicSiegelFactors PositiveRealTorus
  Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic Langlands.Group.RelativeWeylIndexing
  Langlands.Aubert.General.RationalPointFamily

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {I J : StandardIndex F G fam.i fam.ν}
  (b : fam.StandardBruhatConstantTermData I J)
  {K : Subgroup (AdelicGroupPoints F G)}
  (hKmin : IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) K)
  (hKJ : IsIwasawaCompact (fam.p J) K)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (r : ParabolicRootPresentation (fam.p I) (fam.l I) (fam.a I))
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus (fam.A I).toGrp) (hT : IsSplitTorus r.data.T.toGrp)
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} (j : T₀ ⟶ fam.T)

local notation "Param" => ComplexCharacterParameter F (fam.P I)
local notation "RealParam" => RealCharacterParameter F (fam.P I)
local notation "Adele" => AdelicGroupPoints F G
local notation "Fun" => Adele → ℂ
local notation "Apos" => intrinsicSubgroup F T₀
local notation "aG" => positiveMap F G fam.T fam.i T₀ j
local notation "chamber" => weakSimpleRootChamber F T₀ fam.T j G fam.i fam.ν
local notation "Dhalf" => fun a : Apos => Real.sqrt (siegelModulus F G fam.T fam.i fam.ν T₀ j a)
local notation "sig" => adelicLogHeight F G rho

set_option maxHeartbeats 2300000 in
/-- The standard-pair remainder bounds from the continued full-source data, the constant-term
continuation, normalized exponent decomposition, strict source signs and uniform temperedness. -/
def StandardWeakRemainderAssemblyStatement : Prop :=
  AdelicAutomorphicExponentDecompositionStatement → SquareIntegrableConstantTermExponentSignsStatement →
  EisensteinUniformTemperednessStatement → EisensteinJointRootHyperplaneStatement.{0} →
  ∀ (hKI : IsIwasawaCompact (fam.p I) K),
    IsMaximalCompactSubgroup F G K →
    (∀ P, IsMaximalCompactSubgroup F (fam.M P)
      (K.comap (map F (fam.M P) G (fam.l P ≫ fam.p P)).toMonoidHom)) →
    IsClosedSubgroup rho →
    ∀ (φ : Fun), IsSquareIntegrableInducedForm K hKI.isCompact rho hsmooth
      (adelicDifferentialCommutator_of_smooth F G hsmooth) (fam.p I) (fam.iU I) (fam.l I) φ →
    ∀ (E : Param → Fun) (D : Set Param),
    Set.range (imaginaryParameter F (fam.P I)) ⊆ D →
    (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) D) →
    (∃ R, ∀ lam, r.IsRegularParameter hA hT R lam → E lam = hKI.eisensteinSeries φ lam) →
    IsSiegelAlgebraicSetup F G fam.T fam.i fam.ν T₀ j →
    ∀ (aperture : ℝ), 0 < aperture →
    ∀ (n : ℕ) (e : (Fin n → ℝ) ≃ₗ[ℝ] RealParam) (C : Set (Fin n → ℝ)), IsCompact C →
    ∀ (t : ℝ≥0ˣ) (Ω : Set Adele), IsCompact Ω →
    ∀ (k : ℕ) (cell : Fin k → b.FullSourceIndex)
      (ψ : Fin k → Fun) (coeff : Fin k → Param → ℂ) (S : Fin k → Param → Fun),
    (∀ q, IsMeromorphicInCoordinatesOn (coeff q) D) →
    (∀ q g, IsMeromorphicInCoordinatesOn (fun lam => S q lam g) D) →
    (∃ R, ∀ lam, r.IsRegularParameter hA hT R lam →
      (∀ q, S q lam = relativeEisensteinSeries (b.piece (cell q).val).target.inclusion (fam.p J)
        (b.targetIwasawa hKmin (cell q).val) (ψ q) (b.transportedParameter (cell q).val lam)) ∧
      fam.constantTerm J (E lam) - (fun g => ∑ q, coeff q lam * S q lam g) =
        ∑ w : b.ProperSourceIndex, b.summand hKmin w.val φ lam) →
    (∃ m B, ∀ q, ∀ x ∈ C, ∀ z ∈ RestrictionSplitCentre.canonicalSubgroup F G,
      ∀ a ∈ chamber t, ∀ w ∈ Ω, ‖S q (imaginaryParameter F (fam.P I) (e x)) (z * aG a * w)‖ ≤
        B * Dhalf a * sig (z * aG a * w) ^ m) →
    let c := fun q x => coeff q (imaginaryParameter F (fam.P I) (e x))
    let Φ := fun q x => S q (imaginaryParameter F (fam.P I) (e x))
    let rem := fun x => fam.constantTerm J (E (imaginaryParameter F (fam.P I) (e x))) -
      (fun g => ∑ q, c q x * Φ q x g)
    ∃ (ε : ℝ) (m : ℕ) (B : ℝ)
      (V : Fin k → Submodule ℝ (Fin n → ℝ)) (L : ∀ q, V q →ₗ[ℝ] RealCharacterParameter F (fam.P J)),
      0 < ε ∧
      (∀ q, ContDiff ℝ (⊤ : ℕ∞) (c q)) ∧
      (∀ q, Function.Surjective (L q)) ∧
      (∀ q (v : V q) x g, Φ q (x + v.val) g =
        hKJ.heightPower (imaginaryParameter F (fam.P J) (L q v)) g * Φ q x g) ∧
      (∀ q g, Continuous (fun x => Φ q x g)) ∧
      (∀ q, ∀ x ∈ C, ∀ z ∈ RestrictionSplitCentre.canonicalSubgroup F G,
        ∀ a ∈ chamber t, ∀ w ∈ Ω, ‖Φ q x (z * aG a * w)‖ ≤ B * Dhalf a * sig (z * aG a * w) ^ m) ∧
      (∀ x ∈ C, ∀ z ∈ RestrictionSplitCentre.canonicalSubgroup F G, ∀ g, ‖rem x (z * g)‖ = ‖rem x g‖) ∧
      (∀ x ∈ C, ∀ a ∈ chamber t, ∀ w ∈ Ω, ‖rem x (aG a * w)‖ ≤ B * Dhalf a * sig (aG a * w) ^ m) ∧
      (∀ x ∈ C, HasConeShiftEquations F G fam.T fam.i fam.ν T₀ j J.val aperture ε m (rem x))

set_option maxHeartbeats 5000000 in
theorem standardWeakRemainderAssembly : b.StandardWeakRemainderAssemblyStatement hKmin hKJ rho hsmooth r hA hT j :=
  by
  classical
  intro hDec hSign htemp hJoint hKI hKmax hKLevi hrho φ hφ E D hD hE hreg hsetup aperture hap
    n e C hC t Ω hΩ k cell ψ coeff S hcoeff hS hseries hΦ c Φ rem
  let : Fintype (SimpleRoot fam.i fam.ν) :=
    (hsetup.1.isSplitSubtorus.1.finite_simpleRelativeRoots fam.i fam.ν).fintype
  let : Fintype (ComplementarySimpleRoot fam J) := Fintype.ofFinite _
  let : IsClosedImmersion (fam.p I).hom.hom.left := fam.isClosedImmersion_p I
  let : IsClosedImmersion (fam.iU J ≫ fam.p J).hom.hom.left := fam.closedU J
  let := fam.compactSpace_radicalRationalQuotient J
  have hCT (g : Adele) :
      IsMeromorphicInCoordinatesOn (fun lam => fam.constantTerm J (E lam) g) D :=
    UnitaryExponent.isMeromorphicInCoordinatesOn_subgroupConstantTerm r hA hT hJoint
      fam.connectedReductive (fam.isUnipotentRadical I) hKI rho hsmooth
      (adelicDifferentialCommutator_of_smooth F G hsmooth) hKmax hrho hφ.1
      hE hreg (fam.iU J ≫ fam.p J) g
  let Remainder : Param → Fun := fun lam =>
    fam.constantTerm J (E lam) - (fun g => ∑ q, coeff q lam * S q lam g)
  have hrem (g : Adele) : IsMeromorphicInCoordinatesOn (fun lam => Remainder lam g) D := by
    let : FiniteDimensional ℂ Param := (hCT g).1
    have hgood := UnitaryExponent.isMeromorphicInCoordinatesOn_finsetSum
      (f := fun q lam => coeff q lam * S q lam g) Finset.univ (hCT g).isOpenDenseInCoordinates
      (fun q _ => by simpa only [Set.inter_self, Pi.mul_def] using (hcoeff q).mul (hS q g))
    refine ⟨inferInstance, fun m chart => ?_⟩
    have h := ((hCT g).2 m chart).add_sameDomain ((hgood.2 m chart).neg)
    convert h using 1
    funext z
    simp only [Function.comp_apply, Remainder, Pi.neg_apply, Pi.add_apply, sub_eq_add_neg]
  obtain ⟨R, hR⟩ := hseries
  obtain ⟨ε, hε, m₂, hcone⟩ := b.properBruhatInducedShift hKmin rho hsmooth r hA hT j hDec hSign
    hKI hKmax hKLevi hrho hsetup aperture hap φ hφ Remainder D hD hrem
    ⟨R, fun lam hlam => (hR lam hlam).2⟩
  have hShift (q : Fin k) := b.fullSourceRelativeShift hKmin hKJ r hA hT (cell q) (ψ q)
    (S q) D hD (hS q) ⟨R, fun lam hlam => (hR lam hlam).1 q⟩ n e
  choose V L hL hshift hcont using hShift
  have hc (q : Fin k) : ContDiff ℝ (⊤ : ℕ∞) (c q) := contDiff_comp_imaginaryParameter e (hcoeff q) hD
  have hrat {lam : Param} (hlam : lam ∈ D) : IsLeftInvariantUnder F G (rationalSubgroup F G) (E lam) :=
    eisensteinContinuation_leftRationalInvariant hKI hφ.1.1 (fam.isUnipotentRadical I) r hA hT
      fam.connectedReductive hE hreg hlam
  obtain ⟨m₀, hz⟩ := htemp F G (fam.P I) (fam.M I) (fam.U I) (fam.A I)
    (fam.p I) (fam.iU I) (fam.l I) (fam.a I) r hA hT fam.connectedReductive
    (fam.isUnipotentRadical I) K hKI rho hsmooth (adelicDifferentialCommutator_of_smooth F G hsmooth)
    φ hKmax hrho hφ E D hD hE hreg n e C hC
  have hB (Ω' : Set Adele) (hΩ' : IsCompact Ω') :
      ∃ B : ℝ, ∀ x ∈ C, ∀ a ∈ chamber t, ∀ w ∈ Ω',
        ‖E (imaginaryParameter F (fam.P I) (e x)) (aG a * w)‖ ≤ B * Dhalf a * sig (aG a * w) ^ m₀ := by
    obtain ⟨B, hB⟩ := hz fam.T fam.i fam.ν T₀ j hsetup t Ω' hΩ'
    exact ⟨B, fun x hx a ha w hw =>
      by simpa only [one_mul] using hB x hx 1 (one_mem _) a ha w hw⟩
  obtain ⟨B₀, _, hB₀⟩ := fam.constantTermUniformSiegelBound j rho hsetup hrho J t m₀ _ C
    (fun x => E (imaginaryParameter F (fam.P I) (e x))) (fun x _ => hrat (hD ⟨e x, rfl⟩))
    hB Ω hΩ
  obtain ⟨m₁, B₁, hB₁⟩ := hΦ
  let U : Set (Apos × Adele) := {y | y.1 ∈ chamber t ∧ ∃ w ∈ Ω, y.2 = aG y.1 * w}
  obtain ⟨m, B, hm, _, _, hB⟩ := weakRemainderPolynomialBound C U (fun y => sig y.2) (fun y => Dhalf y.1)
    (fun y _ => one_le_adelicLogHeight rho y.2) (fun y _ => Real.sqrt_nonneg _)
    c (fun x y => fam.constantTerm J (E (imaginaryParameter F (fam.P I) (e x))) y.2)
    (fun q x y => Φ q x y.2) m₀ m₁ (max m₁ m₂) B₀ B₁ hC (fun q => (hc q).continuous)
    (fun x hx y hy => by
      change ‖fam.constantTerm J (E (imaginaryParameter F (fam.P I) (e x))) y.2‖ ≤
        B₀ * Dhalf y.1 * sig y.2 ^ m₀
      obtain ⟨w, hw, heq⟩ := hy.2
      rw [heq]
      exact hB₀ x hx y.1 hy.1 w hw)
    (fun q x hx y hy => by
      change ‖Φ q x y.2‖ ≤ B₁ * Dhalf y.1 * sig y.2 ^ m₁
      obtain ⟨w, hw, heq⟩ := hy.2
      rw [heq]
      simpa only [one_mul] using hB₁ q x hx 1 (one_mem _) y.1 hy.1 w hw)
  refine ⟨ε, m, max B |B₁|, V, L, hε, hc, hL, hshift, hcont, ?_, ?_, ?_, ?_⟩
  · intro q x hx z hz' a ha w hw
    have hp := pow_le_pow_right₀ (one_le_adelicLogHeight rho (z * aG a * w))
      ((le_max_left m₁ m₂).trans hm)
    exact (hB₁ q x hx z hz' a ha w hw).trans (mul_le_mul
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_max_right B |B₁|)) (Real.sqrt_nonneg _))
      hp (pow_nonneg (zero_le_one.trans (one_le_adelicLogHeight rho _)) _)
      (mul_nonneg ((abs_nonneg _).trans (le_max_right B |B₁|)) (Real.sqrt_nonneg _)))
  · intro x _ z hz' g
    obtain ⟨a, rfl⟩ := fam.exists_centralPoint_eq hz'
    let lam := imaginaryParameter F (fam.P I) (e x)
    have hcent := b.bruhatSumCentralCovariance hKmin r hA hT b.ProperSourceIndex Subtype.val φ
      hφ.2.1 Remainder D hrem ⟨R, fun lam' h => (hR lam' h).2⟩ lam (hD ⟨e x, rfl⟩) a g
    change ‖Remainder lam (fam.centralPoint a * g)‖ = ‖Remainder lam g‖
    rw [hcent, norm_mul, fam.norm_truncationCentralFactor_imaginary, one_mul]
  · intro x hx a ha w hw
    exact (hB x hx (a, aG a * w) ⟨ha, w, hw, rfl⟩).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left B |B₁|) (Real.sqrt_nonneg _))
        (pow_nonneg (zero_le_one.trans (one_le_adelicLogHeight rho _)) _))
  · intro x _
    exact (hcone (e x)).mono_order ((le_max_right m₁ m₂).trans hm)

end Langlands.Global.StandardParabolicFamily.StandardBruhatConstantTermData
