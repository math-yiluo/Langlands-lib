import Langlands.Shimura.Unitary.HarrisClozelRationalFibreSignData
import Langlands.Shimura.Unitary.HarrisClozelDivisionUnitaryClassWeights

/-! # Vanishing at a real factor without a unitary conjugate -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false

open MeasureTheory NumberField
open Langlands.BaseChange Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.ClozelRealPlace
open scoped CompactlySupported CategoryTheory.MonObj TensorProduct

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace complexGroup_borelSpace

namespace Langlands.Shimura.HarrisClozel

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "AG" => AdelicGroupPoints F Gd
local notation "Nd" => normOneSubgroup F Gd
local notation "θ" => (divisionAdelicInvolution D).toMonoidHom
local notation "s" => D.involution.baseChange (Adeles E)
local notation "coord" => divisionAdelicTensorUnitsEquiv (E := E) (F := F) (A := A)

variable (S : Finset (Place F)) (fLocal : (j : Place F) → PlaceGroupPoints F
    (divisionGroup (E := F) (A := A)) j → ℂ)
  (U : (j : Place F) → Subgroup (PlaceGroupPoints F (divisionGroup (E := F) (A := A)) j))
  (φ : C_c(AdelicGroupPoints F (divisionGroup (E := F) (A := A)), ℂ))
  (hf : IsAdelicFactorization F S fLocal U φ)

/-- At one of the designated factors, there is an associated pair and the regular
local twisted norm of the adelic point has no conjugate in the unitary group.
The measure data include a compatible quotient with trace-form normalization. -/
def HasObstructedRealFactor (x : AG) : Prop :=
  ∃ (v : NumberField.InfinitePlace F) (e : PlaceGroupPoints F Gd (.inl v) ≃ₜ* ComplexGroup n)
    (σ : AlgebraInvolution ℝ (MatrixAlgebra n)) (μG : Measure (ComplexGroup n))
    (_ : μG.IsHaarMeasure) (ηH : Measure σ.unitary) (f : σ.unitary → ℂ),
    (.inl v : Place F) ∈ S ∧ IsDivisionPlaceChart D v e σ ∧
    ClozelRealPlace.IsAssociated σ μG ηH (fLocal (.inl v) ∘ e.symm) f ∧
    ComplexPlaceTwistedData σ μG (e (atPlace F Gd (.inl v) x)) ∧
    ∀ u : σ.unitary, ¬ IsConj (σ.twistedNorm (e (atPlace F Gd (.inl v) x))) u.val

/-- A designated real factor with a regular twisted norm and compatible measure data
at which the local twisted orbital integral vanishes for every trace normalization. -/
def HasVanishingRealFactor (x : AG) : Prop :=
  ∃ (v : NumberField.InfinitePlace F) (e : PlaceGroupPoints F Gd (.inl v) ≃ₜ* ComplexGroup n)
    (σ : AlgebraInvolution ℝ (MatrixAlgebra n)) (μG : Measure (ComplexGroup n))
    (_ : μG.IsHaarMeasure),
    (.inl v : Place F) ∈ S ∧ IsDivisionPlaceChart D v e σ ∧
    ComplexPlaceTwistedData σ μG (e (atPlace F Gd (.inl v) x)) ∧
    let a := e (atPlace F Gd (.inl v) x)
    ∀ (c : ℝ) (O : OrbitMeasures μG (twistedCentralizer σ.inverseUnits a)
      (fun z => (z : MatrixAlgebra n)) (twistedCentralizerLie σ a) c),
      twistedOrbitalIntegral σ.inverseUnits a O.quotient (fLocal (.inl v) ∘ e.symm) = 0

/-- The vanishing clause of association applies at an obstructed real factor. -/
theorem HasObstructedRealFactor.vanishing {x : AG} (ho : HasObstructedRealFactor D S fLocal x) :
    HasVanishingRealFactor D S fLocal x := by
  obtain ⟨v, e, σ, μG, hμ, _, _, hi, he, hA, hd, hn⟩ := ho
  exact ⟨v, e, σ, μG, hμ, hi, he, hd, hA.2.2.2 _ hd.1 hn⟩

include hf in
/-- A zero real factor annihilates the adelic orbital integral. -/
theorem twistedOrbitalIntegral_eq_zero_of_vanishingRealFactor (x : AG)
    (ho : HasVanishingRealFactor D S fLocal x)
    (μG : Measure AG) [μG.IsHaarMeasure] [μG.IsMulRightInvariant]
    (μC : Measure (twistedCentralizer θ x)) [μC.IsHaarMeasure] [μC.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (twistedCentralizer θ x)))
    (hν : IsCompatible (twistedCentralizer θ x) μG μC ν) :
    twistedOrbitalIntegral θ x ν φ = 0 := by
  classical
  obtain ⟨v, e, σ, μG₁, _, hi, he, ⟨_, μC₁, _, _, ν₁, c, hν₁, hd⟩, hzero⟩ := ho
  let a := e (atPlace F Gd (.inl v) x)
  let O : OrbitMeasures μG₁ (twistedCentralizer σ.inverseUnits a)
      (fun z => (z : MatrixAlgebra n)) (twistedCentralizerLie σ a) c :=
    { centralizer := μC₁, haar := ‹μC₁.IsHaarMeasure›, rightInvariant := ‹μC₁.IsMulRightInvariant›,
      quotient := ν₁, compatible := hν₁, density := hd }
  have hz := hzero c O
  let d := divisionRealMatrixPlaceProduct v e
  let θ₁ := matrixTwistHom σ
  let θ₂ := divisionRealComplementInvolution D v
  let P := placeComplement F Gd (.inl v)
  have hθ (p : ComplexGroup n × P) : θ (d p) = d (θ₁ p.1, θ₂ p.2) := by
    have h := divisionAdelicInvolution_placeProduct D v (e.symm p.1, p.2)
    have he' : divisionRealPlaceInvolution D v (e.symm p.1) = e.symm (σ.inverseUnits p.1) := by
      apply e.injective
      rw [he _, e.apply_symm_apply, e.apply_symm_apply]
    rw [he'] at h
    exact h
  have hpClosed : IsClosed (P : Set AG) :=
    isClosed_singleton.preimage (atPlace F Gd (.inl v)).continuous
  let : LocallyCompactSpace P := hpClosed.locallyCompactSpace
  let : SecondCountableTopology P := TopologicalSpace.Subtype.secondCountableTopology (P : Set AG)
  let : BorelSpace P := Subtype.borelSpace (· ∈ P)
  let : LocallyCompactSpace (ComplexGroup n) := e.toHomeomorph.locallyCompactSpace_iff.mp inferInstance
  let : SecondCountableTopology (PlaceGroupPoints F Gd (.inl v)) :=
    PlaceGroupPoints.secondCountableTopology F Gd _
  let : SecondCountableTopology (ComplexGroup n) := e.symm.toHomeomorph.secondCountableTopology
  have hθc : Continuous θ := continuous_divisionAdelicInvolution D
  have hc : Continuous (fun p : ComplexGroup n × P => d.symm (θ (d p))) :=
    d.symm.continuous.comp (hθc.comp d.continuous)
  have hboth : Continuous (fun p : ComplexGroup n × P => (θ₁ p.1, θ₂ p.2)) :=
    hc.congr (fun p => by rw [hθ, d.symm_apply_apply])
  have hc₁ : Continuous θ₁ := continuous_fst.comp (hboth.comp (Continuous.prodMk_left (1 : P)))
  have hc₂ : Continuous θ₂ := continuous_snd.comp (hboth.comp (Continuous.prodMk_right (1 : ComplexGroup n)))
  obtain ⟨_, hprod⟩ := twistedOrbitalIntegral_product_of_prescribedHaar d θ₁ θ₂ θ hθ x
    (isClosed_twistedCentralizer _ hc₁ _) (isClosed_twistedCentralizer _ hc₂ _)
    (isClosed_twistedCentralizer _ hθc _) μG₁ μG μC₁ μC ν₁ ν hν₁ hν
  obtain ⟨g, hg⟩ := exists_factorization_atPlace F Gd (.inl v) S fLocal U φ hf
  let ψ := fLocal (.inl v) ∘ e.symm
  have hφ : (φ : AG → ℂ) = fun z => ψ (d.symm z).1 * g (d.symm z).2 := by
    funext z
    let p := (e.symm (d.symm z).1, (d.symm z).2)
    have hp : adelicPlaceDecomposition F Gd (.inl v) p = z := d.apply_symm_apply z
    have h := hg p
    rw [ite_eq_left hi] at h
    change φ (adelicPlaceDecomposition F Gd (.inl v) p) = ψ (d.symm z).1 * g (d.symm z).2 at h
    rwa [hp] at h
  have hz' : twistedOrbitalIntegral θ₁ (d.symm x).1 ν₁ ψ = 0 := hz
  rw [hφ, hprod ψ g, hz', zero_mul]

include hf in
/-- The vanishing clause of real association annihilates the full adelic orbital integral. -/
theorem twistedOrbitalIntegral_eq_zero_of_obstructedRealFactor (x : AG)
    (ho : HasObstructedRealFactor D S fLocal x)
    (μG : Measure AG) [μG.IsHaarMeasure] [μG.IsMulRightInvariant]
    (μC : Measure (twistedCentralizer θ x)) [μC.IsHaarMeasure] [μC.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (twistedCentralizer θ x)))
    (hν : IsCompatible (twistedCentralizer θ x) μG μC ν) :
    twistedOrbitalIntegral θ x ν φ = 0 := by
  exact twistedOrbitalIntegral_eq_zero_of_vanishingRealFactor D S fLocal U φ hf x
    (HasObstructedRealFactor.vanishing D S fLocal ho) μG μC ν hν

include hf in
/-- On a closed twisted orbit vanishing descends to the canonical norm-one average. -/
theorem divisionNormOneFibreOrbitalIntegral_eq_zero_of_vanishingRealFactor
    (δ : Aˣ) [Fact (Langlands.JacquetLanglands.IsRegular F A (D.involution.twistedNorm δ))]
    (hG : IsConnectedReductive Gd)
    (μF : Measure (divisionNormOneFibreCentralizer D δ)) [μF.IsHaarMeasure] [μF.Regular]
    [μF.IsMulRightInvariant] (νF : Measure (LeftQuotient (divisionNormOneFibreCentralizer D δ)))
    (hνF : IsCompatible (divisionNormOneFibreCentralizer D δ) (Measure.haar : Measure Nd) μF νF)
    (x : Nd) (hclosed : IsClosed (TwistedOrbit (divisionAdelicInvolutionContinuous D) x.val))
    (hx : (s).twistedNorm (coord x.val) = (s).twistedNorm (baseChangeUnit (Adeles E) δ))
    (ho : HasVanishingRealFactor D S fLocal x.val) :
    divisionNormOneFibreOrbitalIntegral D δ νF (canonicalNormOneTest F Gd hG φ) x hx = 0 := by
  have hdiv : D.IsDivision := fun _ hz => isUnit_iff_ne_zero.mpr hz
  have : (Measure.haar : Measure AG).IsMulRightInvariant := adelicHaarUnimodularity.2 F Gd hG
  have hC := divisionNormOne_twistedCentralizer_eq_fibreCentralizer D δ x hx
  have : (transportOrbitSubgroupMeasure hC μF).IsHaarMeasure :=
    transportOrbitSubgroupMeasure_isHaarMeasure hC μF
  have : (transportOrbitSubgroupMeasure hC μF).IsMulRightInvariant :=
    transportOrbitSubgroupMeasure_isMulRightInvariant hC μF
  obtain ⟨μC, _, _, _, νG, hνG, hE⟩ := exists_divisionFibreAdelicMeasures D δ hdiv hG μF x hx
  have : IsFiniteMeasureOnCompacts νG := hνG.regular.toIsFiniteMeasureOnCompacts
  have hint := integrable_divisionTwistedOrbitFunction_of_isClosed D x.val
    hclosed νG φ
  have hνN := isCompatible_transportOrbitMeasures hC (Measure.haar : Measure Nd) μF νF hνF
  have h1 := twistedOrbitalIntegral_eq_divisionCanonicalNormOne D hdiv hG x φ μC νG hνG
    (transportOrbitSubgroupMeasure hC μF) hE _ hνN hint
  rw [twistedOrbitalIntegral_eq_zero_of_vanishingRealFactor D S fLocal U φ hf x.val ho
    Measure.haar μC νG hνG] at h1
  exact (smul_eq_zero.mp h1.symm).resolve_left (by positivity)

include hf in
/-- At rational points the adelic vanishing descends to the canonical norm-one average. -/
theorem divisionNormOneFibreOrbitalIntegral_eq_zero_of_obstructedRealFactor
    (δ : Aˣ) [Fact (Langlands.JacquetLanglands.IsRegular F A (D.involution.twistedNorm δ))]
    (hG : IsConnectedReductive Gd)
    (μF : Measure (divisionNormOneFibreCentralizer D δ)) [μF.IsHaarMeasure] [μF.Regular]
    [μF.IsMulRightInvariant] (νF : Measure (LeftQuotient (divisionNormOneFibreCentralizer D δ)))
    (hνF : IsCompatible (divisionNormOneFibreCentralizer D δ) (Measure.haar : Measure Nd) μF νF)
    (x : Nd) (hxr : x ∈ rationalNormOneSubgroup F Gd)
    (hx : (s).twistedNorm (coord x.val) = (s).twistedNorm (baseChangeUnit (Adeles E) δ))
    (ho : HasObstructedRealFactor D S fLocal x.val) :
    divisionNormOneFibreOrbitalIntegral D δ νF (canonicalNormOneTest F Gd hG φ) x hx = 0 := by
  have hdiv : D.IsDivision := fun _ hz => isUnit_iff_ne_zero.mpr hz
  exact divisionNormOneFibreOrbitalIntegral_eq_zero_of_vanishingRealFactor D S fLocal U φ hf
    δ hG μF νF hνF x (isClosed_divisionTwistedOrbit_of_rational D hdiv hG hxr) hx
    (HasObstructedRealFactor.vanishing D S fLocal ho)

end Langlands.Shimura.HarrisClozel
