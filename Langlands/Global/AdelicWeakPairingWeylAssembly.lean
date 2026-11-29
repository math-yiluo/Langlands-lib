import Langlands.Global.AdelicWeakOrthogonalityFromWeylPresentation
import Langlands.Global.AdelicWeakConstantTermUnitaryComponents
import Langlands.Global.AdelicWeakPairingFixedPolynomialComparison
import Langlands.Global.AdelicIdentityWeylPairingAssembly
import Langlands.Global.AdelicTruncationCorootPairing
import Langlands.Global.AdelicTruncationAffineDenominators

/-! # Assembly of the regularized Weyl pairing from the equal-Levi terms -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter MeasureTheory Set
open scoped CategoryTheory.MonObj Topology

set_option autoImplicit false

namespace Langlands.Global

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints Automorphic.GroupSchemeFunctions
  AdelicSiegelFactors ImaginaryAxis Langlands.Analysis.Meromorphic
  Langlands.Aubert.General.RationalPointFamily StandardParabolicFamily

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

/-- The inducing part of the weak Eisenstein term on a dense open part of the imaginary
axis. The equal-Levi intertwiners have fixed square-integrable vectors and holomorphic
coefficients. The identity term is the original vector with coefficient one, and the
remainder is orthogonal on each positive slice. -/
def EqualLeviEisensteinInducingPartStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (fam : StandardParabolicFamily F G) (K : Subgroup (AdelicGroupPoints F G))
    (hK : IsIwasawaCompact (fam.p fam.bot) K),
  IsMaximalCompactSubgroup F G K →
  (∀ Q, IsMaximalCompactSubgroup F (fam.M Q)
    (K.comap (map F (fam.M Q) G (fam.l Q ≫ fam.p Q)).toMonoidHom)) →
  IsPositiveTorusCompatible F G fam.T fam.i fam.ν fam.T (𝟙 fam.T) K →
  ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N)), 0 < N → IsClosedSubgroup rho →
  ∀ (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth)
    (P : StandardIndex F G fam.i fam.ν) (φ : AdelicGroupPoints F G → ℂ),
  P ≠ fam.top →
  IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc (fam.p P) (fam.iU P) (fam.l P) φ →
  ∀ (r : ParabolicRootPresentation (fam.p P) (fam.l P) (fam.a P))
    (_ : Mono r.data.i.hom.hom.left) (_ : Fintype (relativeWeylGroup r.data.i))
    (_ : Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left)
    (hA : IsSplitTorus (fam.A P).toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    (E : ComplexCharacterParameter F (fam.P P) → AdelicGroupPoints F G → ℂ)
    (D : Set (ComplexCharacterParameter F (fam.P P))),
    range (imaginaryParameter F (fam.P P)) ⊆ D →
    (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) D) →
    (∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam →
      E lam = (fam.isIwasawaCompact_index hK P).eisensteinSeries φ lam) →
  ∀ {n : ℕ} (full : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (fam.P P)),
  ∃ (count : StandardIndex F G fam.i fam.ν → ℕ)
    (a : ∀ Q, Fin (count Q) → normalizerPoints fam.i)
    (c : ∀ Q, Fin (count Q) → (fam.M Q ⟶ fam.M P))
    (π : ∀ Q, Fin (count Q) → (fam.P Q ⟶ fam.M Q))
    (vectors : ∀ Q, Fin (count Q) → AdelicGroupPoints F G → ℂ)
    (coeff : ∀ Q, Fin (count Q) → (Fin n → ℂ) → ℂ)
    (U : Set (Fin n → ℂ)) (S : Set (Fin n → ℝ)) (identity : Fin (count P)),
    IsOpen U ∧ range imaginarySlice ⊆ U ∧ IsOpen S ∧ Dense S ∧
    (∀ Q i, fam.l Q ≫ π Q i = 𝟙 (fam.M Q)) ∧
    (∀ Q i, IsWeylConjugation (fam.p P) (fam.l P) (fam.p Q) (fam.l Q) (a Q i).val (c Q i)) ∧
    (∀ Q i, schemeWeylCharacterAction fam.i (QuotientGroup.mk (a Q i) : relativeWeylGroup fam.i)⁻¹ ''
      Q.val = P.val) ∧
    (∀ Q i, IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc
      (fam.p Q) (fam.iU Q) (fam.l Q) (vectors Q i)) ∧
    (∀ Q i, DifferentiableOn ℂ (coeff Q i) U) ∧
    (QuotientGroup.mk (a P identity) : relativeWeylGroup fam.i) = 1 ∧
    (∀ i : Fin (count P), (QuotientGroup.mk (a P i) : relativeWeylGroup fam.i) = 1 → i = identity) ∧
    vectors P identity = φ ∧ (∀ x, coeff P identity (imaginarySlice x) = 1) ∧
    ∀ x ∈ S, ∀ Q, ∃ EQ : AdelicGroupPoints F G → ℂ,
      fam.IsWeakConstantTerm hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho Q
        (E (realChart full (imaginarySlice x))) EQ ∧
      fam.IsSquareIntegrableOrthogonal K hK.isCompact rho hsmooth hcalc Q
        (EQ - ∑ i, coeff Q i (imaginarySlice x) •
          (fam.isIwasawaCompact_index hK Q).parameterTwist (vectors Q i)
            (weylParameter (fam.l P) (c Q i) (π Q i) (realChart full (imaginarySlice x))))

/-- The equal-Levi inducing part yields the normalized Weyl presentation of the regularized
weak pairing at the identity central translate. -/
def RegularizedWeakPairingWeylAssemblyStatement : Prop :=
  EqualLeviEisensteinInducingPartStatement → RegularizedWeakPairingWeylPresentationStatement

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxHeartbeats 500000 in
theorem regularizedWeakPairingWeylAssembly : RegularizedWeakPairingWeylAssemblyStatement := by
  classical
  intro hInducing hConv F _ _ G _ _ _ fam K hK hmax hLevi hTorus N d rho hN hrho hsmooth hcalc
    P Φ φ ψ hP hΦ hφ hψ r hi hW hF hA hT E D hD hE hReg n full vol R L expansion
    representative domain generic hDense hExp hRep v hv hSpan hPos
  obtain ⟨count, a, c, π, vectors, coeff, U, S, identity, hU, hAxisU, hS, hDenseS, hπ, hConj,
    hMatch, hVectors, hCoeff, hIdentity, hUnique, hVectorId, hCoeffId, hPart⟩ :=
      hInducing F G fam K hK hmax hLevi hTorus rho hN hrho hsmooth hcalc P φ hP hφ
        r hi hW hF hA hT E D hD hE hReg full
  obtain ⟨x₀, hx₀⟩ := hDense.nonempty
  have hWeakExists (Q : StandardIndex F G fam.i fam.ν) : ∃ ψQ : AdelicGroupPoints F G → ℂ,
      fam.IsWeakConstantTerm hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho Q Φ ψQ := by
    obtain ⟨_, ψQ, _, _, _, hψQ, _, _⟩ := (hExp x₀ hx₀).1 Q
    exact ⟨ψQ, hψQ⟩
  choose ψQ hψQ using hWeakExists
  choose size freq component hDistinct hSum hExponent hAutomorphic hIntegrable using fun Q =>
    weakConstantTermUnitaryComponents hConv F G K rho hsmooth hcalc hmax hrho fam hK Φ hΦ Q (ψQ Q) (hψQ Q)
  choose poly hPoly using fun Q (i : Fin (count Q)) (j : Fin (size Q)) =>
    fam.normalizedPairingCorootPolynomial Q (fam.isIwasawaCompact_index hK Q) (hVectors Q i).2.1
      (hExponent Q j) (parameterRealPart_imaginaryParameter (freq Q j))
      (hIntegrable Q j (vectors Q i) (hVectors Q i))
  let Idx := StandardIndex F G fam.i fam.ν
  let : Finite Idx := fam.finite_standardIndex
  let : Fintype Idx := Fintype.ofFinite _
  let Label := Σ Q : Idx, Fin (count Q) × Fin (size Q)
  let q (l : Label) := l.1
  let point (l : Label) := a l.1 l.2.1
  let conj (l : Label) := c l.1 l.2.1
  let retract (l : Label) := π l.1 l.2.1
  let shift (l : Label) := freq l.1 l.2.2
  let symbol (l : Label) := poly l.1 l.2.1 l.2.2
  let weight (l : Label) (s : Fin n → ℂ) := (vol l.1 : ℂ) * coeff l.1 l.2.1 s
  let z (l : Label) := fam.weylConeCorootValue P (q l) full (conj l) (retract l) (shift l)
  let Slot := Σ l : Label, fam.relativeSimpleRoots (q l)
  let lin (p : Slot) : (Fin n → ℂ) →ₗ[ℂ] ℂ :=
    (complexParameterPairingAt (fam.P (q p.1)) (fam.relativeCoroot (q p.1) p.2)).comp
      ((weylParameter (fam.l P) (conj p.1) (retract p.1)).comp (realChart full).toLinearMap)
  let offset (p : Slot) := -fam.corootValue (q p.1)
    (imaginaryParameter F (fam.P (q p.1)) (shift p.1)) p.2
  have hZ (l : Label) (α : fam.relativeSimpleRoots (q l)) (s : Fin n → ℂ) :
      z l s α = lin ⟨l, α⟩ s + offset ⟨l, α⟩ := by
    simp only [z, weylConeCorootValue, lin, offset, corootValue, sub_eq_add_neg, map_add, map_neg,
      LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rfl
  have hNonzero (p : Slot) : ∃ x : Fin n → ℝ, lin p (imaginarySlice x) + offset p ≠ 0 := by
    obtain ⟨l, α⟩ := p
    let : IsIso (conj l) := (hConj l.1 l.2.1).isIso
    obtain ⟨x, hx⟩ := fam.exists_imaginary_weylCoroot_ne_zero (q l) P (realChart full)
      (conj l) (retract l) (hπ l.1 l.2.1) (-imaginaryParameter F (fam.P (q l)) (shift l)) α
    refine ⟨x, ?_⟩
    rw [← hZ]
    simpa only [z, weylConeCorootValue, sub_eq_add_neg] using hx
  let regularSet := imaginarySlice ⁻¹' affineNonzeroRegion lin offset
  obtain ⟨_, _, hOpenRegular, hDenseRegular⟩ := affineNonzeroRegion_open_dense lin offset hNonzero
  let common := generic ∩ S ∩ regularSet
  have hDenseCommon : Dense common :=
    (hDense.inter_of_isOpen_right hDenseS hS).inter_of_isOpen_right hDenseRegular hOpenRegular
  have hCoroot (x : Fin n → ℝ) (hx : x ∈ regularSet) (l : Label) (α : fam.relativeSimpleRoots (q l)) :
      z l (imaginarySlice x) α ≠ 0 := by
    rw [hZ]
    exact hx ⟨l, α⟩
  have hEventually : ∀ᶠ k : ℕ in atTop, fam.IsRegularTruncationParameter R ((k : ℝ) • v) := by
    have hRoots (α) (hα : α ∈ simpleRelativeRoots fam.i fam.ν) :
        ∀ᶠ k : ℕ in atTop, R ≤ eval fam.T α ((k : ℝ) • v) := by
      simp only [map_smul, smul_eq_mul]
      exact ((tendsto_mul_const_atTop_of_pos (hPos α hα)).mpr
        tendsto_natCast_atTop_atTop).eventually_ge_atTop R
    filter_upwards [(eventually_all_finite fam.finite_simpleRoots).mpr hRoots] with k hk
    exact ⟨Submodule.smul_mem _ _ hSpan, hk⟩
  refine ⟨Label, inferInstance, q, point, conj, retract, shift, symbol, weight,
    fun l => hπ l.1 l.2.1, fun l => hConj l.1 l.2.1, fun l => hMatch l.1 l.2.1, ?_, ?_, ?_⟩
  · filter_upwards [hEventually] with k hk
    let T := (k : ℝ) • v
    obtain ⟨hDomain, hAxis, hHol, hEq⟩ := hRep T hk
    refine ⟨domain T ∩ U, common, hDomain.inter hU, subset_inter hAxis hAxisU, hDenseCommon,
      hHol.mono inter_subset_left, fun l => ((hCoeff l.1 l.2.1).const_mul _).mono inter_subset_right, ?_⟩
    intro x hx
    have hxGeneric := hx.1.1
    have hxS := hx.1.2
    have hxReg := hx.2
    refine ⟨hCoroot x hxReg, ?_⟩
    rw [hEq x hxGeneric]
    let lam := realChart full (imaginarySlice x)
    let eta (Q : Idx) (i : Fin (count Q)) := weylParameter (fam.l P) (c Q i) (π Q i) lam
    let mu (Q : Idx) (j : Fin (size Q)) := imaginaryParameter F (fam.P Q) (freq Q j)
    have hImaginary : lam = imaginaryParameter F (fam.P P) (full x) := by
      change realChart full (imaginarySlice x) = _
      rw [show imaginarySlice x = (fun j => (x j : ℂ) * Complex.I) from funext fun _ => mul_comm _ _,
        realChart_I_mul]
    have hQPair (Q : Idx) : (expansion x Q).regularizedConeIntegral T =
        ∑ i, ∑ j, coeff Q i (imaginarySlice x) * regularizedOrthantTerm (fam.weightCoordinate Q T)
          (poly Q i j) (fam.corootValue Q (eta Q i - mu Q j)) := by
      obtain ⟨EQ, hEQ, hOrth⟩ := hPart x hxS Q
      have hh : (expansion x Q).IsRegular :=
        (expansion x Q).isRegular_of_mem_genericParameterRegion hxGeneric ((hExp x hxGeneric).2 Q)
      have hΨ : fam.IsWeakConstantTerm hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho Q Φ
          (∑ j, component Q j) := (hSum Q) ▸ hψQ Q
      exact fam.weakPairingFixedPolynomialComparison Q hK rho hsmooth hcalc (vectors Q) (component Q)
        (eta Q) (mu Q) (fun i => coeff Q i (imaginarySlice x)) (poly Q) (E lam) Φ EQ (expansion x)
        (hExp x hxGeneric).1 hEQ hΨ (hVectors Q) hOrth hh
        (fun i j => by
          simp only [eta, mu, hImaginary, weylParameter_imaginaryParameter, map_sub,
            parameterRealPart_imaginaryParameter, sub_zero])
        (fun i j α => hCoroot x hxReg ⟨Q, i, j⟩ α)
        (fun i j y b hlog => ⟨(hPoly Q i j (eta Q i) y).1, (hPoly Q i j (eta Q i) y).2 b hlog⟩) T
    change fam.regularizedPairing vol (expansion x) T =
      ∑ l : (Σ Q : Idx, Fin (count Q) × Fin (size Q)),
        weight l (imaginarySlice x) * regularizedOrthantTerm (fam.weightCoordinate (q l) (0 + T))
          (symbol l) (z l (imaginarySlice x))
    rw [Fintype.sum_sigma]
    simp only [regularizedPairing, finsum_eq_sum_of_fintype, hQPair, Fintype.sum_prod_type,
      weight, zero_add, Finset.mul_sum, mul_assoc]
    rfl
  · rintro ⟨Q, i, j⟩ ⟨hQ, hW⟩ x
    change Q = P at hQ
    subst Q
    have hi := hUnique i hW
    subst i
    simp only [weight, hCoeffId, mul_one]
  · let Retained := {l : Label // q l = P ∧ (QuotientGroup.mk (point l) : relativeWeylGroup fam.i) = 1}
    let index (j : Fin (size P)) : Retained := ⟨⟨P, identity, j⟩, rfl, hIdentity⟩
    have hIndex : Function.Bijective index := by
      refine ⟨?_, ?_⟩
      · intro i j h
        have hp := congrArg Subtype.val h
        exact congrArg Prod.snd ((Sigma.mk.inj_iff.mp hp).2.eq)
      · rintro ⟨⟨Q, i, j⟩, hQ, hW⟩
        change Q = P at hQ
        subst Q
        have hi := hUnique i hW
        subst i
        exact ⟨j, rfl⟩
    let e := Equiv.ofBijective index hIndex
    let parts (l : Retained) := component P (e.symm l)
    have hParts : ψ = ∑ l, parts l := by
      rw [hψ.unique (hψQ P), hSum P, ← Equiv.sum_comp e parts]
      simp only [parts, Equiv.symm_apply_apply]
    refine fam.identityWeylNormalizedPairing P q point shift symbol (fun _ => (vol P : ℂ))
      K hK.isCompact φ ψ parts (vol P) hParts (fun _ => rfl) ?_
    intro l x b hlog
    obtain ⟨j, rfl⟩ := hIndex.2 l
    have he : e.symm (index j) = j := e.symm_apply_apply j
    have ht : (fam.isIwasawaCompact_index hK P).parameterTwist φ 0 = φ := by
      funext g
      simp [IsIwasawaCompact.parameterTwist, IsIwasawaCompact.heightPower]
    have h := hPoly P identity j 0 x
    change Integrable (fam.squareIntegrablePairingIntegrand K P x.val φ (component P (e.symm (index j))))
        (fam.squareIntegrablePairingMeasure K hK.isCompact P) ∧
      fam.normalizedPairing K hK.isCompact P x.val φ (component P (e.symm (index j))) =
        fam.identityWeylSpatialTerm P rfl (freq P j) (poly P identity j) 1 b
    simp only [he, identityWeylSpatialTerm, reindexCorootCoordinates_rfl, one_mul]
    simpa only [hVectorId, ht, zero_sub] using And.intro h.1 (h.2 b hlog)

end Langlands.Global
