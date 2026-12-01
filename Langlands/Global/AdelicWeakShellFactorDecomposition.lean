import Langlands.Global.AdelicWeakShellLowerCombination

/-! # A Levi-level model of a proper shell from factor decompositions

Let `J` be a nonempty standard index. Suppose that on the shell of `J`, at the split point with
coordinates `y` and the compact point `k`, the function `u₀ x` is the half-modulus of `P_J` times
a finite combination `∑_j α x j y k · φ x j` of functions on `M_J(𝔸)`, and `v₀` is the
half-modulus times `∑_l β l y k · Φ l`. The normalized product of `u₀ x` and `v₀` is then the
combination, over the pairs `(j, l)`, of the lower truncated pairing integrands of `φ x j` and
`Φ l` with coefficients `α x j y k · conj (β l y k)`. With measurable, polynomially bounded
factor coefficients, the hypotheses of `WeakShellLeviModelOfLowerCombinationStatement` on the
coefficients follow, and the Levi-level model holds once the lower comparisons and the averaging
identity are given for the pairs.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj ENNReal NNReal Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints AdelicSubgroupPoints PositiveRealTorus
  AdelicGroupPoints.ParabolicIwasawaMeasure AdelicSiegelFactors ArthurTruncation

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p fam.bot) K)
  (C : CompactFactors F G (Standard.unipotentScheme fam.i fam.ν ∅)
    (Standard.leviScheme fam.i fam.ν ∅))

private local instance weakShellFactorAffineHom (Q : StandardIndex F G fam.i fam.ν) :
    IsAffineHom (fam.M Q).X.hom :=
  (fam.isCompatible Q).levi.isConnectedReductive.isAffineHom
private local instance weakShellFactorAffine (Q : StandardIndex F G fam.i fam.ν) :
    IsAffine (fam.M Q).X.left :=
  fam.affineM Q
private local instance weakShellFactorFiniteType (Q : StandardIndex F G fam.i fam.ν) :
    LocallyOfFiniteType (fam.M Q).X.hom :=
  fam.finiteTypeM Q

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "M" => fam.M J
local notation "T" => fam.T
local notation "low" => fam.intrinsicStandardFamily J
set_option quotPrecheck false in
local notation "IdxL" => StandardIndex F (fam.M J) (low).i (low).ν
local notation "X" => (fam.relativeSimpleRoots J → ℝ)
local notation "e" => fam.relativeSplitCoordinatesEquiv J
local notation "Γ" => parabolicRationalNormOneSubgroup (F := F) (fam.p J)
local notation "Y" => LeftCosetSpace Γ
local notation "dY" => LeftCosetSpace.haarQuotientMeasure Γ
  (isDiscrete_parabolicRationalNormOneSubgroup (fam.p J))
local notation "dM" => normOneRationalQuotientHaarMeasure F M
local notation "dk" => compactHaarProbability F G K hK.isCompact
set_option quotPrecheck false in
local notation "KM" => K.comap (map F M G (fam.l J ≫ fam.p J)).toMonoidHom
local notation "Lₗ(" I ", " h ")" => fam.intrinsicStandardIndex J I h
local notation "cutoff" => fam.intrinsicLeviTruncationParameter J
set_option quotPrecheck false in
local notation "hm" => fun y : X => fam.halfModulus J (fam.relativeParabolicSplitPoint J ((e).symm y))

/-- The half-modulus of a parabolic is a real number. -/
private theorem star_halfModulus_index (I : Idx) (b : AdelicGroupPoints F (fam.P I)) :
    starRingEnd ℂ (fam.halfModulus I b) = fam.halfModulus I b := by
  rw [halfModulus_eq_sqrt]
  exact Complex.conj_ofReal _

/-- The half-modulus of a parabolic does not vanish. -/
private theorem halfModulus_ne_zero_index (I : Idx) (b : AdelicGroupPoints F (fam.P I)) :
    fam.halfModulus I b ≠ 0 :=
  parameterPower_ne_zero _ _

/-- The central translate by the unit is the identity. -/
private theorem centralTranslate_one_eq (f : AdelicGroupPoints F G → ℂ) :
    fam.centralTranslate (1 : fam.positiveSplitComponent fam.top) f = f := by
  funext g
  change f (g * map F (fam.P fam.top) G (fam.p fam.top) 1) = f g
  rw [map_one, mul_one]

/-- **The normalized shell product of two factor decompositions.** If, at the split point with
coordinates `y`, at `k` and at every norm-one Levi point `m`, `u` is the half-modulus times
`∑_j α j y k · φ j (m)` and `v` the half-modulus times `∑_l β l y k · Φ l (m)`, then the
normalized Levi function of `u · conj v` at `(e⁻¹ y, k)` is the sum over the pairs `(j, l)` of
`α j y k · conj (β l y k)` times the lower truncated pairing integrand of `φ j` and `Φ l`. -/
theorem normalizedCharacteristicShellLeviFunction_eq_sum_prod {Iu Iv : Type} [Fintype Iu]
    [Fintype Iv] (u v : Y → ℂ) (α : Iu → X → K → ℂ) (β : Iv → X → K → ℂ)
    (φ : Iu → AdelicGroupPoints F M → ℂ) (Φ : Iv → AdelicGroupPoints F M → ℂ)
    (hu : ∀ (y : X) (k : K) (m : normOneSubgroup F M),
      u (fam.characteristicShellCoordinates J hK ((1, ((e).symm y, m)), k)) =
        hm y * ∑ j, α j y k * φ j m)
    (hv : ∀ (y : X) (k : K) (m : normOneSubgroup F M),
      v (fam.characteristicShellCoordinates J hK ((1, ((e).symm y, m)), k)) =
        hm y * ∑ l, β l y k * Φ l m)
    (y : X) (k : K) (q : NormOneRationalQuotient F M) :
    fam.normalizedCharacteristicShellLeviFunction J hK (fun q => u q * star (v q)) ((e).symm y) k q =
      ∑ p : Iu × Iv, α p.1 y k * starRingEnd ℂ (β p.2 y k) *
        (low).truncatedPairingIntegrand 1 (φ p.1) (Φ p.2) q := by
  have hq : LeftCosetSpace.mk (rationalNormOneSubgroup F M) (Quotient.out q) = q :=
    Quotient.out_eq q
  rw [← hq]
  simp only [normalizedCharacteristicShellLeviFunction, characteristicShellLeviCoordinates_mk]
  rw [hu, hv]
  rw [hq]
  simp only [truncatedPairingIntegrand, (low).centralTranslate_one_eq]
  have hs : star (hm y) = hm y := fam.star_halfModulus_index J _
  have h0 : hm y ≠ 0 := fam.halfModulus_ne_zero_index J _
  have key : ∀ a b : ℂ, (hm y ^ 2)⁻¹ * ((hm y * a) * star (hm y * b)) = a * star b := by
    intro a b
    rw [star_mul', hs]
    field_simp
  refine (key _ _).trans ?_
  rw [Fintype.sum_prod_type, star_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [star_mul', Complex.star_def]
  ring

/-- **A Levi-level model of a proper shell from factor decompositions.** The hypotheses of
`WeakShellLeviModelOfLowerCombinationStatement`, with the decomposition of the normalized product
replaced by factor decompositions of `u₀ x` and `v₀`: at the split point with coordinates `y`,
at `k` and at every norm-one Levi point `m`, `u₀ x` is the half-modulus of `P_J` times
`∑_j α x j y k · φ x j (m)` and `v₀` the half-modulus times `∑_l β l y k · Φ l (m)`, with factor
coefficients measurable on `X × K` and bounded by a constant times a power of `1 + ‖y‖`. The
terms are the pairs `(j, l)`; the averaging identity and the lower comparisons are assumed for
the pair coefficients `α x j y k · conj (β l y k)`, the lower data `Ei x (j, l)` and the
functions `φ x j`, `Φ l`. Then `u₀`, `v₀` and `data` have a Levi-level model on `J`. -/
def WeakShellLeviModelOfFactorDecompositionStatement
    (hKM : IsIwasawaCompact ((low).p (low).bot) KM) : Prop :=
  IsMaximalCompactSubgroup F M KM →
  ∀ (CM : CompactFactors F M (Standard.unipotentScheme (low).i (low).ν ∅)
      (Standard.leviScheme (low).i (low).ν ∅)), IsRationalCovering CM →
  J.val.Nonempty →
  ∀ {vol : Idx → ℝ} {volM : IdxL → ℝ}, fam.IsTruncationHaarWeight hK vol →
    (low).IsTruncationHaarWeight hKM volM →
  ∀ (sc : Idx → ℝ≥0), (∀ (I : Idx) (hI : I ≤ J),
      MeasurePreserving (normOnePointsIso (fam.intrinsicNestedLeviIso J I hI))
        (Measure.haar : Measure (normOneSubgroup F ((low).M (Lₗ(I, hI)))))
        ((sc I : ℝ≥0∞) • (Measure.haar : Measure (normOneSubgroup F (fam.M I))))) →
  ∀ {m n : ℕ} (eT : V T ≃ₗ[ℝ] (Fin m → ℝ)) (T₀ : V T) (R₀ δ : ℝ), 0 < δ →
  ∀ (u₀ : (Fin n → ℝ) → Y → ℂ) (v₀ : Y → ℂ)
    (data : (Fin n → ℝ) → ∀ I : Idx, fam.UnitaryPairingExpansion I) (B₀ : Set (Fin n → ℝ))
    {Iu Iv : Type} [Fintype Iu] [Fintype Iv]
    (α : (Fin n → ℝ) → Iu → X → K → ℂ) (β : Iv → X → K → ℂ)
    (φ : (Fin n → ℝ) → Iu → AdelicGroupPoints F M → ℂ) (Φ : Iv → AdelicGroupPoints F M → ℂ)
    (Ei : (Fin n → ℝ) → Iu × Iv → ∀ L : IdxL, (low).UnitaryPairingExpansion L),
    (∀ (x : Fin n → ℝ) (r : adelicPoints F G (SubgroupFunctor.range (fam.iU J ≫ fam.p J)))
      (b : relativePositiveSubgroup (fam.l J ≫ fam.p J) (fam.a J)) (q : normOneSubgroup F M)
      (k : K), u₀ x (fam.characteristicShellCoordinates J hK ((r, (b, q)), k)) =
        u₀ x (fam.characteristicShellCoordinates J hK ((1, (b, q)), k))) →
    (∀ (r : adelicPoints F G (SubgroupFunctor.range (fam.iU J ≫ fam.p J)))
      (b : relativePositiveSubgroup (fam.l J ≫ fam.p J) (fam.a J)) (q : normOneSubgroup F M)
      (k : K), v₀ (fam.characteristicShellCoordinates J hK ((r, (b, q)), k)) =
        v₀ (fam.characteristicShellCoordinates J hK ((1, (b, q)), k))) →
    (∀ x ∈ B₀, ∀ I : Idx, I ≤ J → (data x I).IsRegular) →
    (∀ x ∈ B₀, ∀ (p : Iu × Iv) (L : IdxL), (Ei x p L).IsRegular) →
    (∀ x ∈ B₀, ∀ (y : X) (k : K) (q : normOneSubgroup F M),
      u₀ x (fam.characteristicShellCoordinates J hK ((1, ((e).symm y, q)), k)) =
        hm y * ∑ j, α x j y k * φ x j q) →
    (∀ (y : X) (k : K) (q : normOneSubgroup F M),
      v₀ (fam.characteristicShellCoordinates J hK ((1, ((e).symm y, q)), k)) =
        hm y * ∑ l, β l y k * Φ l q) →
    (∀ x ∈ B₀, ∀ j : Iu, Measurable (fun p : X × K => α x j p.1 p.2)) →
    (∀ l : Iv, Measurable (fun p : X × K => β l p.1 p.2)) →
    (∃ (Cα : ℝ) (r : ℕ), 0 ≤ Cα ∧ ∀ x ∈ B₀, ∀ (j : Iu) (y : X) (k : K),
      ‖α x j y k‖ ≤ Cα * (1 + ‖y‖) ^ r) →
    (∃ (Cβ : ℝ) (s : ℕ), 0 ≤ Cβ ∧ ∀ (l : Iv) (y : X) (k : K),
      ‖β l y k‖ ≤ Cβ * (1 + ‖y‖) ^ s) →
    (∀ x ∈ B₀, ∀ (I : Idx) (hI : I ≤ J) (y : X) (c' : (low).relativeSimpleRoots (Lₗ(I, hI)) → ℝ),
      ∑ p : Iu × Iv, (∫ k, α x p.1 y k * starRingEnd ℂ (β p.2 y k) ∂dk) *
          (Ei x p (Lₗ(I, hI))).eval c' =
        ((sc I : ℝ) : ℂ) * (data x I).eval (fam.nestedRelativeSplitAdd hI (y, c'))) →
    (∀ x ∈ B₀, ∀ t ∈ fam.truncationSector eT δ, ∀ s ∈ fam.truncationSector eT δ,
      fam.IsRegularTruncationParameter R₀ (eT.symm t) → ‖s‖ ≤ ‖t‖ →
      IntegrableOn (fun q => u₀ x q * star (v₀ q))
        (fam.presentedCharacteristicShellLift J hK C T₀ (eT.symm t) (eT.symm s)) dY) →
    (∀ δM : ℝ, 0 < δM → ∃ (B ε : ℝ), 0 ≤ B ∧ 0 < ε ∧
      ∀ x ∈ B₀, ∀ (p : Iu × Iv), ∀ τ ∈ (low).truncationSector eT δM,
        (low).IsRegularTruncationParameter R₀ (eT.symm τ) →
        IntegrableOn ((low).truncatedPairingIntegrand 1 (φ x p.1) (Φ p.2))
            ((low).truncationRegion hKM CM (cutoff T₀) (eT.symm τ)) dM ∧
          ‖(low).truncatedPairing hKM CM (cutoff T₀) (eT.symm τ) 1 (φ x p.1) (Φ p.2) -
            (low).regularizedPairing volM (Ei x p) (eT.symm τ)‖ ≤ B * Real.exp (-(ε * ‖τ‖))) →
    fam.HasWeakShellLeviModel J hK C eT T₀ R₀ vol u₀ v₀ data δ B₀

/-- The terms are the pairs `(j, l)` with coefficients `α x j y k · conj (β l y k)`: the
decomposition is `normalizedCharacteristicShellLeviFunction_eq_sum_prod`, the coefficient bound
is the product of the factor bounds, and the integrability of the coefficients follows from
their measurability and boundedness on `K` and on `Kx × K` (finite measures). Then
`weakShellLeviModel_of_lowerCombination` applies. -/
theorem weakShellLeviModel_of_factorDecomposition
    (hKM : IsIwasawaCompact ((low).p (low).bot) KM) :
    fam.WeakShellLeviModelOfFactorDecompositionStatement J hK C hKM := by
  intro hmax CM hCM hJ vol volM hvol hvolM sc hsc m n eT T₀ R₀ δ hδ u₀ v₀ data B₀ Iu Iv _ _
    α β φ Φ Ei hu hv hdata hEi hufac hvfac hαm hβm hαb hβb havg hlift hlow
  obtain ⟨Cα, r, hCα, hαb⟩ := hαb
  obtain ⟨Cβ, s, hCβ, hβb⟩ := hβb
  let c : (Fin n → ℝ) → Iu × Iv → X → K → ℂ :=
    fun x p y k => α x p.1 y k * starRingEnd ℂ (β p.2 y k)
  have hcm : ∀ x ∈ B₀, ∀ p : Iu × Iv, Measurable (fun q : X × K => c x p q.1 q.2) :=
    fun x hx p => (hαm x hx p.1).mul (Complex.continuous_conj.measurable.comp (hβm p.2))
  have hcb : ∀ x ∈ B₀, ∀ (p : Iu × Iv) (y : X) (k : K),
      ‖c x p y k‖ ≤ (Cα * Cβ) * (1 + ‖y‖) ^ (r + s) := by
    intro x hx p y k
    have h1 : 0 ≤ 1 + ‖y‖ := by positivity
    calc ‖c x p y k‖ = ‖α x p.1 y k‖ * ‖β p.2 y k‖ := by
          simp only [c, norm_mul, RCLike.norm_conj]
      _ ≤ (Cα * (1 + ‖y‖) ^ r) * (Cβ * (1 + ‖y‖) ^ s) :=
          mul_le_mul (hαb x hx p.1 y k) (hβb p.2 y k) (norm_nonneg _)
            (mul_nonneg hCα (pow_nonneg h1 _))
      _ = (Cα * Cβ) * (1 + ‖y‖) ^ (r + s) := by ring
  refine fam.weakShellLeviModel_of_lowerCombination J hK C hKM hmax CM hCM hJ hvol hvolM sc hsc
    eT T₀ R₀ δ hδ u₀ v₀ data B₀ c (fun x p => φ x p.1) (fun _ p => Φ p.2) Ei hu hv hdata hEi
    ?_ havg hlift ?_ ⟨Cα * Cβ, r + s, mul_nonneg hCα hCβ, hcb⟩ hlow
  · intro x hx p
    refine ⟨fun y => ?_, fun Kx hKx => ?_⟩
    · exact Integrable.of_bound ((hcm x hx p).comp measurable_prodMk_left).aestronglyMeasurable
        ((Cα * Cβ) * (1 + ‖y‖) ^ (r + s)) (Filter.Eventually.of_forall fun k => hcb x hx p y k)
    · have : IsFiniteMeasure (volume.restrict Kx) :=
        isFiniteMeasure_restrict.mpr hKx.measure_lt_top.ne
      obtain ⟨R, hR⟩ := hKx.isBounded.exists_norm_le
      refine Integrable.of_bound (hcm x hx p).aestronglyMeasurable
        ((Cα * Cβ) * (1 + R) ^ (r + s)) ?_
      have hmem : ∀ᵐ y ∂(volume.restrict Kx), y ∈ Kx := ae_restrict_mem hKx.measurableSet
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hmem] with q hq
      refine (hcb x hx p q.1 q.2).trans ?_
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith [hR q.1 hq]) _) (mul_nonneg hCα hCβ)
  · intro x hx y k q
    exact fam.normalizedCharacteristicShellLeviFunction_eq_sum_prod J hK (u₀ x) v₀ (α x) β (φ x)
      Φ (hufac x hx) hvfac y k q

end Langlands.Global.StandardParabolicFamily
