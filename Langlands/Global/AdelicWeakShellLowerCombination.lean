import Langlands.Global.AdelicWeakShellLowerData
import Langlands.Global.AdelicWeakShellLowerComparison
import Langlands.Global.AdelicPairingExpansionCombination

/-! # A Levi-level model of a proper shell from lower truncation comparisons

Let `J` be a nonempty standard index. Suppose that on the shell of `J` the normalized product of
`u₀ x` and `v₀` is a finite combination, with coefficients `c x i y k` depending on the split
coordinate `y` and the compact variable `k`, of lower truncated pairing integrands of functions
`φ x i`, `Φ x i` on `M_J(𝔸)`, and that the lower truncated pairings of these functions are
close to the lower regularized pairings of fixed lower data `Ei x i`, with exponential decay in
the lower cutoff. This module takes for the lower data at `(y, k)` the same combination
`∑_i c x i y k · Ei x i` and obtains a Levi-level model of `u₀`, `v₀` and the ambient data on
`J`, provided the coefficients are integrable and polynomially bounded and the averages over the
compact of the coefficients, combined with the values of the `Ei x i`, give the Haar scale times
the ambient data at the nested split points.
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

private local instance weakShellCombinationAffineHom (Q : StandardIndex F G fam.i fam.ν) :
    IsAffineHom (fam.M Q).X.hom :=
  (fam.isCompatible Q).levi.isConnectedReductive.isAffineHom
private local instance weakShellCombinationAffine (Q : StandardIndex F G fam.i fam.ν) :
    IsAffine (fam.M Q).X.left :=
  fam.affineM Q
private local instance weakShellCombinationFiniteType (Q : StandardIndex F G fam.i fam.ν) :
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

/-- **A Levi-level model from lower truncation comparisons.** Let `J` be nonempty, `KM` maximal
compact in `M_J(𝔸)` with Iwasawa coverage for the intrinsic family of `M_J`, `CM` rational
covering compact factors of that family, `vol`, `volM` coroot Haar weights of the ambient and
the intrinsic family, `sc I` the Haar scales of the nested Levi isomorphisms for `I ≤ J`, and
`δ > 0`. Assume that `u₀ x` (for every `x`) and `v₀` are invariant under the unipotent radical
in the shell coordinates, and for `x ∈ B₀`: `data x I` is regular for `I ≤ J`; the lower data
`Ei x i L` are regular; the coefficients `c x i` are integrable in `k` for every `y` and on
`Kx × K` for every compact `Kx`; `∑_i (∫ c x i y k dk) · (Ei x i L_I).eval c'` is `sc I` times
`data x I` at the nested split point; `u₀ x · conj v₀` is integrable on the lifted shells; the
normalized product is `∑_i c x i y k` times the lower truncated pairing integrand of `φ x i`,
`Φ x i`; the coefficients are bounded by `Cc (1 + ‖y‖)^r` with `Cc`, `r` independent of `x`, `i`,
`y`, `k`; and for every lower sector opening `δM > 0` there are `B`, `ε > 0` such that for every
`τ` in the lower sector with `eT⁻¹ τ` regular above `R₀` the lower integrand of `φ x i`, `Φ x i`
is integrable on the lower region between the cutoffs `T₀ - π_J T₀` and `eT⁻¹ τ`, and the lower
truncated pairing there differs from the lower regularized pairing of `Ei x i` at `eT⁻¹ τ` by at
most `B e^{-ε ‖τ‖}`. Then `u₀`, `v₀` and `data` have a Levi-level model on `J`. -/
def WeakShellLeviModelOfLowerCombinationStatement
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
    {Ix : Type} [Fintype Ix] (c : (Fin n → ℝ) → Ix → X → K → ℂ)
    (φ Φ : (Fin n → ℝ) → Ix → AdelicGroupPoints F M → ℂ)
    (Ei : (Fin n → ℝ) → Ix → ∀ L : IdxL, (low).UnitaryPairingExpansion L),
    (∀ (x : Fin n → ℝ) (r : adelicPoints F G (SubgroupFunctor.range (fam.iU J ≫ fam.p J)))
      (b : relativePositiveSubgroup (fam.l J ≫ fam.p J) (fam.a J)) (q : normOneSubgroup F M)
      (k : K), u₀ x (fam.characteristicShellCoordinates J hK ((r, (b, q)), k)) =
        u₀ x (fam.characteristicShellCoordinates J hK ((1, (b, q)), k))) →
    (∀ (r : adelicPoints F G (SubgroupFunctor.range (fam.iU J ≫ fam.p J)))
      (b : relativePositiveSubgroup (fam.l J ≫ fam.p J) (fam.a J)) (q : normOneSubgroup F M)
      (k : K), v₀ (fam.characteristicShellCoordinates J hK ((r, (b, q)), k)) =
        v₀ (fam.characteristicShellCoordinates J hK ((1, (b, q)), k))) →
    (∀ x ∈ B₀, ∀ I : Idx, I ≤ J → (data x I).IsRegular) →
    (∀ x ∈ B₀, ∀ (i : Ix) (L : IdxL), (Ei x i L).IsRegular) →
    (∀ x ∈ B₀, ∀ i : Ix, (∀ y : X, Integrable (fun k : K => c x i y k) dk) ∧
      ∀ Kx : Set X, IsCompact Kx →
        Integrable (fun p : X × K => c x i p.1 p.2) ((volume.restrict Kx).prod dk)) →
    (∀ x ∈ B₀, ∀ (I : Idx) (hI : I ≤ J) (y : X) (c' : (low).relativeSimpleRoots (Lₗ(I, hI)) → ℝ),
      ∑ i, (∫ k, c x i y k ∂dk) * (Ei x i (Lₗ(I, hI))).eval c' =
        ((sc I : ℝ) : ℂ) * (data x I).eval (fam.nestedRelativeSplitAdd hI (y, c'))) →
    (∀ x ∈ B₀, ∀ t ∈ fam.truncationSector eT δ, ∀ s ∈ fam.truncationSector eT δ,
      fam.IsRegularTruncationParameter R₀ (eT.symm t) → ‖s‖ ≤ ‖t‖ →
      IntegrableOn (fun q => u₀ x q * star (v₀ q))
        (fam.presentedCharacteristicShellLift J hK C T₀ (eT.symm t) (eT.symm s)) dY) →
    (∀ x ∈ B₀, ∀ (y : X) (k : K) (q : NormOneRationalQuotient F M),
      fam.normalizedCharacteristicShellLeviFunction J hK (fun q => u₀ x q * star (v₀ q))
          ((e).symm y) k q =
        ∑ i, c x i y k * (low).truncatedPairingIntegrand 1 (φ x i) (Φ x i) q) →
    (∃ (Cc : ℝ) (r : ℕ), 0 ≤ Cc ∧ ∀ x ∈ B₀, ∀ (i : Ix) (y : X) (k : K),
      ‖c x i y k‖ ≤ Cc * (1 + ‖y‖) ^ r) →
    (∀ δM : ℝ, 0 < δM → ∃ (B ε : ℝ), 0 ≤ B ∧ 0 < ε ∧
      ∀ x ∈ B₀, ∀ (i : Ix), ∀ τ ∈ (low).truncationSector eT δM,
        (low).IsRegularTruncationParameter R₀ (eT.symm τ) →
        IntegrableOn ((low).truncatedPairingIntegrand 1 (φ x i) (Φ x i))
            ((low).truncationRegion hKM CM (cutoff T₀) (eT.symm τ)) dM ∧
          ‖(low).truncatedPairing hKM CM (cutoff T₀) (eT.symm τ) 1 (φ x i) (Φ x i) -
            (low).regularizedPairing volM (Ei x i) (eT.symm τ)‖ ≤ B * Real.exp (-(ε * ‖τ‖))) →
    fam.HasWeakShellLeviModel J hK C eT T₀ R₀ vol u₀ v₀ data δ B₀

/-- The lower data at `(x, y, k)` are `∑_i c x i y k · Ei x i`; their exponent set and a bound on
their monomial supports do not depend on `(y, k)`, and `weakShellLeviModel_of_lowerData` applies with the uniform bound of
`leviBound_of_lowerComparisons`, whose linearity hypothesis is `regularizedPairing_combination`. -/
theorem weakShellLeviModel_of_lowerCombination (hKM : IsIwasawaCompact ((low).p (low).bot) KM) :
    fam.WeakShellLeviModelOfLowerCombinationStatement J hK C hKM := by
  intro hmax CM hCM hJ vol volM hvol hvolM sc hsc m n eT T₀ R₀ δ hδ u₀ v₀ data B₀ Ix _ c φ Φ Ei
    hu hv hdata hEi hcint havg hlift hdec hcb hlow
  let E : (Fin n → ℝ) → X → K → ∀ L : IdxL, (low).UnitaryPairingExpansion L :=
    fun x y k L => UnitaryPairingExpansion.combination (fun i => c x i y k) fun i => Ei x i L
  have hlin : ∀ x ∈ B₀, ∀ (y : X) (k : K) (Tp : V T),
      (low).regularizedPairing volM (E x y k) Tp =
        ∑ i, c x i y k * (low).regularizedPairing volM (Ei x i) Tp :=
    fun x _ y k Tp => regularizedPairing_combination volM (fun i => c x i y k) (Ei x) Tp
  have hbound := fam.leviBound_of_lowerComparisons J hK hKM hmax CM hCM hJ volM eT T₀ R₀ δ hδ
    u₀ v₀ B₀ E c φ Φ Ei hdec hlin hcb hlow
  refine fam.weakShellLeviModel_of_lowerData J hK C hKM hvol hvolM sc hsc eT T₀ R₀ u₀ v₀ data δ
    B₀ E (fun x L => Finset.univ.biUnion fun i => (Ei x i L).exponents)
    (fun x L => Finset.univ.biUnion fun i =>
      (Ei x i L).exponents.biUnion fun mu => ((Ei x i L).coefficient mu).support)
    hu hv hdata ?_ ?_ ?_ hlift hbound
  · intro x hx y k L
    exact ⟨UnitaryPairingExpansion.exponents_combination _ _,
      UnitaryPairingExpansion.isRegular_combination _ fun i => hEi x hx i L,
      fun lam _ => UnitaryPairingExpansion.support_coefficient_combination_subset_biUnion _ _ lam⟩
  · intro x hx L lam _ mo _
    refine ⟨fun y => ?_, fun Kx hKx => ?_⟩
    · exact UnitaryPairingExpansion.integrable_coeff_coefficient_combination
        (fun i => Ei x i L) (Ω := K) (mΩ := dk) (c := fun k i => c x i y k)
        (fun i => (hcint x hx i).1 y) lam mo
    · have h := UnitaryPairingExpansion.integrable_coeff_coefficient_combination
        (fun i => Ei x i L) (Ω := X × K) (mΩ := (volume.restrict Kx).prod dk)
        (c := fun (p : X × K) i => c x i p.1 p.2) (fun i => (hcint x hx i).2 Kx hKx) lam mo
      exact h
  · intro x hx I hI y c'
    rw [UnitaryPairingExpansion.integral_eval_combination (fun i => Ei x i (Lₗ(I, hI)))
      (c := fun k i => c x i y k) (fun i => (hcint x hx i).1 y)]
    exact havg x hx I hI y c'

end Langlands.Global.StandardParabolicFamily
