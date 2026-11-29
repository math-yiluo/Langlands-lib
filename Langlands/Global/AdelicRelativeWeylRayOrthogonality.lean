import Langlands.Global.AdelicWeylIdentitySpatialVanishing
import Langlands.Global.AdelicCharacteristicTruncationExhaustion

/-! # Weak pairing on relative slices from regularized Weyl ray tests -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Topology

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints ImaginaryAxis
  Langlands.Aubert.General.RationalPointFamily

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (P : StandardIndex F G fam.i fam.ν)

/-- A proper standard index admits a nonzero relative coroot direction positive on every
simple relative root of the ambient group. -/
theorem exists_nonzero_characteristicDirection (hP : P ≠ fam.top) :
    ∃ v : V fam.T, v ≠ 0 ∧ v ∈ fam.coroots.realCorootSpan ∧
      ∀ α ∈ simpleRelativeRoots fam.i fam.ν, 0 < eval fam.T α v := by
  obtain ⟨v, hSpan, hPos⟩ :=
    ArthurTruncation.exists_characteristicDirection fam.connectedReductive fam.maximalSplit fam.coroots
  have hPos' (α : characterLattice fam.T) (hα : α ∈ simpleRelativeRoots fam.i fam.ν) :
      0 < eval fam.T α v :=
    hPos α ((ArthurTruncation.mem_simpleFinset fam.connectedReductive fam.maximalSplit).mpr hα)
  have hNonempty : (simpleRelativeRoots fam.i fam.ν).Nonempty := by
    by_contra h
    apply hP
    apply Subtype.ext
    exact Set.Subset.antisymm P.property (fun α hα => False.elim (h ⟨α, hα⟩))
  obtain ⟨α, hα⟩ := hNonempty
  refine ⟨v, fun hv => ?_, hSpan, hPos'⟩
  have h := hPos' α hα
  rw [hv, map_zero] at h
  exact (lt_irrefl 0) h

variable [NumberField F] {K : Subgroup (AdelicGroupPoints F G)}
  (hKc : IsCompact (K : Set (AdelicGroupPoints F G)))
  (φ ψ : AdelicGroupPoints F G → ℂ) {n : ℕ}
  (full : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (fam.P P))
  (v : V fam.T) (vol : ℝ) (representative : ℕ → (Fin n → ℂ) → ℂ)

attribute [local instance] isClosedImmersion_p

local notation "Roots" => fam.relativeSimpleRoots P

/-- The finite Weyl expression for regularized pairings along the ray with vertex zero,
including the identification of the retained sum with the normalized Levi pairing. -/
def HasNormalizedWeylRayPairing : Prop :=
  ∃ (Label : Type) (_ : Fintype Label)
    (Q : Label → StandardIndex F G fam.i fam.ν) (a : Label → normalizerPoints fam.i)
    (c : ∀ l, fam.M (Q l) ⟶ fam.M P) (π : ∀ l, fam.P (Q l) ⟶ fam.M (Q l))
    (freq : ∀ l, RealCharacterParameter F (fam.P (Q l)))
    (p : ∀ l, MvPolynomial (fam.relativeSimpleRoots (Q l)) ℂ)
    (weight : Label → (Fin n → ℂ) → ℂ),
    (∀ l, fam.l (Q l) ≫ π l = 𝟙 (fam.M (Q l))) ∧
    (∀ l, IsWeylConjugation (fam.p P) (fam.l P) (fam.p (Q l)) (fam.l (Q l)) (a l).val (c l)) ∧
    (∀ l, schemeWeylCharacterAction fam.i (QuotientGroup.mk (a l) : relativeWeylGroup fam.i)⁻¹ ''
      (Q l).val = P.val) ∧
    fam.IsWeylConeRayRepresentative P full Q c π 0 v freq p weight representative ∧
    (∀ l, Q l = P ∧ (QuotientGroup.mk (a l) : relativeWeylGroup fam.i) = 1 →
      ∀ x : Fin n → ℝ, weight l (imaginarySlice x) = (vol : ℂ)) ∧
    ∀ (x : fam.positiveSplitComponent P) (b : Roots → ℝ),
      characterLog F (fam.P P) x.val = ∑ α, b α • fam.relativeCoroot P α →
      Integrable (fam.squareIntegrablePairingIntegrand K P x.val φ ψ)
        (fam.squareIntegrablePairingMeasure K hKc P) ∧
      fam.identityWeylSpatialSum P Q a freq p (fun _ => (vol : ℂ)) b =
        (vol : ℂ) * fam.normalizedPairing K hKc P x.val φ ψ

/-- A zero limit for each compact relative test implies vanishing of every relative slice
pairing when the same regularized pairings have a normalized Weyl presentation. -/
def RelativeWeylRayOrthogonalityStatement : Prop :=
  0 < vol → (∀ α ∈ simpleRelativeRoots fam.i fam.ν, 0 < eval fam.T α v) →
  fam.HasNormalizedWeylRayPairing P hKc φ ψ full v vol representative →
  (∀ (relative : (Roots → ℝ) ≃ₗ[ℝ] ↥(relativeParameterSpace (F := F) (fam.p P)))
    (f : (Roots → ℝ) → ℂ), ContDiff ℝ ∞ f → HasCompactSupport f →
    Tendsto (fun k : ℕ => ∫ y, f y * representative k (imaginarySlice (full.symm (relative y).val))
      ∂(coordinateSpectralMeasure Roots)) atTop (𝓝 0)) →
  ∀ (x : fam.positiveSplitComponent P) (b : Roots → ℝ),
    characterLog F (fam.P P) x.val = ∑ α, b α • fam.relativeCoroot P α →
    Integrable (fam.squareIntegrablePairingIntegrand K P x.val φ ψ)
      (fam.squareIntegrablePairingMeasure K hKc P) ∧
    (∫ z, fam.squareIntegrablePairingIntegrand K P x.val φ ψ z
      ∂(fam.squareIntegrablePairingMeasure K hKc P)) = 0

theorem relativeWeylRayOrthogonality :
    fam.RelativeWeylRayOrthogonalityStatement P hKc φ ψ full v vol representative := by
  intro hvol hPos hWeyl hZero
  obtain ⟨Label, hLabel, Q, a, c, π, freq, p, weight, hπ, hConj, hMatch,
    hRep, hWeight, hPair⟩ := hWeyl
  let spectral := coordinateSpectralMeasure Roots
  obtain ⟨relative, C, _, hC, hFourier⟩ :=
    fam.weylIdentityFourierEvaluation P full spectral Q a c π hπ hConj hMatch
  let onAxis (y : Roots → ℝ) := imaginarySlice (full.symm (relative y).val)
  let β : Label → ℂ := fun _ => (vol : ℂ)
  have hEval := hFourier 0 v freq p weight β representative hPos hRep
    (fun l hl y => hWeight l hl (full.symm (relative y).val))
  have hVan := fam.weylIdentitySpatialVanishing P spectral Q a onAxis C freq p β representative
    hC hEval (hZero relative)
  intro x b hb
  obtain ⟨hInt, hEq⟩ := hPair x b hb
  exact fam.relativeSlicePairing_eq_zero_of_identityWeylSpatialSum P Q a freq p β hKc hvol
    hVan x b hInt hEq

end Langlands.Global.StandardParabolicFamily
