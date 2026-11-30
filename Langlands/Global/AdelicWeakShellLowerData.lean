import Langlands.Global.AdelicWeakShellLeviModel
import Langlands.Global.AdelicLeviModelIdentity

/-! # A Levi-level model of a proper shell from lower exponential polynomials

The predicate `HasWeakShellLeviModel` asks for a function `ω` of the split coordinate and the
compact variable which approximates the inner Levi integrals of the normalized product on the
shell of `J` and whose integral, weighted by the coroot Haar weight of `J`, is the sum of the
weighted relative face integrals. This module takes for `ω` the lower regularized pairing, on
the intrinsic standard family of `M_J`, of lower data `E x y k` whose average over the compact
is the Haar scale times the ambient data at the nested split points, and obtains the
integrability and the identity of the model from `leviModelIdentity`.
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

private local instance weakShellLowerAffineHom (Q : StandardIndex F G fam.i fam.ν) :
    IsAffineHom (fam.M Q).X.hom :=
  (fam.isCompatible Q).levi.isConnectedReductive.isAffineHom
private local instance weakShellLowerAffine (Q : StandardIndex F G fam.i fam.ν) :
    IsAffine (fam.M Q).X.left :=
  fam.affineM Q
private local instance weakShellLowerFiniteType (Q : StandardIndex F G fam.i fam.ν) :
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
local notation "Lreg[" T₀ "," Tp "]" => fam.characteristicLeviHeightRegion J hK T₀ Tp
local notation "Xshell[" Tp "," S "]" => fam.characteristicCorootSplitShell J Tp S
local notation "Lₗ(" I ", " h ")" => fam.intrinsicStandardIndex J I h

/-- **A Levi-level model from lower exponential polynomials.** Let `vol`, `volM` be coroot Haar
weights of the ambient family and of the intrinsic family of `M_J`, and `sc I` the Haar scales
of the norm-one points of the nested Levi isomorphisms `M_{J,I} ≅ M_I` for `I ≤ J`. Let
`u₀ x`, `v₀` be invariant under the unipotent radical in the shell coordinates, let `data x I`
be regular ambient data for `I ≤ J`, and let `E x y k L` be lower data with, for `x ∈ B₀`, the
hypotheses of `LeviModelIdentityStatement` (fixed exponents and monomials, integrable monomial
coefficients, average over `K` at `L_I` equal to `sc I` times `data x I` at the nested split
point). If `u₀ x · conj v₀` is integrable on the lifted shells and the inner Levi integrals of
the normalized product differ from the lower regularized pairing of `E x y k` at the cutoff by
at most `B e^{-ε ‖t‖}` on the split shell, then `u₀`, `v₀` and `data` have a Levi-level model on
`J`. -/
def WeakShellLeviModelOfLowerDataStatement (hKM : IsIwasawaCompact ((low).p (low).bot) KM) :
    Prop :=
  ∀ {vol : Idx → ℝ} {volM : IdxL → ℝ}, fam.IsTruncationHaarWeight hK vol →
    (low).IsTruncationHaarWeight hKM volM →
  ∀ (sc : Idx → ℝ≥0), (∀ (I : Idx) (hI : I ≤ J),
      MeasurePreserving (normOnePointsIso (fam.intrinsicNestedLeviIso J I hI))
        (Measure.haar : Measure (normOneSubgroup F ((low).M (Lₗ(I, hI)))))
        ((sc I : ℝ≥0∞) • (Measure.haar : Measure (normOneSubgroup F (fam.M I))))) →
  ∀ {m n : ℕ} (eT : V T ≃ₗ[ℝ] (Fin m → ℝ)) (T₀ : V T) (R₀ : ℝ)
    (u₀ : (Fin n → ℝ) → Y → ℂ) (v₀ : Y → ℂ)
    (data : (Fin n → ℝ) → ∀ I : Idx, fam.UnitaryPairingExpansion I) (δ : ℝ)
    (B₀ : Set (Fin n → ℝ))
    (E : (Fin n → ℝ) → X → K → ∀ L : IdxL, (low).UnitaryPairingExpansion L)
    (Λ : (Fin n → ℝ) → ∀ L : IdxL, Finset (ComplexCharacterParameter F ((low).P L)))
    (σ : (Fin n → ℝ) → ∀ L : IdxL, Finset ((low).relativeSimpleRoots L →₀ ℕ)),
    (∀ (x : Fin n → ℝ) (r : adelicPoints F G (SubgroupFunctor.range (fam.iU J ≫ fam.p J)))
      (b : relativePositiveSubgroup (fam.l J ≫ fam.p J) (fam.a J)) (q : normOneSubgroup F M)
      (k : K), u₀ x (fam.characteristicShellCoordinates J hK ((r, (b, q)), k)) =
        u₀ x (fam.characteristicShellCoordinates J hK ((1, (b, q)), k))) →
    (∀ (r : adelicPoints F G (SubgroupFunctor.range (fam.iU J ≫ fam.p J)))
      (b : relativePositiveSubgroup (fam.l J ≫ fam.p J) (fam.a J)) (q : normOneSubgroup F M)
      (k : K), v₀ (fam.characteristicShellCoordinates J hK ((r, (b, q)), k)) =
        v₀ (fam.characteristicShellCoordinates J hK ((1, (b, q)), k))) →
    (∀ x ∈ B₀, ∀ I : Idx, I ≤ J → (data x I).IsRegular) →
    (∀ x ∈ B₀, ∀ (y : X) (k : K) (L : IdxL), (E x y k L).exponents = Λ x L ∧
      (E x y k L).IsRegular ∧ ∀ lam ∈ Λ x L, ((E x y k L).coefficient lam).support ⊆ σ x L) →
    (∀ x ∈ B₀, ∀ (L : IdxL), ∀ lam ∈ Λ x L, ∀ mo ∈ σ x L,
      (∀ y : X, Integrable (fun k : K => ((E x y k L).coefficient lam).coeff mo) dk) ∧
      ∀ Kx : Set X, IsCompact Kx →
        Integrable (fun p : X × K => ((E x p.1 p.2 L).coefficient lam).coeff mo)
          ((volume.restrict Kx).prod dk)) →
    (∀ x ∈ B₀, ∀ (I : Idx) (hI : I ≤ J) (y : X) (c : (low).relativeSimpleRoots (Lₗ(I, hI)) → ℝ),
      ∫ k, (E x y k (Lₗ(I, hI))).eval c ∂dk =
        ((sc I : ℝ) : ℂ) * (data x I).eval (fam.nestedRelativeSplitAdd hI (y, c))) →
    (∀ x ∈ B₀, ∀ t ∈ fam.truncationSector eT δ, ∀ s ∈ fam.truncationSector eT δ,
      fam.IsRegularTruncationParameter R₀ (eT.symm t) → ‖s‖ ≤ ‖t‖ →
      IntegrableOn (fun q => u₀ x q * star (v₀ q))
        (fam.presentedCharacteristicShellLift J hK C T₀ (eT.symm t) (eT.symm s)) dY) →
    (∃ (Bω ε : ℝ), 0 ≤ Bω ∧ 0 < ε ∧
      ∀ x ∈ B₀, ∀ t ∈ fam.truncationSector eT δ, ∀ s ∈ fam.truncationSector eT δ,
        fam.IsRegularTruncationParameter R₀ (eT.symm t) → ‖s‖ ≤ ‖t‖ →
        ∀ y ∈ Xshell[eT.symm t, eT.symm s], ∀ k : K,
          ‖(∫ q in Lreg[T₀, eT.symm t], fam.normalizedCharacteristicShellLeviFunction J hK
              (fun q => u₀ x q * star (v₀ q)) ((e).symm y) k q ∂dM) -
            (low).regularizedPairing volM (E x y k) (eT.symm t)‖ ≤
            Bω * Real.exp (-(ε * ‖t‖))) →
    fam.HasWeakShellLeviModel J hK C eT T₀ R₀ vol u₀ v₀ data δ B₀

/-- The model is `ω x t s y k = ` the lower regularized pairing of `E x y k` at the cutoff
`eT⁻¹ t`; sector points lie in the coroot span, so `leviModelIdentity` applies with
`Tp = eT⁻¹ t` and `S = eT⁻¹ s`. -/
theorem weakShellLeviModel_of_lowerData (hKM : IsIwasawaCompact ((low).p (low).bot) KM) :
    fam.WeakShellLeviModelOfLowerDataStatement J hK C hKM := by
  intro vol volM hvol hvolM sc hsc m n eT T₀ R₀ u₀ v₀ data δ B₀ E Λ σ hu hv hdata hE hint havg
    hlift hbound
  obtain ⟨Bω, ε, hBω, hε, hB⟩ := hbound
  refine ⟨hu, hv, fun x t _ y k => (low).regularizedPairing volM (E x y k) (eT.symm t), Bω, ε,
    hBω, hε, fun x hx t ht s hs hreg hst => ?_⟩
  have hD := fam.leviModelIdentity J hK hKM vol volM hvol hvolM sc hsc (data x) (E x) (Λ x)
    (σ x) (hdata x hx) (hE x hx) (hint x hx) (havg x hx) (eT.symm t) (eT.symm s) ht.1
  exact ⟨hlift x hx t ht s hs hreg hst, hD.1, hD.2.1, hB x hx t ht s hs hreg hst, hD.2.2⟩

end Langlands.Global.StandardParabolicFamily
