import Langlands.Global.AdelicLeviFaceIntegral
import Langlands.Global.AdelicTruncationHaarWeight
import Langlands.Global.AdelicNestedCorootIwasawaMeasure
import Langlands.Global.AdelicRegularizedPairingFiniteLinearity

/-! # The Levi model identity of a proper shell

For a standard index `J`, lower unitary data `E y k` on the intrinsic standard family of the
Levi `M_J`, indexed by the split point `y` of `J` and the compact variable `k`, give the
function `(y, k) ↦` (lower regularized pairing of `E y k` at `Tp`). This module proves that,
when the exponents and the monomials of the lower data are fixed and their coefficients are
integrable, and when the average over the compact of the lower values is the nested Haar scale
times the ambient values, the integral of this function over the compact and the split shell of
`J`, multiplied by the coroot Haar weight of `J`, is the sum over `I ≤ J` of the coroot Haar
weights times the relative face integrals of the ambient data.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set Function
open scoped CategoryTheory.MonObj ENNReal NNReal Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints PositiveRealTorus
  AdelicGroupPoints.ParabolicIwasawaMeasure ArthurTruncation

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

section Average

variable {fam : StandardParabolicFamily F G} {Q : StandardIndex F G fam.i fam.ν}

/-- The data with the single exponent `lam` (when `lam` is an exponent of `e`) and the
monomial `X^m` as coefficient. -/
private def monomialExpansion (e : fam.UnitaryPairingExpansion Q)
    (lam : ComplexCharacterParameter F (fam.P Q)) (m : fam.relativeSimpleRoots Q →₀ ℕ) :
    fam.UnitaryPairingExpansion Q :=
  ⟨e.exponents.filter (· = lam), fun _ => MvPolynomial.monomial m 1,
    fun p hp => e.unitary p (Finset.mem_filter.mp hp).1⟩

omit [NumberField F] in
private theorem monomialExpansion_isRegular (e : fam.UnitaryPairingExpansion Q)
    (he : e.IsRegular) (lam : ComplexCharacterParameter F (fam.P Q))
    (m : fam.relativeSimpleRoots Q →₀ ℕ) : (monomialExpansion e lam m).IsRegular :=
  fun p hp => he p (Finset.mem_filter.mp hp).1

omit [NumberField F] in
private theorem eval_monomialExpansion (e : fam.UnitaryPairingExpansion Q)
    {lam : ComplexCharacterParameter F (fam.P Q)} (hlam : lam ∈ e.exponents)
    (m : fam.relativeSimpleRoots Q →₀ ℕ) (c : fam.relativeSimpleRoots Q → ℝ) :
    (monomialExpansion e lam m).eval c =
      Complex.exp (∑ α, (c α : ℂ) * fam.corootValue Q lam α) *
        MvPolynomial.eval (fun α => (c α : ℂ)) (MvPolynomial.monomial m 1) := by
  have hf : (monomialExpansion e lam m).exponents = {lam} := by
    change e.exponents.filter (· = lam) = {lam}
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · exact fun h => h.2
    · rintro rfl
      exact ⟨hlam, rfl⟩
  unfold UnitaryPairingExpansion.eval
  rw [hf, Finset.sum_singleton]
  rfl

omit [NumberField F] in
/-- Values of data with the exponents of `e₀` and monomial support in `σ`, in the coordinates
of the monomial data. -/
private theorem eval_eq_sum_coeff (e₀ e : fam.UnitaryPairingExpansion Q)
    (hexp : e.exponents = e₀.exponents) (σ : Finset (fam.relativeSimpleRoots Q →₀ ℕ))
    (hsupp : ∀ lam ∈ e₀.exponents, (e.coefficient lam).support ⊆ σ)
    (c : fam.relativeSimpleRoots Q → ℝ) :
    e.eval c = ∑ p ∈ e₀.exponents ×ˢ σ,
      (e.coefficient p.1).coeff p.2 * (monomialExpansion e₀ p.1 p.2).eval c := by
  rw [Finset.sum_product]
  conv_lhs => unfold UnitaryPairingExpansion.eval
  rw [hexp]
  refine Finset.sum_congr rfl fun lam hlam => ?_
  have hP : e.coefficient lam =
      ∑ m ∈ σ, MvPolynomial.monomial m ((e.coefficient lam).coeff m) := by
    conv_lhs => rw [MvPolynomial.as_sum (e.coefficient lam)]
    exact Finset.sum_subset (hsupp lam hlam) fun m _ hm => by
      rw [MvPolynomial.notMem_support_iff.mp hm, map_zero]
  conv_lhs => rw [hP]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [eval_monomialExpansion e₀ hlam, MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
  ring

omit [NumberField F] in
/-- Regularized cone integrals of such data in the same coordinates. -/
private theorem regularizedConeIntegral_eq_sum_coeff (e₀ e : fam.UnitaryPairingExpansion Q)
    (he₀ : e₀.IsRegular) (hexp : e.exponents = e₀.exponents)
    (σ : Finset (fam.relativeSimpleRoots Q →₀ ℕ))
    (hsupp : ∀ lam ∈ e₀.exponents, (e.coefficient lam).support ⊆ σ) (Tp : V fam.T) :
    e.regularizedConeIntegral Tp = ∑ p ∈ e₀.exponents ×ˢ σ,
      (e.coefficient p.1).coeff p.2 * (monomialExpansion e₀ p.1 p.2).regularizedConeIntegral Tp :=
  fam.regularizedConeIntegral_eq_sum (e₀.exponents ×ˢ σ) e
    (fun p => monomialExpansion e₀ p.1 p.2) (fun p => (e.coefficient p.1).coeff p.2)
    (fun lam hlam => he₀ lam (hexp ▸ hlam))
    (fun p _ => monomialExpansion_isRegular e₀ he₀ p.1 p.2)
    (eval_eq_sum_coeff e₀ e hexp σ hsupp) Tp

/-- The average over `dΩ` of data with the exponents of `e₀` and monomial support in `σ`:
the same exponents and the averaged coefficients of the monomials in `σ`. -/
private def averageExpansion {Ω : Type*} [MeasurableSpace Ω] (dΩ : Measure Ω)
    (E : Ω → fam.UnitaryPairingExpansion Q) (e₀ : fam.UnitaryPairingExpansion Q)
    (σ : Finset (fam.relativeSimpleRoots Q →₀ ℕ)) : fam.UnitaryPairingExpansion Q :=
  ⟨e₀.exponents, fun lam => ∑ m ∈ σ,
    MvPolynomial.monomial m (∫ k, ((E k).coefficient lam).coeff m ∂dΩ), e₀.unitary⟩

omit [NumberField F] in
private theorem coeff_averageExpansion {Ω : Type*} [MeasurableSpace Ω] (dΩ : Measure Ω)
    (E : Ω → fam.UnitaryPairingExpansion Q) (e₀ : fam.UnitaryPairingExpansion Q)
    (σ : Finset (fam.relativeSimpleRoots Q →₀ ℕ)) (lam : ComplexCharacterParameter F (fam.P Q))
    (m : fam.relativeSimpleRoots Q →₀ ℕ) :
    ((averageExpansion dΩ E e₀ σ).coefficient lam).coeff m =
      if m ∈ σ then ∫ k, ((E k).coefficient lam).coeff m ∂dΩ else 0 := by
  change (∑ m' ∈ σ, MvPolynomial.monomial m' _).coeff m = _
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']

omit [NumberField F] in
private theorem support_averageExpansion {Ω : Type*} [MeasurableSpace Ω] (dΩ : Measure Ω)
    (E : Ω → fam.UnitaryPairingExpansion Q) (e₀ : fam.UnitaryPairingExpansion Q)
    (σ : Finset (fam.relativeSimpleRoots Q →₀ ℕ)) (lam : ComplexCharacterParameter F (fam.P Q)) :
    ((averageExpansion dΩ E e₀ σ).coefficient lam).support ⊆ σ := by
  intro m hm
  by_contra h
  apply MvPolynomial.mem_support_iff.mp hm
  rw [coeff_averageExpansion, ite_eq_right h]

omit [NumberField F] in
/-- **Averages of data with fixed exponents and monomials.** The average is regular, its
values are the averages of the values, and its regularized cone integrals are the averages of
the regularized cone integrals, which are integrable. -/
private theorem averageExpansion_spec {Ω : Type*} [MeasurableSpace Ω] (dΩ : Measure Ω)
    (E : Ω → fam.UnitaryPairingExpansion Q) (e₀ : fam.UnitaryPairingExpansion Q)
    (he₀ : e₀.IsRegular) (σ : Finset (fam.relativeSimpleRoots Q →₀ ℕ))
    (hexp : ∀ k, (E k).exponents = e₀.exponents)
    (hsupp : ∀ k, ∀ lam ∈ e₀.exponents, ((E k).coefficient lam).support ⊆ σ)
    (hint : ∀ lam ∈ e₀.exponents, ∀ m ∈ σ,
      Integrable (fun k => ((E k).coefficient lam).coeff m) dΩ) :
    (averageExpansion dΩ E e₀ σ).IsRegular ∧
      (∀ c, (averageExpansion dΩ E e₀ σ).eval c = ∫ k, (E k).eval c ∂dΩ) ∧
      ∀ Tp : V fam.T, Integrable (fun k => (E k).regularizedConeIntegral Tp) dΩ ∧
        (averageExpansion dΩ E e₀ σ).regularizedConeIntegral Tp =
          ∫ k, (E k).regularizedConeIntegral Tp ∂dΩ := by
  have hreg : (averageExpansion dΩ E e₀ σ).IsRegular := fun lam hlam => he₀ lam hlam
  have hint' (p) (hp : p ∈ e₀.exponents ×ˢ σ) :
      Integrable (fun k => ((E k).coefficient p.1).coeff p.2) dΩ :=
    hint p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2
  have hcoeff (p) (hp : p ∈ e₀.exponents ×ˢ σ) :
      ((averageExpansion dΩ E e₀ σ).coefficient p.1).coeff p.2 =
        ∫ k, ((E k).coefficient p.1).coeff p.2 ∂dΩ := by
    rw [coeff_averageExpansion, ite_eq_left (Finset.mem_product.mp hp).2]
  refine ⟨hreg, fun c => ?_, fun Tp => ?_⟩
  · rw [eval_eq_sum_coeff e₀ (averageExpansion dΩ E e₀ σ) rfl σ (fun lam _ => support_averageExpansion dΩ E e₀ σ lam) c]
    have hfun : (fun k => (E k).eval c) = fun k => ∑ p ∈ e₀.exponents ×ˢ σ,
        ((E k).coefficient p.1).coeff p.2 * (monomialExpansion e₀ p.1 p.2).eval c :=
      funext fun k => eval_eq_sum_coeff e₀ (E k) (hexp k) σ (hsupp k) c
    rw [hfun, integral_finsetSum _ fun p hp => (hint' p hp).mul_const _]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [integral_mul_const, hcoeff p hp]
  · have hfun : (fun k => (E k).regularizedConeIntegral Tp) = fun k => ∑ p ∈ e₀.exponents ×ˢ σ,
        ((E k).coefficient p.1).coeff p.2 *
          (monomialExpansion e₀ p.1 p.2).regularizedConeIntegral Tp :=
      funext fun k => regularizedConeIntegral_eq_sum_coeff e₀ (E k) he₀ (hexp k) σ (hsupp k) Tp
    refine ⟨?_, ?_⟩
    · rw [hfun]
      exact integrable_finsetSum _ fun p hp => (hint' p hp).mul_const _
    rw [regularizedConeIntegral_eq_sum_coeff e₀ (averageExpansion dΩ E e₀ σ) he₀ rfl σ
      (fun lam _ => support_averageExpansion dΩ E e₀ σ lam) Tp, hfun,
      integral_finsetSum _ fun p hp => (hint' p hp).mul_const _]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [integral_mul_const, hcoeff p hp]

end Average

variable (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p fam.bot) K)

private local instance leviModelAffineHom (Q : StandardIndex F G fam.i fam.ν) :
    IsAffineHom (fam.M Q).X.hom :=
  (fam.isCompatible Q).levi.isConnectedReductive.isAffineHom
private local instance leviModelAffine (Q : StandardIndex F G fam.i fam.ν) :
    IsAffine (fam.M Q).X.left :=
  fam.affineM Q
private local instance leviModelFiniteType (Q : StandardIndex F G fam.i fam.ν) :
    LocallyOfFiniteType (fam.M Q).X.hom :=
  fam.finiteTypeM Q

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "low" => fam.intrinsicStandardFamily J
set_option quotPrecheck false in
local notation "IdxL" => StandardIndex F (fam.M J) (low).i (low).ν
local notation "X" => (fam.relativeSimpleRoots J → ℝ)
local notation "T" => fam.T
local notation "D" => fam.coroots
set_option quotPrecheck false in
local notation "Kₗ" => K.comap (map F (fam.M J) G (fam.l J ≫ fam.p J)).toMonoidHom
local notation "dk" => compactHaarProbability F G K hK.isCompact
local notation "Lₗ(" I ", " h ")" => fam.intrinsicStandardIndex J I h

/-- The standard indices below `J` correspond to the standard indices of the intrinsic family of
`M_J`. -/
private def lowerIndexEquiv : {I : Idx // I ≤ J} ≃ IdxL where
  toFun I := Lₗ(I.val, I.property)
  invFun L :=
    have h : L.val ⊆ J.val := by
      have hL := L.property
      change L.val ⊆ simpleRelativeRoots (fam.torus J) fam.ν at hL
      rwa [(fam.intrinsicStandardRootData J).2.2.1] at hL
    ⟨⟨L.val, h.trans J.property⟩, h⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The Levi model identity of the shell `J`.** Let `vol` and `volM` be coroot Haar weights of
the ambient family (for `K`) and of the intrinsic family of `M_J` (for the inverse image `Kₗ`),
and for every `I ≤ J` let `s I` be the Haar scale of the norm-one points of the nested Levi
isomorphism `M_{J,I} ≅ M_I`. Let `data I` be regular ambient data, and let `E y k L` be lower
data on the intrinsic family of `M_J`, for every split point `y` of `J` and `k ∈ K`, such that:
the exponents of `E y k L` are a fixed finite set `Λ L` of regular exponents; the coefficient
polynomials have their monomials in a fixed finite set `σ L`; each monomial coefficient is
integrable over `K` for every `y` and integrable on `Kx × K` for every compact `Kx`; and the
average over `K` of the values of `E y k L_I` at `c` is `s I` times the value of `data I` at the
nested split point of `(y, c)`. Then for `Tp` in the coroot span and every `S`, the lower
regularized pairing `(y, k) ↦ ∑_L volM L · r_L(E y k L)(Tp)` is integrable on the split shell for
almost every `k`, its split integrals are integrable over `K`, and `vol J` times its integral is
`∑_{I ≤ J} vol I` times the relative face integral of `data I` along `J`. -/
def LeviModelIdentityStatement (hKₗ : IsIwasawaCompact ((low).p (low).bot) Kₗ) : Prop :=
  ∀ (vol : Idx → ℝ) (volM : IdxL → ℝ), fam.IsTruncationHaarWeight hK vol →
    (low).IsTruncationHaarWeight hKₗ volM →
  ∀ (s : Idx → ℝ≥0), (∀ (I : Idx) (hI : I ≤ J),
      MeasurePreserving (normOnePointsIso (fam.intrinsicNestedLeviIso J I hI))
        (Measure.haar : Measure (normOneSubgroup F ((low).M (Lₗ(I, hI)))))
        ((s I : ℝ≥0∞) • (Measure.haar : Measure (normOneSubgroup F (fam.M I))))) →
  ∀ (data : ∀ I : Idx, fam.UnitaryPairingExpansion I)
    (E : X → K → ∀ L : IdxL, (low).UnitaryPairingExpansion L)
    (Λ : ∀ L : IdxL, Finset (ComplexCharacterParameter F ((low).P L)))
    (σ : ∀ L : IdxL, Finset ((low).relativeSimpleRoots L →₀ ℕ)),
    (∀ I : Idx, I ≤ J → (data I).IsRegular) →
    (∀ (y : X) (k : K) (L : IdxL), (E y k L).exponents = Λ L ∧ (E y k L).IsRegular ∧
      ∀ lam ∈ Λ L, ((E y k L).coefficient lam).support ⊆ σ L) →
    (∀ (L : IdxL), ∀ lam ∈ Λ L, ∀ m ∈ σ L,
      (∀ y : X, Integrable (fun k : K => ((E y k L).coefficient lam).coeff m) dk) ∧
      ∀ Kx : Set X, IsCompact Kx →
        Integrable (fun p : X × K => ((E p.1 p.2 L).coefficient lam).coeff m)
          ((volume.restrict Kx).prod dk)) →
    (∀ (I : Idx) (hI : I ≤ J) (y : X) (c : (low).relativeSimpleRoots (Lₗ(I, hI)) → ℝ),
      ∫ k, (E y k (Lₗ(I, hI))).eval c ∂dk =
        ((s I : ℝ) : ℂ) * (data I).eval (fam.nestedRelativeSplitAdd hI (y, c))) →
    ∀ Tp S : V T, Tp ∈ (D).realCorootSpan →
      (∀ᵐ k ∂dk, IntegrableOn (fun y => (low).regularizedPairing volM (E y k) Tp)
        (fam.characteristicCorootSplitShell J Tp S)) ∧
      Integrable (fun k => ∫ y in fam.characteristicCorootSplitShell J Tp S,
        (low).regularizedPairing volM (E y k) Tp) dk ∧
      (vol J : ℂ) * ∫ k, (∫ y in fam.characteristicCorootSplitShell J Tp S,
          (low).regularizedPairing volM (E y k) Tp) ∂dk =
        ∑ᶠ I : {I : Idx // I ≤ J}, (vol I.val : ℂ) *
          (data I.val).relativeFaceIntegral I.property Tp S

set_option maxHeartbeats 1600000 in
/-- Fubini on the product of the split shell (a.e. a compact cell) and `K`, the average over `K`
of the lower data, and for each `I ≤ J` the face integral identity applied to the average scaled
by `(s I)⁻¹`, with the Haar relation `vol I = vol J · volM L_I · s I`. -/
theorem leviModelIdentity (hKₗ : IsIwasawaCompact ((low).p (low).bot) Kₗ) :
    fam.LeviModelIdentityStatement J hK hKₗ := by
  intro vol volM hvol hvolM s hs data E Λ σ hdata hE hint havg Tp S hT
  have : Finite Idx :=
    (fam.maximalSplit.isSplitSubtorus.1.finite_simpleRelativeRoots fam.i fam.ν).finite_subsets.to_subtype
  let : Fintype {I : Idx // I ≤ J} := Fintype.ofFinite _
  let : Fintype IdxL := Fintype.ofEquiv _ (lowerIndexEquiv fam J)
  obtain ⟨hcpt, hae⟩ := fam.relativeSplitBaseChart J Tp S hT
  have hres : volume.restrict (fam.characteristicCorootSplitShell J Tp S) =
      volume.restrict (fam.relativeSplitClosedBase J Tp S) := Measure.restrict_congr_set hae
  -- the reference data `E 0 1 L` fix the exponents
  have hΛ (L : IdxL) : (E 0 1 L).exponents = Λ L := (hE 0 1 L).1
  have hexp (y : X) (k : K) (L : IdxL) : (E y k L).exponents = (E 0 1 L).exponents :=
    (hE y k L).1.trans (hΛ L).symm
  have hsupp (y : X) (k : K) (L : IdxL) :
      ∀ lam ∈ (E 0 1 L).exponents, ((E y k L).coefficient lam).support ⊆ σ L :=
    fun lam hlam => (hE y k L).2.2 lam (hΛ L ▸ hlam)
  have hint₁ (y : X) (L : IdxL) : ∀ lam ∈ (E 0 1 L).exponents, ∀ m ∈ σ L,
      Integrable (fun k : K => ((E y k L).coefficient lam).coeff m) dk :=
    fun lam hlam m hm => (hint L lam (hΛ L ▸ hlam) m hm).1 y
  -- joint integrability of each lower cone integral on the shell times `K`
  have hjoint (L : IdxL) :
      Integrable (fun p : X × K => (E p.1 p.2 L).regularizedConeIntegral Tp)
        ((volume.restrict (fam.characteristicCorootSplitShell J Tp S)).prod dk) := by
    have hfun : (fun p : X × K => (E p.1 p.2 L).regularizedConeIntegral Tp) = fun p =>
        ∑ q ∈ (E 0 1 L).exponents ×ˢ σ L, ((E p.1 p.2 L).coefficient q.1).coeff q.2 *
          (monomialExpansion (E 0 1 L) q.1 q.2).regularizedConeIntegral Tp :=
      funext fun p => regularizedConeIntegral_eq_sum_coeff (E 0 1 L) (E p.1 p.2 L)
        (hE 0 1 L).2.1 (hexp p.1 p.2 L) (σ L) (hsupp p.1 p.2 L) Tp
    rw [hfun, hres]
    exact integrable_finsetSum _ fun q hq =>
      ((hint L q.1 (hΛ L ▸ (Finset.mem_product.mp hq).1) q.2 (Finset.mem_product.mp hq).2).2 _
        hcpt).mul_const _
  have hpair (y : X) (k : K) : (low).regularizedPairing volM (E y k) Tp =
      ∑ L : IdxL, (volM L : ℂ) * (E y k L).regularizedConeIntegral Tp :=
    finsum_eq_sum_of_fintype _
  have hpairInt : Integrable (fun p : X × K => (low).regularizedPairing volM (E p.1 p.2) Tp)
      ((volume.restrict (fam.characteristicCorootSplitShell J Tp S)).prod dk) := by
    have hfun : (fun p : X × K => (low).regularizedPairing volM (E p.1 p.2) Tp) = fun p =>
        ∑ L : IdxL, (volM L : ℂ) * (E p.1 p.2 L).regularizedConeIntegral Tp :=
      funext fun p => hpair p.1 p.2
    rw [hfun]
    exact integrable_finsetSum _ fun L _ => (hjoint L).const_mul _
  -- the averages over `K` of the lower data
  obtain ⟨Ebar, hEbar⟩ : ∃ Ebar : X → ∀ L : IdxL, (low).UnitaryPairingExpansion L,
      ∀ (y : X) (L : IdxL), (Ebar y L).IsRegular ∧
        (∀ c, (Ebar y L).eval c = ∫ k, (E y k L).eval c ∂dk) ∧
        Integrable (fun k => (E y k L).regularizedConeIntegral Tp) dk ∧
        (Ebar y L).regularizedConeIntegral Tp = ∫ k, (E y k L).regularizedConeIntegral Tp ∂dk :=
    ⟨fun y L => averageExpansion dk (fun k => E y k L) (E 0 1 L) (σ L), fun y L =>
      have h := averageExpansion_spec dk (fun k => E y k L) (E 0 1 L) (hE 0 1 L).2.1 (σ L)
        (fun k => hexp y k L) (fun k => hsupp y k L) (hint₁ y L)
      ⟨h.1, h.2.1, h.2.2 Tp⟩⟩
  have hinner (y : X) : ∫ k, (low).regularizedPairing volM (E y k) Tp ∂dk =
      ∑ L : IdxL, (volM L : ℂ) * (Ebar y L).regularizedConeIntegral Tp := by
    have h1 : ∫ k, (low).regularizedPairing volM (E y k) Tp ∂dk =
        ∫ k, ∑ L : IdxL, (volM L : ℂ) * (E y k L).regularizedConeIntegral Tp ∂dk :=
      integral_congr_ae (Filter.Eventually.of_forall fun k => hpair y k)
    rw [h1, integral_finsetSum _ fun L _ => (hEbar y L).2.2.1.const_mul _]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [integral_const_mul, (hEbar y L).2.2.2]
  -- one standard index `I ≤ J`
  have hper (I : {I : Idx // I ≤ J}) :
      IntegrableOn (fun y => (Ebar y (lowerIndexEquiv fam J I)).regularizedConeIntegral Tp)
          (fam.characteristicCorootSplitShell J Tp S) ∧
        (vol J : ℂ) * ((volM (lowerIndexEquiv fam J I) : ℂ) *
          ∫ y in fam.characteristicCorootSplitShell J Tp S,
            (Ebar y (lowerIndexEquiv fam J I)).regularizedConeIntegral Tp) =
          (vol I.val : ℂ) * (data I.val).relativeFaceIntegral I.property Tp S := by
    obtain ⟨hpos, hmeasI⟩ := hvol I.val
    have hrel := fam.nestedCorootIwasawaMeasure I.property hK hKₗ (vol I.val).toNNReal
      (vol J).toNNReal (volM (lowerIndexEquiv fam J I)).toNNReal (s I.val)
      (Real.toNNReal_pos.mpr hpos) hmeasI (hvol J).2 (hvolM (lowerIndexEquiv fam J I)).2
      (hs I.val I.property)
    have hrelR : vol I.val = vol J * volM (lowerIndexEquiv fam J I) * (s I.val : ℝ) := by
      have h := congrArg (fun x : ℝ≥0 => (x : ℝ)) hrel
      simp only [NNReal.coe_mul, Real.coe_toNNReal _ hpos.le, Real.coe_toNNReal _ (hvol J).1.le,
        Real.coe_toNNReal _ (hvolM (lowerIndexEquiv fam J I)).1.le] at h
      exact h
    have hsne : (s I.val : ℝ) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hrelR
      exact hpos.ne' hrelR
    have hsC : ((s I.val : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsne
    have hD1 := fam.leviFaceIntegral I.property (data I.val)
      (fun y => (Ebar y (lowerIndexEquiv fam J I)).scale (((s I.val : ℝ) : ℂ)⁻¹))
      (hdata I.val I.property) (fun y lam hlam => (hEbar y (lowerIndexEquiv fam J I)).1 lam hlam)
      (fun y c => by
        rw [UnitaryPairingExpansion.eval_scale, (hEbar y (lowerIndexEquiv fam J I)).2.1 c]
        rw [show (∫ k, (E y k (lowerIndexEquiv fam J I)).eval c ∂dk) =
            ((s I.val : ℝ) : ℂ) * (data I.val).eval (fam.nestedRelativeSplitAdd I.property (y, c))
            from havg I.val I.property y c]
        rw [← mul_assoc, inv_mul_cancel₀ hsC, one_mul])
      Tp S hT
    have hfun : (fun y => (Ebar y (lowerIndexEquiv fam J I)).regularizedConeIntegral Tp) =
        fun y => ((s I.val : ℝ) : ℂ) * ((Ebar y (lowerIndexEquiv fam J I)).scale
          (((s I.val : ℝ) : ℂ)⁻¹)).regularizedConeIntegral Tp := by
      funext y
      rw [UnitaryPairingExpansion.regularizedConeIntegral_scale, ← mul_assoc,
        mul_inv_cancel₀ hsC, one_mul]
    refine ⟨?_, ?_⟩
    · rw [hfun]
      exact Integrable.const_mul hD1.1 _
    · rw [hfun, integral_const_mul, hD1.2, hrelR]
      push_cast
      ring
  -- assembly
  refine ⟨hpairInt.prod_left_ae, hpairInt.integral_prod_right, ?_⟩
  have hswap : ∫ y in fam.characteristicCorootSplitShell J Tp S,
      ∫ k, (low).regularizedPairing volM (E y k) Tp ∂dk =
        ∫ k, (∫ y in fam.characteristicCorootSplitShell J Tp S,
          (low).regularizedPairing volM (E y k) Tp) ∂dk :=
    integral_integral_swap (f := fun y k => (low).regularizedPairing volM (E y k) Tp) hpairInt
  rw [← hswap]
  calc (vol J : ℂ) * ∫ y in fam.characteristicCorootSplitShell J Tp S,
        ∫ k, (low).regularizedPairing volM (E y k) Tp ∂dk
      = (vol J : ℂ) * ∫ y in fam.characteristicCorootSplitShell J Tp S,
          ∑ I : {I : Idx // I ≤ J}, (volM (lowerIndexEquiv fam J I) : ℂ) *
            (Ebar y (lowerIndexEquiv fam J I)).regularizedConeIntegral Tp := by
        congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        dsimp only
        rw [hinner y]
        exact (Equiv.sum_comp (lowerIndexEquiv fam J)
          (fun L => (volM L : ℂ) * (Ebar y L).regularizedConeIntegral Tp)).symm
    _ = ∑ I : {I : Idx // I ≤ J}, (vol J : ℂ) * ((volM (lowerIndexEquiv fam J I) : ℂ) *
          ∫ y in fam.characteristicCorootSplitShell J Tp S,
            (Ebar y (lowerIndexEquiv fam J I)).regularizedConeIntegral Tp) := by
        rw [integral_finsetSum _ fun I _ => Integrable.const_mul (hper I).1 _, Finset.mul_sum]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [integral_const_mul]
    _ = ∑ I : {I : Idx // I ≤ J}, (vol I.val : ℂ) *
          (data I.val).relativeFaceIntegral I.property Tp S :=
        Finset.sum_congr rfl fun I _ => (hper I).2
    _ = _ := (finsum_eq_sum_of_fintype _).symm

end Langlands.Global.StandardParabolicFamily
