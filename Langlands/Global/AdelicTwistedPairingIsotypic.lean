import Langlands.Global.AdelicTwistedPairingConeCoordinates
import Langlands.Global.AdelicSplitComponentIsotypicProjection
import Langlands.Global.ArthurRelativeTruncationFiniteSum

/-! # Isotypic forms in the `Q`-term of Lapid's twisted integral

Three properties of the `Q`-term of `I_P(φ, ψ, τ̂_P, T, ω)` for automorphic forms on
`Q(F) U_Q(𝔸) \ G(𝔸)`:

* a form whose constant term along `Q` has one exponent `κ` along the split component `A_Q` has a
  relative truncation with pure exponent `κ` along `A_Q`;
* the integrand is additive in each of the two forms;
* the integral of `Λ^{T,Q}φ conj(Λ^{T,Q}ψ)` over `M_Q(F) \ M_Q(𝔸)¹ × K` at a split point is, as a
  function of `T`, in every finite-dimensional space containing the integrals over
  `M_Q(F) \ M_Q(𝔸)¹`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj ENNReal NNReal Classical

set_option autoImplicit false

namespace Langlands.Global.ArthurTruncation

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions ArthurParabolicSpaces PositiveRealTorus

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "Roots" => characterLattice T
local notation "Δ" => simpleRelativeRoots i ν
local notation "Points" => AdelicGroupPoints F G
local notation "Pᵣ[" J "]" => parabolicRationalSubgroup F (Standard.parabolicHom i ν J)
local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
set_option quotPrecheck false in
local notation "Q[" S "]" => (𝓕).finsetIndex S

variable {SQ : Finset (characterLattice T)} (hSQ : SQ ⊆ simpleFinset ν hG hi)

set_option quotPrecheck false in
local notation "mG" => map F ((𝓕).M Q[SQ]) G ((𝓕).l Q[SQ] ≫ (𝓕).p Q[SQ])
set_option quotPrecheck false in
local notation "eB" => (𝓕).relativeSplitCoordinatesEquiv Q[SQ]
set_option quotPrecheck false in
local notation "M₁" => normOneSubgroup F ((𝓕).M Q[SQ])
set_option quotPrecheck false in
local notation "ΓM" => rationalNormOneSubgroup F ((𝓕).M Q[SQ])

include hSQ in
/-- **Pure exponents of the relative truncation.** Let `ϕ` be a continuous function on
`U_Q(𝔸) M_Q(F) \ G(𝔸)` whose constant term along `Q` is a sum of functions with polynomial orbits
of degree at most `n` for one exponent `κ` along `A_Q`. Then for every `y` there is a polynomial
`p` of degree at most `n` with `Λ^{T,Q}ϕ(a y) = a^κ p(log a)` for all `a ∈ A_Q`. -/
theorem exists_pureOrbit_relativeTruncation (Tp : V T) {ϕ : Points → ℂ} (hc : Continuous ϕ)
    (hinv : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F ((𝓕).p Q[SQ]) ((𝓕).iU Q[SQ])
      ((𝓕).l Q[SQ])) ϕ)
    {k n : ℕ} {κ : ComplexCharacterParameter F ((𝓕).P Q[SQ])} {f : Fin k → Points → ℂ}
    (hf : ∀ j, (𝓕).HasPolynomialOrbit Q[SQ] κ n (f j))
    (hdec : (𝓕).constantTerm Q[SQ] ϕ = ∑ j, f j) (y : Points) :
    ∃ p ∈ polynomialFunctions (RealCharacterDual F ((𝓕).P Q[SQ])) n,
      ∀ a : (𝓕).positiveSplitComponent Q[SQ],
        relativeTruncation hG hi D hK hρ SQ Tp ϕ
            (map F ((𝓕).P Q[SQ]) G ((𝓕).p Q[SQ]) a.val * y) =
          parameterPower F ((𝓕).P Q[SQ]) κ a.val * p (characterLog F ((𝓕).P Q[SQ]) a.val) := by
  have hmem := relativeTruncation_mem_splitOrbitSpace hG hi hν D hK hρ (subset_refl SQ) hSQ Tp hc
    hinv (lam := fun _ : Fin k => κ) hf hdec y
  obtain ⟨p, hp, he⟩ := (𝓕).exists_eq_sum_splitOrbitMap_of_mem Q[SQ] hmem
  refine ⟨∑ j, p j, Submodule.sum_mem _ fun j _ => hp j, fun a => ?_⟩
  have h := congrFun he a
  rw [h]
  simp only [StandardParabolicFamily.splitOrbitMap, LinearMap.coe_mk, AddHom.coe_mk,
    Finset.sum_apply, Finset.mul_sum]

omit [IsAffine G.X.left] in
include hν hSQ in
/-- **Additivity of the integrand of the `Q`-term** in both forms, for finite families of
continuous functions left invariant under the rational points of the unipotent radicals of the
standard parabolic subgroups contained in `Q`. -/
theorem twistedPairingIntegrand_finsetSum (SP : Finset Roots) (Tp : V T) (ω : V T →ₗ[ℝ] ℂ)
    {I I' : Type} (s : Finset I) (s' : Finset I') (f : I → Points → ℂ) (f' : I' → Points → ℂ)
    (hf : ∀ a ∈ s, Continuous (f a))
    (hinv : ∀ a ∈ s, ∀ S ⊆ SQ,
      IsLeftInvariantUnder F G (rationalImage F (Standard.unipotentHom i ν (S : Set Roots))) (f a))
    (hf' : ∀ b ∈ s', Continuous (f' b))
    (hinv' : ∀ b ∈ s', ∀ S ⊆ SQ,
      IsLeftInvariantUnder F G (rationalImage F (Standard.unipotentHom i ν (S : Set Roots)))
        (f' b))
    (x : Points) :
    twistedPairingIntegrand hG hi D hK hρ SQ SP Tp ω (fun y => ∑ a ∈ s, f a y)
        (fun y => ∑ b ∈ s', f' b y) x =
      ∑ a ∈ s, ∑ b ∈ s', twistedPairingIntegrand hG hi D hK hρ SQ SP Tp ω (f a) (f' b) x := by
  unfold twistedPairingIntegrand
  rw [relativeTruncation_finsetSum hG hi hν D hK hρ hSQ Tp s f hf hinv x,
    relativeTruncation_finsetSum hG hi hν D hK hρ hSQ Tp s' f' hf' hinv' x, map_sum]
  simp only [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

include hSQ in
/-- **The integral over `M_Q(F) \ M_Q(𝔸)¹ × K` at a split point as a function of `T`.** Let `ϕ`,
`ψ` be continuous functions on `U_Q(𝔸) M_Q(F) \ G(𝔸)`, `U` a finite-dimensional space of functions
of `T` and `C₀` a set of truncation parameters such that for every `g ∈ G(𝔸)` the integral of
`m ↦ Λ^{T,Q}ϕ(m g) conj(Λ^{T,Q}ψ(m g))` over `M_Q(F) \ M_Q(𝔸)¹` agrees on `C₀` with a function of
`U`. If `(m, κ) ↦ Λ^{T,Q}ϕ(b(x) m κ) conj(Λ^{T,Q}ψ(b(x) m κ))` is integrable on `M_Q(𝔸)¹ × K` for
`T ∈ C₀`, then its integral agrees on `C₀` with a function of `U`. -/
theorem exists_mem_eq_integral_splitPairing (U : Submodule ℂ (V T → ℂ)) [FiniteDimensional ℂ U]
    (C₀ : Set (V T)) {ϕ ψ : Points → ℂ} (hϕc : Continuous ϕ) (hψc : Continuous ψ)
    (hϕinv : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F ((𝓕).p Q[SQ]) ((𝓕).iU Q[SQ])
      ((𝓕).l Q[SQ])) ϕ)
    (hψinv : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F ((𝓕).p Q[SQ]) ((𝓕).iU Q[SQ])
      ((𝓕).l Q[SQ])) ψ)
    (H11 : ∀ g : Points, ∃ P ∈ U, ∀ Tp ∈ C₀,
      ∫ q, relativeTruncation hG hi D hK hρ SQ Tp ϕ (mG (q.out : M₁) * g) *
          (starRingEnd ℂ) (relativeTruncation hG hi D hK hρ SQ Tp ψ (mG (q.out : M₁) * g))
        ∂(LeftCosetSpace.discreteQuotientMeasure ΓM
          (isDiscrete_rationalNormOneSubgroup F ((𝓕).M Q[SQ])) (Measure.haar : Measure M₁)) =
        P Tp)
    (x : (𝓕).relativeSimpleRoots Q[SQ] → ℝ)
    (hint : ∀ Tp ∈ C₀, Integrable (splitPairing hG hi hν D hK hρ SQ Tp ϕ ψ x)
      ((𝓕).leviCompactMeasure Q[SQ] (isIwasawaCompact_familyBot hG hi hν hK))) :
    ∃ q ∈ U, ∀ Tp ∈ C₀, ∫ y, splitPairing hG hi hν D hK hρ SQ Tp ϕ ψ x y
        ∂((𝓕).leviCompactMeasure Q[SQ] (isIwasawaCompact_familyBot hG hi hν hK)) = q Tp := by
  have hK𝓕 := isIwasawaCompact_familyBot hG hi hν hK
  have hSQΔ : (SQ : Set Roots) ⊆ Δ := fun β hβ => (mem_simpleFinset hG hi).mp (hSQ hβ)
  have : IsAffineHom ((𝓕).M Q[SQ]).X.hom :=
    ((𝓕).isCompatible Q[SQ]).levi.isConnectedReductive.isAffineHom
  have : IsFiniteMeasure (LeftCosetSpace.haarQuotientMeasure ΓM
      (isDiscrete_rationalNormOneSubgroup F ((𝓕).M Q[SQ]))) :=
    AdelicSiegelFactors.isFiniteMeasure_normOneRationalQuotientHaarMeasure_of_connectedReductive F
      ((𝓕).M Q[SQ]) ((𝓕).isCompatible Q[SQ]).levi.isConnectedReductive
  have : IsFiniteMeasure ((Measure.haar : Measure M₁).restrict
      (LeftCosetSpace.fundamentalDomain ΓM (isDiscrete_rationalNormOneSubgroup F ((𝓕).M Q[SQ])))) :=
    isFiniteMeasure_restrict.mpr (LeftCosetSpace.haar_fundamentalDomain_ne_top _ _)
  choose P hPU hP using H11
  -- invariance and measurability of the relative truncations
  have hU : ∀ {φ : Points → ℂ}, IsLeftInvariantUnder F G (parabolicQuotientSubgroup F
      ((𝓕).p Q[SQ]) ((𝓕).iU Q[SQ]) ((𝓕).l Q[SQ])) φ → ∀ S ⊆ SQ,
      ∀ g₀ ∈ rationalImage F (Standard.unipotentHom i ν (S : Set Roots)), ∀ g, φ (g₀ * g) = φ g :=
    fun hφ S hS => (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hSQ hS hφ).2
  have hPinv : ∀ {φ : Points → ℂ}, IsLeftInvariantUnder F G (parabolicQuotientSubgroup F
      ((𝓕).p Q[SQ]) ((𝓕).iU Q[SQ]) ((𝓕).l Q[SQ])) φ →
      ∀ a ∈ Pᵣ[(SQ : Set Roots)], ∀ x, φ ((a : Points) * x) = φ x :=
    fun hφ a ha x => (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hSQ subset_rfl
      hφ).1 a ((mem_parabolicRationalSubgroup_iff a).mp ha) x
  have hΛinv : ∀ {φ : Points → ℂ}, IsLeftInvariantUnder F G (parabolicQuotientSubgroup F
      ((𝓕).p Q[SQ]) ((𝓕).iU Q[SQ]) ((𝓕).l Q[SQ])) φ → ∀ (Tp : V T),
      ∀ g₀ ∈ rationalImage F ((𝓕).p Q[SQ]), ∀ z : Points,
      relativeTruncation hG hi D hK hρ SQ Tp φ (g₀ * z) =
        relativeTruncation hG hi D hK hρ SQ Tp φ z := by
    intro φ hφ Tp g₀ hg₀ z
    rw [rationalImage_familyParabolic hG hi hν hSQ] at hg₀
    exact relativeTruncation_rationalParabolic_mul hG hi hν D hK hρ Tp hSQΔ (hPinv hφ)
      ⟨⟨g₀, rationalImage_le_rationalSubgroup _ hg₀⟩,
        (mem_parabolicRationalSubgroup_iff _).mpr hg₀⟩ z
  -- the integrand on `M_Q(𝔸)¹` for a fixed right translate
  let Fn : V T → Points → M₁ → ℂ := fun Tp g m =>
    relativeTruncation hG hi D hK hρ SQ Tp ϕ (mG m.val * g) *
      (starRingEnd ℂ) (relativeTruncation hG hi D hK hρ SQ Tp ψ (mG m.val * g))
  have hFm : ∀ Tp g, Measurable (Fn Tp g) := by
    intro Tp g
    have hc : Continuous fun m : M₁ => mG m.val * g :=
      ((map F _ G _).continuous.comp continuous_subtype_val).mul continuous_const
    exact ((measurable_relativeTruncation hG hi hν D hK hρ hSQ Tp hϕc.measurable
      (hU hϕinv)).comp hc.measurable).mul (Complex.continuous_conj.measurable.comp
        ((measurable_relativeTruncation hG hi hν D hK hρ hSQ Tp hψc.measurable
          (hU hψinv)).comp hc.measurable))
  have hFinv : ∀ Tp g, ∀ r0 ∈ ΓM, ∀ m : M₁, Fn Tp g (r0 * m) = Fn Tp g m := by
    intro Tp g r0 hr0 m
    have hr0' : mG r0.val ∈ rationalImage F ((𝓕).p Q[SQ]) := by
      obtain ⟨r, hr⟩ := (InducedInnerProductIntegrable.mem_rationalNormOneSubgroup_iff r0).mp hr0
      rw [← hr]
      exact rationalImage_comp_le ((𝓕).l Q[SQ]) ((𝓕).p Q[SQ]) ⟨r, rfl⟩
    have hpt : mG (r0 * m).val * g = mG r0.val * (mG m.val * g) := by
      rw [Subgroup.coe_mul, map_mul, mul_assoc]
    change relativeTruncation hG hi D hK hρ SQ Tp ϕ (mG (r0 * m).val * g) *
      (starRingEnd ℂ) (relativeTruncation hG hi D hK hρ SQ Tp ψ (mG (r0 * m).val * g)) = _
    rw [hpt, hΛinv hϕinv Tp _ hr0', hΛinv hψinv Tp _ hr0']
  have hfd : ∀ Tp g, ∫ m in LeftCosetSpace.fundamentalDomain ΓM
        (isDiscrete_rationalNormOneSubgroup F ((𝓕).M Q[SQ])), Fn Tp g m
        ∂(Measure.haar : Measure M₁) =
      ∫ q, Fn Tp g q.out ∂(LeftCosetSpace.discreteQuotientMeasure ΓM
        (isDiscrete_rationalNormOneSubgroup F ((𝓕).M Q[SQ])) (Measure.haar : Measure M₁)) := by
    intro Tp g
    rw [LeftCosetSpace.discreteQuotientMeasure]
    refine Eq.symm ((LeftCosetSpace.integral_quotientMeasure ΓM _ _ (fun q => Fn Tp g q.out)
      (LeftCosetSpace.measurable_out_of_invariant ΓM (hFm Tp g)
        (hFinv Tp g)).aestronglyMeasurable).trans ?_)
    exact integral_congr_ae (Filter.Eventually.of_forall fun m =>
      LeftCosetSpace.out_mk_of_invariant ΓM (Fn Tp g) (hFinv Tp g) m)
  -- the split point is central in `M_Q`
  obtain ⟨a, ha, -⟩ := exists_positiveSplitComponent_splitPoint hG hi hν hK hρ ((eB).symm x)
  set bx := (𝓕).relativeSplitPoint Q[SQ] ((eB).symm x) with hbx
  have hcomm : ∀ (m : M₁) (κ : Points), bx * (mG m.val * κ) = mG m.val * (bx * κ) := by
    intro m κ
    rw [← mul_assoc, ← mul_assoc, ← ha, ((𝓕).commute_positiveSplitComponent_levi Q[SQ] a m.val).eq]
  have hinner : ∀ Tp ∈ C₀, ∀ κ : K,
      ∫ m, splitPairing hG hi hν D hK hρ SQ Tp ϕ ψ x (m, κ)
        ∂((Measure.haar : Measure M₁).restrict (LeftCosetSpace.fundamentalDomain ΓM
          (isDiscrete_rationalNormOneSubgroup F ((𝓕).M Q[SQ])))) = P (bx * κ.val) Tp := by
    intro Tp hTp κ
    rw [← hP (bx * κ.val) Tp hTp]
    refine Eq.trans ?_ (hfd Tp (bx * κ.val))
    refine integral_congr_ae (Filter.Eventually.of_forall fun m => ?_)
    change relativeTruncation hG hi D hK hρ SQ Tp ϕ (bx * (mG m.val * κ.val)) *
      (starRingEnd ℂ) (relativeTruncation hG hi D hK hρ SQ Tp ψ (bx * (mG m.val * κ.val))) = _
    rw [hcomm m κ.val]
  have hi : ∀ Tp ∈ C₀, Integrable (fun κ : K => P (bx * κ.val) Tp)
      (compactHaarProbability F G K hK𝓕.isCompact) := by
    intro Tp hTp
    refine ((hint Tp hTp).integral_prod_right).congr
      (Filter.Eventually.of_forall fun κ => hinner Tp hTp κ)
  obtain ⟨q, hqU, hq⟩ := Langlands.Analysis.exists_mem_eq_integral_on
    (compactHaarProbability F G K hK𝓕.isCompact) U C₀ (w := fun κ : K => P (bx * κ.val))
    (fun κ => hPU _) hi
  refine ⟨q, hqU, fun Tp hTp => ?_⟩
  rw [← hq Tp hTp]
  refine (integral_prod_symm _ (hint Tp hTp)).trans ?_
  exact integral_congr_ae (Filter.Eventually.of_forall fun κ => hinner Tp hTp κ)

end Langlands.Global.ArthurTruncation
