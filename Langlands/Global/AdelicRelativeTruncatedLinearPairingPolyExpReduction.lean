import Langlands.Global.AdelicRelativeTruncatedLinearPairingPolyExpStatement
import Langlands.Global.AdelicRelativeTruncationGammaTermPolyExpStatement
import Langlands.Global.AdelicNestedConstantTermExponentStatement
import Langlands.Global.ArthurTruncationGammaExpansion
import Langlands.Analysis.PolynomialExponentialArithmetic

/-! # Truncated Levi pairings from the terms of Arthur's `Γ'` expansion

Lapid 2011, (11) (p.321), in its linear form `RelativeTruncatedLinearPairingPolyExpStatement`,
follows from three statements and Arthur's `Γ'` expansion of the relative truncation:

* `RelativeTruncationGammaTermPolyExpStatement`: for `R ⊆ Q` and `T_1` regular enough, the Levi
  pairing of the `R`-term of the `Γ'` expansion of `Λ^{T_1 + X, Q} φ` with `ψ` is a polynomial
  exponential function of `X`, with the exponents `X ↦ ⟨λ + μ̄ − 2ρ_R, ((X^Q)_{R'})_R⟩`
  (`R ⊆ R' ⊆ Q`) for the exponents `λ`, `μ` of `φ_R`, `ψ_R`;
* `NestedConstantTermExponentStatement`: the restriction to `A_{R'}` of an exponent of `φ_R`
  (in a decomposition with distinct exponents and nonzero summands) is an exponent of `φ_{R'}`;
* `NestedExponentPairingStatement`: `⟨z, (Y_{R'})_R⟩ = ⟨z|_{A_{R'}}, Y_{R'}⟩`, and restriction
  commutes with conjugation.

`ArthurTruncation.relativeTruncation_add_eq_sum_gammaPrime` adapts Arthur's shifted-cutoff identity
(1981, §2, p. 13) and its trace-kernel substitution (p. 16) to relative truncations. This gives
`Λ^{T, Q} φ = ∑_{R ⊆ Q} (R-term at T_1, X = T − T_1)`, so the pairing with `ψ` is
`∑_{R ⊆ Q} P_R(T − T_1)`. Each `P_R` is polynomial exponential; its exponents
`⟨λ + μ̄ − 2ρ_R, ((X^Q)_{R'})_R⟩` equal `⟨λ' + μ̄' − 2ρ_{R'}, (X^Q)_{R'}⟩` with `λ' = λ|_{A_{R'}}`,
`μ' = μ|_{A_{R'}}` exponents of `φ_{R'}`, `ψ_{R'}`; these are the exponents
`relativeTruncatedInnerProductExponent` required for `R'`. To apply the exponent comparison, the
given decompositions of `φ_R` and `ψ_R` are first regrouped by exponent, discarding the summands
that vanish.

* `labelFiberSum`, `labelSupport`, `labelEnum`: regrouping a finite sum by labels.
* `StandardParabolicFamily.HasPolynomialOrbit.finset_sum`: finite sums of functions with the same
  exponent and degree bound.
* `relativeGammaTermExponent_eq_relativeTruncatedInnerProductExponent`: the exponent comparison.
* `ArthurTruncation.integrable_and_integral_relativeTruncation_mul_eq_sum`: integrating the `Γ'`
  expansion against a weight.
* `relativeTruncatedLinearPairingPolyExp_of_gammaTerm`: the implication. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints ArthurTruncation
  ArthurParabolicSpaces

/-! ### Regrouping a finite sum by labels -/

section Regroup

variable {Iₓ κ M : Type*} [Fintype Iₓ] [AddCommMonoid M]

/-- The sum of the terms `f j` whose label `lab j` is `x`. -/
def labelFiberSum (lab : Iₓ → κ) (f : Iₓ → M) (x : κ) : M :=
  ∑ j ∈ Finset.univ.filter (fun j => lab j = x), f j

/-- The labels whose fiber sum is nonzero. -/
def labelSupport (lab : Iₓ → κ) (f : Iₓ → M) : Finset κ :=
  (Finset.univ.image lab).filter (fun x => labelFiberSum lab f x ≠ 0)

/-- An enumeration of `labelSupport lab f`. -/
def labelEnum (lab : Iₓ → κ) (f : Iₓ → M) : Fin (labelSupport lab f).card → κ :=
  fun t => ((labelSupport lab f).equivFin.symm t : κ)

theorem labelSupport_card_le (lab : Iₓ → κ) (f : Iₓ → M) :
    (labelSupport lab f).card ≤ Fintype.card Iₓ :=
  (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans Finset.card_univ.le)

theorem labelFiberSum_ne_zero {lab : Iₓ → κ} {f : Iₓ → M} {x : κ} (hx : x ∈ labelSupport lab f) :
    labelFiberSum lab f x ≠ 0 :=
  (Finset.mem_filter.mp hx).2

theorem labelEnum_mem (lab : Iₓ → κ) (f : Iₓ → M) (t : Fin (labelSupport lab f).card) :
    labelEnum lab f t ∈ labelSupport lab f :=
  ((labelSupport lab f).equivFin.symm t).property

/-- Regrouping by labels: `∑_j f j = ∑_{x ∈ labelSupport} labelFiberSum x`. -/
theorem sum_eq_sum_labelSupport (lab : Iₓ → κ) (f : Iₓ → M) :
    ∑ j, f j = ∑ x ∈ labelSupport lab f, labelFiberSum lab f x := by
  rw [labelSupport, Finset.sum_filter_ne_zero]
  exact (Finset.sum_fiberwise_of_maps_to (fun j _ => Finset.mem_image_of_mem lab
    (Finset.mem_univ j)) f).symm

/-- Regrouping by labels, enumerated: `∑_j f j = ∑_t labelFiberSum (labelEnum t)`. -/
theorem sum_eq_sum_labelEnum (lab : Iₓ → κ) (f : Iₓ → M) :
    ∑ j, f j = ∑ t, labelFiberSum lab f (labelEnum lab f t) := by
  rw [sum_eq_sum_labelSupport, ← Finset.sum_coe_sort]
  exact (Equiv.sum_comp (labelSupport lab f).equivFin.symm
    (fun x : labelSupport lab f => labelFiberSum lab f x)).symm

end Regroup

/-! ### Finite sums of functions with a common exponent -/

namespace StandardParabolicFamily

variable {F : Type*} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)

/-- A finite sum of functions with polynomial orbits of the same exponent `λ` and degree bound
`k` along the split component of a standard parabolic has a polynomial orbit of exponent `λ` and
degree bound `k`. -/
theorem HasPolynomialOrbit.finset_sum {Iₓ : Type*} (s : Finset Iₓ)
    {J : StandardIndex F G fam.i fam.ν} {lam : ComplexCharacterParameter F (fam.P J)} {k : ℕ}
    {f : Iₓ → AdelicGroupPoints F G → ℂ} (hf : ∀ j ∈ s, fam.HasPolynomialOrbit J lam k (f j)) :
    fam.HasPolynomialOrbit J lam k (∑ j ∈ s, f j) := by
  intro g
  have h : ∀ j ∈ s, ∃ p ∈ polynomialFunctions (RealCharacterDual F (fam.P J)) k,
      ∀ x ∈ fam.positiveSplitComponent J,
        fam.unnormalizedAction J x (f j) g * parameterPower F (fam.P J) (-lam) x =
          p (characterLog F (fam.P J) x) :=
    fun j hj => hf j hj g
  choose! p hp heval using h
  refine ⟨∑ j ∈ s, p j, Submodule.sum_mem _ hp, fun x hx => ?_⟩
  simp only [unnormalizedAction, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j hj => heval j hj x hx

omit [NumberField F] in
/-- Smaller finsets give smaller standard indices. -/
theorem finsetIndex_le_finsetIndex {S S' : Finset (characterLattice fam.T)} (h : S ⊆ S') :
    fam.finsetIndex S ≤ fam.finsetIndex S' := by
  change (S : Set (characterLattice fam.T)) ∩ simpleRelativeRoots fam.i fam.ν ⊆
    (S' : Set (characterLattice fam.T)) ∩ simpleRelativeRoots fam.i fam.ν
  exact Set.inter_subset_inter_left _ (Finset.coe_subset.mpr h)

end StandardParabolicFamily

/-! ### Comparison of exponents -/

/-- **The exponents of the `Γ'` terms are exponents of truncated Levi pairings.** For standard
indices `S ≤ S'` of the canonical family (parabolic subgroups `R ⊆ R'`) and parameters `x`, `y`
of `R`, the form `X ↦ ⟨x + ȳ − 2ρ_R, ((X − X_Q)_{R'})_R⟩` is the form
`X ↦ ⟨x' + ȳ' − 2ρ_{R'}, (X − X_Q)_{R'}⟩` with `x'`, `y'` the restrictions of `x`, `y` to
`A_{R'}`: pair with `(·)_{R'}` (`NestedExponentPairingStatement`), use linearity of the
restriction, its compatibility with conjugation and `ρ_R|_{A_{R'}} = ρ_{R'}`
(`nestedExponentRestrict_halfModulusParameter`). -/
theorem relativeGammaTermExponent_eq_relativeTruncatedInnerProductExponent
    (hpair : NestedExponentPairingStatement)
    {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G) [Mono i.hom.hom.left]
    (ν : cocharacterLattice T) (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
    (J J' : Set (characterLattice T)) {S S' : StandardIndex F G i ν} (h : S ≤ S')
    (hJ' : S'.1 = J')
    (x y : ComplexCharacterParameter F
      ((StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).P S)) :
    relativeGammaTermExponent F i ν hG hi hν D J J' S x y =
      relativeTruncatedInnerProductExponent F i ν hG hi hν D J S'
        ((StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).nestedExponentRestrict h x)
        ((StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).nestedExponentRestrict h y) := by
  subst hJ'
  have := (StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).affineP S
  have := (StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).finiteTypeP S
  have := (StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).affineP S'
  have := (StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).finiteTypeP S'
  have hp := (hpair F G T i ν hG hi hν D S S' h
    (x + parameterConj F _ y - (2 : ℂ) • halfModulusParameter F
      ((StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).P S))).1
  have hc' := (hpair F G T i ν hG hi hν D S S' h y).2
  apply LinearMap.ext
  intro v
  have e : complexParameterPairing F
      ((StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).P S)
      (x + parameterConj F _ y - (2 : ℂ) • halfModulusParameter F
        ((StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).P S))
      (toCharacterDual F i ν S.1 (ArthurRelative.levelProjection hG hi ν D S'.1
        ((LinearMap.id - ArthurRelative.levelProjection hG hi ν D J : V T →ₗ[ℝ] V T) v))) =
    complexParameterPairing F
      ((StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).P S')
      ((StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).nestedExponentRestrict h
        (x + parameterConj F _ y - (2 : ℂ) • halfModulusParameter F
          ((StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).P S)))
      (toCharacterDual F i ν S'.1
        ((LinearMap.id - ArthurRelative.levelProjection hG hi ν D J : V T →ₗ[ℝ] V T) v)) :=
    LinearMap.congr_fun hp
      ((LinearMap.id - ArthurRelative.levelProjection hG hi ν D J : V T →ₗ[ℝ] V T) v)
  change complexParameterPairing F
      ((StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).P S)
      (x + parameterConj F _ y - (2 : ℂ) • halfModulusParameter F
        ((StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).P S))
      (toCharacterDual F i ν S.1 (ArthurRelative.levelProjection hG hi ν D S'.1
        ((LinearMap.id - ArthurRelative.levelProjection hG hi ν D J : V T →ₗ[ℝ] V T) v))) =
    complexParameterPairing F
      ((StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).P S')
      ((StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).nestedExponentRestrict h x +
        parameterConj F _
          ((StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).nestedExponentRestrict h y) -
        (2 : ℂ) • halfModulusParameter F
          ((StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).P S'))
      (toCharacterDual F i ν S'.1
        ((LinearMap.id - ArthurRelative.levelProjection hG hi ν D J : V T →ₗ[ℝ] V T) v))
  have hhalf : (StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).nestedExponentRestrict h
      (halfModulusParameter F ((StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).P S)) =
      halfModulusParameter F ((StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).P S') :=
    StandardParabolicFamily.nestedExponentRestrict_halfModulusParameter _ h
  rw [e, map_sub, map_add, map_smul, hhalf, hc']

/-! ### Integrating the `Γ'` expansion -/

namespace ArthurTruncation

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)}
  (hK₀ : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

include hν in
/-- **Integrating Arthur's `Γ'` expansion against a weight.** Let `P` be standard,
`φ` left invariant under `P(F)`, `x : Ω → G(𝔸)` and `w : Ω → ℂ` on a measure space `Ω`, and
`T_1 ∈ 𝔞_0`. Suppose that for every `R ⊆ P` and `X ∈ 𝔞_0` the function
`q ↦ (∑_{δ ∈ R(F)\P(F)} Λ^{T_1, R} φ(δ x_q) Γ'^P_R(H_0(δ x_q) − T_1, X)) w(q)` is integrable
with integral `P_R(X)`. Then for every `T` the function `q ↦ Λ^{T, P} φ(x_q) w(q)` is integrable
with integral `∑_{R ⊆ P} P_R(T − T_1)` (`relativeTruncation_add_eq_sum_gammaPrime` with
`X = T − T_1`). -/
theorem integrable_and_integral_relativeTruncation_mul_eq_sum {Ω : Type*} [MeasurableSpace Ω]
    (mu : Measure Ω) (x : Ω → AdelicGroupPoints F G) (w : Ω → ℂ)
    {SQ : Finset (characterLattice T)} (hSQ : SQ ⊆ simpleFinset ν hG hi)
    {φ : AdelicGroupPoints F G → ℂ}
    (hφ : ∀ a ∈ parabolicRationalSubgroup F
        (Standard.parabolicHom i ν (SQ : Set (characterLattice T))),
      ∀ y, φ ((a : AdelicGroupPoints F G) * y) = φ y)
    (T₁ : V T) (P : Finset (characterLattice T) → V T → ℂ)
    (hP : ∀ SR, SR ⊆ SQ → ∀ X : V T,
      Integrable (fun q : Ω =>
        (∑' c : RelativeCosets (F := F) (i := i) (ν := ν) (SR : Set (characterLattice T))
            (SQ : Set (characterLattice T)),
          relativeTruncation hG hi D hK₀ hρ SR T₁ φ
              ((((Quotient.out c : parabolicRationalSubgroup F
                (Standard.parabolicHom i ν (SQ : Set (characterLattice T)))) :
                  rationalSubgroup F G) : AdelicGroupPoints F G) * x q) *
            (ArthurRelative.gammaPrime hG hi ν D SR SQ
              (height hi hK₀ hρ
                ((((Quotient.out c : parabolicRationalSubgroup F
                  (Standard.parabolicHom i ν (SQ : Set (characterLattice T)))) :
                    rationalSubgroup F G) : AdelicGroupPoints F G) * x q) - T₁) X : ℂ)) *
          w q) mu ∧
      ∫ q, (∑' c : RelativeCosets (F := F) (i := i) (ν := ν) (SR : Set (characterLattice T))
            (SQ : Set (characterLattice T)),
          relativeTruncation hG hi D hK₀ hρ SR T₁ φ
              ((((Quotient.out c : parabolicRationalSubgroup F
                (Standard.parabolicHom i ν (SQ : Set (characterLattice T)))) :
                  rationalSubgroup F G) : AdelicGroupPoints F G) * x q) *
            (ArthurRelative.gammaPrime hG hi ν D SR SQ
              (height hi hK₀ hρ
                ((((Quotient.out c : parabolicRationalSubgroup F
                  (Standard.parabolicHom i ν (SQ : Set (characterLattice T)))) :
                    rationalSubgroup F G) : AdelicGroupPoints F G) * x q) - T₁) X : ℂ)) *
          w q ∂mu = P SR X)
    (Tp : V T) :
    Integrable (fun q => relativeTruncation hG hi D hK₀ hρ SQ Tp φ (x q) * w q) mu ∧
      ∫ q, relativeTruncation hG hi D hK₀ hρ SQ Tp φ (x q) * w q ∂mu =
        ∑ SR ∈ SQ.powerset, P SR (Tp - T₁) := by
  have hexp : ∀ y : AdelicGroupPoints F G, relativeTruncation hG hi D hK₀ hρ SQ Tp φ y =
      ∑ SR ∈ SQ.powerset,
        ∑' c : RelativeCosets (F := F) (i := i) (ν := ν) (SR : Set (characterLattice T))
            (SQ : Set (characterLattice T)),
          relativeTruncation hG hi D hK₀ hρ SR T₁ φ
              ((((Quotient.out c : parabolicRationalSubgroup F
                (Standard.parabolicHom i ν (SQ : Set (characterLattice T)))) :
                  rationalSubgroup F G) : AdelicGroupPoints F G) * y) *
            (ArthurRelative.gammaPrime hG hi ν D SR SQ
              (height hi hK₀ hρ
                ((((Quotient.out c : parabolicRationalSubgroup F
                  (Standard.parabolicHom i ν (SQ : Set (characterLattice T)))) :
                    rationalSubgroup F G) : AdelicGroupPoints F G) * y) - T₁) (Tp - T₁) : ℂ) := by
    intro y
    have h := (relativeTruncation_add_eq_sum_gammaPrime hG hi hν D hK₀ hρ T₁ hSQ hφ
      (Tp - T₁) y).2
    rw [add_sub_cancel] at h
    exact h
  simp only [hexp, Finset.sum_mul]
  have hint : ∀ SR ∈ SQ.powerset, _ := fun SR hSR => (hP SR (Finset.mem_powerset.mp hSR) (Tp - T₁)).1
  refine ⟨integrable_finsetSum _ hint, ?_⟩
  rw [integral_finsetSum _ hint]
  exact Finset.sum_congr rfl fun SR hSR => (hP SR (Finset.mem_powerset.mp hSR) (Tp - T₁)).2

end ArthurTruncation

/-! ### The reduction -/

set_option maxHeartbeats 2000000 in
/-- **The linear half of Lapid 2011, (11), from the terms of Arthur's `Γ'` expansion.**
`RelativeTruncatedLinearPairingPolyExpStatement` follows from
`RelativeTruncationGammaTermPolyExpStatement`, `NestedConstantTermExponentStatement` and
`NestedExponentPairingStatement`. The threshold is the one of the `Γ'`-term statement and the
degree budget is `2^{|Δ_0|} l` for its budget `l`: fix `T_1` beyond the threshold; then
`∫ Λ^{T,Q} φ · conj ψ = ∑_{R ⊆ Q} P_R(T − T_1)`, and the exponents of each `P_R` are among the
required ones after regrouping the decompositions of `φ_R`, `ψ_R` by exponent. -/
theorem relativeTruncatedLinearPairingPolyExp_of_gammaTerm
    (hgam : RelativeTruncationGammaTermPolyExpStatement)
    (hexp : NestedConstantTermExponentStatement) (hpair : NestedExponentPairingStatement) :
    RelativeTruncatedLinearPairingPolyExpStatement := by
  intro F _ _ G _ _ T i _ ν hG hi hν
  dsimp only
  intro D hρ K hK hK₀ hKS hpos N d rho hsmooth hrho
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨c₀, hc₀⟩ := hgam F G T i ν hG hi hν D hρ K hK hK₀ hKS hpos rho hsmooth hrho
  refine ⟨c₀, fun b n => ?_⟩
  obtain ⟨la, hla⟩ := hc₀ b n
  refine ⟨2 ^ (simpleFinset ν hG hi).card * la, ?_⟩
  intro SQ hSQ μM hμM φ ψ hφ hψ k k' hk hk' lam lam' f f' hf hf' hφc hψc g
  by_cases hT : ∃ T₁ : V T, ∀ α ∈ simpleRelativeRoots i ν, c₀ < eval T α T₁
  swap
  · exact ⟨fun _ => 0, Langlands.Analysis.IsPolyExpWithin.zero _ _,
      fun Tp hTp => (hT ⟨Tp, hTp⟩).elim⟩
  obtain ⟨T₁, hT₁⟩ := hT
  set 𝓕 := StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν with h𝓕
  -- orbits of the regrouped summands
  have horb : ∀ S, S ≤ 𝓕.finsetIndex SQ → ∀ κ,
      𝓕.HasPolynomialOrbit S κ n (labelFiberSum (lam S) (f S) κ) := fun S hS κ =>
    StandardParabolicFamily.HasPolynomialOrbit.finset_sum 𝓕 _ fun j hj => by
      rw [← (Finset.mem_filter.mp hj).2]
      exact hf S hS j
  have horb' : ∀ S, S ≤ 𝓕.finsetIndex SQ → ∀ κ,
      𝓕.HasPolynomialOrbit S κ n (labelFiberSum (lam' S) (f' S) κ) := fun S hS κ =>
    StandardParabolicFamily.HasPolynomialOrbit.finset_sum 𝓕 _ fun j hj => by
      rw [← (Finset.mem_filter.mp hj).2]
      exact hf' S hS j
  have hcard : ∀ S, (labelSupport (lam S) (f S)).card ≤ b := fun S =>
    (labelSupport_card_le _ _).trans ((Fintype.card_fin _).le.trans (hk S))
  have hcard' : ∀ S, (labelSupport (lam' S) (f' S)).card ≤ b := fun S =>
    (labelSupport_card_le _ _).trans ((Fintype.card_fin _).le.trans (hk' S))
  have key := fun (SR : Finset (characterLattice T)) (hSR : SR ⊆ SQ) =>
    hla SQ hSQ SR hSR μM hμM φ ψ hφ hψ _ _ (hcard _) (hcard' _)
      (labelEnum (lam (𝓕.finsetIndex SR)) (f (𝓕.finsetIndex SR)))
      (labelEnum (lam' (𝓕.finsetIndex SR)) (f' (𝓕.finsetIndex SR)))
      (fun t => labelFiberSum (lam (𝓕.finsetIndex SR)) (f (𝓕.finsetIndex SR))
        (labelEnum (lam (𝓕.finsetIndex SR)) (f (𝓕.finsetIndex SR)) t))
      (fun t => labelFiberSum (lam' (𝓕.finsetIndex SR)) (f' (𝓕.finsetIndex SR))
        (labelEnum (lam' (𝓕.finsetIndex SR)) (f' (𝓕.finsetIndex SR)) t))
      (fun t => horb _ (𝓕.finsetIndex_le_finsetIndex hSR) _)
      (fun t => horb' _ (𝓕.finsetIndex_le_finsetIndex hSR) _)
      ((hφc _ (𝓕.finsetIndex_le_finsetIndex hSR)).trans (sum_eq_sum_labelEnum _ _))
      ((hψc _ (𝓕.finsetIndex_le_finsetIndex hSR)).trans (sum_eq_sum_labelEnum _ _))
      g T₁ hT₁
  choose! P hP hPX using key
  refine ⟨fun Tp => ∑ SR ∈ SQ.powerset, P SR (Tp - T₁), ?_, fun Tp _ => ?_⟩
  · refine (Langlands.Analysis.IsPolyExpWithin.finset_sum (l := la) SQ.powerset
      fun SR hSR => ?_).mono_bound ?_
    · have hSR' := Finset.mem_powerset.mp hSR
      refine (((hP SR hSR').comp_add_const (-T₁)).congr fun v =>
        congrArg (P SR) (sub_eq_add_neg v T₁).symm).mono_exponents ?_
      rintro ℓ ⟨SR', hRR', hR'Q, t, t', rfl⟩
      have hRle := 𝓕.finsetIndex_le_finsetIndex hRR'
      have hR'le := 𝓕.finsetIndex_le_finsetIndex hR'Q
      obtain ⟨j, hj⟩ := hexp F G 𝓕 hsmooth _ rho (𝓕.finsetIndex SQ) (𝓕.finsetIndex SR)
        (𝓕.finsetIndex SR') hRle hR'le φ hφ n _ _ (fun κ _ => horb _ ((hRle.trans hR'le)) κ)
        ((hφc _ (hRle.trans hR'le)).trans (sum_eq_sum_labelSupport _ _)) n _ _ _
        (hf _ hR'le) (hφc _ hR'le) _ (labelEnum_mem _ _ t) (labelFiberSum_ne_zero
          (labelEnum_mem _ _ t))
      obtain ⟨j', hj'⟩ := hexp F G 𝓕 hsmooth _ rho (𝓕.finsetIndex SQ) (𝓕.finsetIndex SR)
        (𝓕.finsetIndex SR') hRle hR'le ψ hψ n _ _ (fun κ _ => horb' _ ((hRle.trans hR'le)) κ)
        ((hψc _ (hRle.trans hR'le)).trans (sum_eq_sum_labelSupport _ _)) n _ _ _
        (hf' _ hR'le) (hψc _ hR'le) _ (labelEnum_mem _ _ t') (labelFiberSum_ne_zero
          (labelEnum_mem _ _ t'))
      refine ⟨𝓕.finsetIndex SR', hR'le, j, j', ?_⟩
      rw [← hj, ← hj']
      exact relativeGammaTermExponent_eq_relativeTruncatedInnerProductExponent hpair i ν hG hi
        hν D _ _ hRle (Set.inter_eq_left.mpr fun _ h => (mem_simpleFinset hG hi).mp
          (hSQ (hR'Q h))) _ _
    · rw [Finset.card_powerset]
      exact Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right two_pos (Finset.card_le_card hSQ))
  · have hφinv : ∀ a ∈ parabolicRationalSubgroup F
        (Standard.parabolicHom i ν (SQ : Set (characterLattice T))),
        ∀ y, φ ((a : AdelicGroupPoints F G) * y) = φ y := by
      intro a ha y
      have h1 := (mem_parabolicRationalSubgroup_iff a).mp ha
      have hQΔ : (SQ : Set (characterLattice T)) ∩ simpleRelativeRoots i ν = SQ :=
        Set.inter_eq_left.mpr fun _ h => (mem_simpleFinset hG hi).mp (hSQ h)
      have h2 : (a : AdelicGroupPoints F G) ∈ rationalImage F (𝓕.p (𝓕.finsetIndex SQ)) := by
        change _ ∈ rationalImage F (Standard.parabolicHom i ν
          ((SQ : Set (characterLattice T)) ∩ simpleRelativeRoots i ν))
        rw [hQΔ]
        exact h1
      exact hφ.1 _ (rationalImage_le_parabolicQuotientSubgroup _ _ _
        (𝓕.isCompatible (𝓕.finsetIndex SQ)).levi (𝓕.isUnipotentRadical (𝓕.finsetIndex SQ)) h2) y
    refine integrable_and_integral_relativeTruncation_mul_eq_sum hG hi hν D hK₀ hρ
      (Ω := NormOneRationalQuotient F (𝓕.M (𝓕.finsetIndex SQ)))
      (LeftCosetSpace.discreteQuotientMeasure (rationalNormOneSubgroup F (𝓕.M (𝓕.finsetIndex SQ)))
        (isDiscrete_rationalNormOneSubgroup F (𝓕.M (𝓕.finsetIndex SQ))) μM)
      (fun q : NormOneRationalQuotient F (𝓕.M (𝓕.finsetIndex SQ)) =>
        map F (𝓕.M (𝓕.finsetIndex SQ)) G (𝓕.l (𝓕.finsetIndex SQ) ≫ 𝓕.p (𝓕.finsetIndex SQ))
        (q.out : normOneSubgroup F (𝓕.M (𝓕.finsetIndex SQ))) * g)
      (fun q : NormOneRationalQuotient F (𝓕.M (𝓕.finsetIndex SQ)) =>
        (starRingEnd ℂ) (ψ (map F (𝓕.M (𝓕.finsetIndex SQ)) G
        (𝓕.l (𝓕.finsetIndex SQ) ≫ 𝓕.p (𝓕.finsetIndex SQ))
        (q.out : normOneSubgroup F (𝓕.M (𝓕.finsetIndex SQ))) * g)))
      hSQ hφinv T₁ P hPX Tp

end Langlands.Global
