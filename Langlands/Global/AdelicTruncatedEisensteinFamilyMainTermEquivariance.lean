import Langlands.Global.AdelicRelativeEisensteinImaginaryContinuationStatement
import Langlands.Global.AdelicEisensteinCentralCovariance
import Langlands.Global.AdelicWavePacketRationalInvariance
import Langlands.Global.AdelicEisensteinContinuationReduction
import Langlands.Global.AdelicEisensteinFamilyLinearity
import Langlands.Global.AdelicNestedExponentRestriction

/-! # Split-component equivariance of induced forms and relative Eisenstein series

Lapid's factorization of the regularized integrals `I_Q` (2011, §7, p.324) applies to
automorphic forms on which the split component `A_Q` of `M_Q(𝔸)` acts by a character
`a ↦ a^x`. This module proves that action, with the explicit exponent, for the two kinds of
functions in the main part `M_Q` of the constant term of an Eisenstein series (Lapid, §6 (12),
p.322):

* the twist `ψ_μ = ψ · m_{P_S}^μ` of a form `ψ ∈ 𝒜²_{P_S}` transforms under `A_S` by
  `a ↦ a^{μ + ρ_S}`;
* a relative Eisenstein series `E^{Q}_{P_S}(ψ, μ) = ∑_{γ ∈ P_S(F) \ Q(F)} ψ_μ(γ g)`, `P_S ⊆ Q`,
  transforms under `A_Q` by `a ↦ a^{x}`, where `x` is the restriction of `μ + ρ_S` to `A_Q`
  (`StandardParabolicFamily.nestedExponentRestrict`), that is `x = μ_Q + ρ_Q`; this holds for the
  defining sum and, by meromorphic uniqueness, for every meromorphic continuation that agrees
  with the sum on an open set of parameters, at every point of its domain of holomorphy.

The equivariance `φ(a g) = a^x φ(g)` for `a` in the canonical subgroup `A_Q` of `M_Q(𝔸)` is the
same as the equivariance for the positive split component of `P_Q(𝔸)`, and as a polynomial orbit
of degree `0` with exponent `x`; the module records these translations.

* `isOpen_nonempty_preimage_regularParameter`: regular parameters are open and nonempty in
  every linear chart.
* `StandardParabolicFamily.map_levi_mem_positiveSplitComponent`,
  `StandardParabolicFamily.exists_canonical_preimage_of_positive`: the canonical subgroup of
  `M_J(𝔸)` and the positive split component of `P_J(𝔸)` correspond.
* `StandardParabolicFamily.positive_mul_of_splitCentre_mul`,
  `StandardParabolicFamily.splitCentre_mul_of_positive_mul`: the two forms of equivariance.
* `StandardParabolicFamily.hasPolynomialOrbit_zero_of_positive_mul`,
  `StandardParabolicFamily.positive_mul_of_hasPolynomialOrbit_zero`: equivariance as a
  polynomial orbit of degree `0`.
* `StandardParabolicFamily.parameterTwist_splitCentre_mul`: the twist of a split-equivariant form.
* `StandardParabolicFamily.NestedLeviParabolic.relativeEisensteinSeries_positive_mul`: the
  defining sum of a relative series.
* `StandardParabolicFamily.NestedLeviParabolic.relativeContinuation_splitCentre_mul`: a
  continuation of a relative series.
* `StandardParabolicFamily.NestedLeviParabolic.relativeImaginaryContinuation_splitCentre_mul`:
  the continuations of `RelativeEisensteinImaginaryContinuationStatement`;
  `relativeImaginaryContinuation_splitCentre_mul_of_eq` states it for an outer index given by
  an equal index. -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Global

open Langlands.GroupScheme AdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions
  Langlands.Analysis.Meromorphic

section Regular

variable {F : Type} [Field F]
  {G P M : GroupScheme (Spec (CommRingCat.of F))}
  {A : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]
  {p : P ⟶ G} {l : M ⟶ P} {a : A.toGrp ⟶ M} (r : ParabolicRootPresentation p l a)
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)

/-- Pulled back along a linear isomorphism `eqv` onto the parameter space of a parabolic root
presentation, the set of parameters whose image is `R`-regular is open and nonempty in every
linear chart. -/
theorem isOpen_nonempty_preimage_regularParameter (hG : IsConnectedReductive G) (R : ℝ)
    {X : Type} [AddCommGroup X] [Module ℂ X] (eqv : X ≃ₗ[ℂ] ComplexCharacterParameter F P)
    {n : ℕ} (e : (Fin n → ℂ) ≃ₗ[ℂ] X) :
    IsOpen (e ⁻¹' {x | r.IsRegularParameter hA hT R (eqv x)}) ∧
      (e ⁻¹' {x | r.IsRegularParameter hA hT R (eqv x)}).Nonempty := by
  refine ⟨isOpen_setOf_isRegularParameter r hA hT hG R (e.trans eqv), ?_⟩
  obtain ⟨lam, hlam⟩ := r.regularParameter_nonempty hA hT R
  refine ⟨(e.trans eqv).symm lam, ?_⟩
  change r.IsRegularParameter hA hT R ((e.trans eqv) ((e.trans eqv).symm lam))
  rw [LinearEquiv.apply_symm_apply]
  exact hlam

end Regular

namespace StandardParabolicFamily

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)

local notation "Fun" => AdelicGroupPoints F G → ℂ

attribute [local instance] isClosedImmersion_p

section SplitCentre

/-- The image in `P_J(𝔸)` of a point of the canonical subgroup `A_J` of `M_J(𝔸)` lies in the
positive split component of `P_J`. -/
theorem map_levi_mem_positiveSplitComponent (J : StandardIndex F G fam.i fam.ν)
    {a : AdelicGroupPoints F (fam.M J)}
    (ha : a ∈ RestrictionSplitCentre.canonicalSubgroup F (fam.M J)) :
    map F (fam.M J) (fam.P J) (fam.l J) a ∈ fam.positiveSplitComponent J := by
  rw [← RestrictionSplitCentre.imageSubgroup_eq_canonicalSubgroup
    (fam.isCompatible J).splitComponent] at ha
  obtain ⟨s, hs, rfl⟩ := ha
  refine ⟨s, hs, ?_⟩
  change map F (fam.A J).toGrp (fam.P J) (fam.a J ≫ fam.l J) s =
    map F (fam.M J) (fam.P J) (fam.l J) (map F (fam.A J).toGrp (fam.M J) (fam.a J) s)
  exact map_comp_apply_of_hom (fam.a J) s

/-- Every point of the positive split component of `P_J(𝔸)` is the image of a point of the
canonical subgroup `A_J` of `M_J(𝔸)`. -/
theorem exists_canonical_preimage_of_positive (J : StandardIndex F G fam.i fam.ν)
    {y : AdelicGroupPoints F (fam.P J)}
    (hy : y ∈ fam.positiveSplitComponent J) :
    ∃ a ∈ RestrictionSplitCentre.canonicalSubgroup F (fam.M J),
      map F (fam.M J) (fam.P J) (fam.l J) a = y := by
  obtain ⟨s, hs, hsy⟩ := hy
  refine ⟨map F (fam.A J).toGrp (fam.M J) (fam.a J) s, ?_, ?_⟩
  · rw [← RestrictionSplitCentre.imageSubgroup_eq_canonicalSubgroup
      (fam.isCompatible J).splitComponent]
    exact ⟨s, hs, rfl⟩
  · rw [← map_comp_apply_of_hom]
    exact hsy

/-- Equivariance under the canonical subgroup `A_J` of `M_J(𝔸)` gives equivariance under the
positive split component of `P_J(𝔸)`. -/
theorem positive_mul_of_splitCentre_mul (J : StandardIndex F G fam.i fam.ν)
    {x : ComplexCharacterParameter F (fam.P J)} {f : Fun}
    (hf : ∀ a ∈ RestrictionSplitCentre.canonicalSubgroup F (fam.M J), ∀ g : AdelicGroupPoints F G,
      f (map F (fam.P J) G (fam.p J) (map F (fam.M J) (fam.P J) (fam.l J) a) * g) =
        parameterPower F (fam.P J) x (map F (fam.M J) (fam.P J) (fam.l J) a) * f g) :
    ∀ y ∈ fam.positiveSplitComponent J, ∀ g : AdelicGroupPoints F G,
      f (map F (fam.P J) G (fam.p J) y * g) = parameterPower F (fam.P J) x y * f g := by
  intro y hy g
  obtain ⟨a, ha, rfl⟩ := fam.exists_canonical_preimage_of_positive J hy
  exact hf a ha g

/-- Equivariance under the positive split component of `P_J(𝔸)` gives equivariance under the
canonical subgroup `A_J` of `M_J(𝔸)`. -/
theorem splitCentre_mul_of_positive_mul (J : StandardIndex F G fam.i fam.ν)
    {x : ComplexCharacterParameter F (fam.P J)} {f : Fun}
    (hf : ∀ y ∈ fam.positiveSplitComponent J, ∀ g : AdelicGroupPoints F G,
      f (map F (fam.P J) G (fam.p J) y * g) = parameterPower F (fam.P J) x y * f g) :
    ∀ a ∈ RestrictionSplitCentre.canonicalSubgroup F (fam.M J), ∀ g : AdelicGroupPoints F G,
      f (map F (fam.P J) G (fam.p J) (map F (fam.M J) (fam.P J) (fam.l J) a) * g) =
        parameterPower F (fam.P J) x (map F (fam.M J) (fam.P J) (fam.l J) a) * f g :=
  fun _ ha g => hf _ (fam.map_levi_mem_positiveSplitComponent J ha) g

private theorem parameterPower_mul_neg {P : GroupScheme (Spec (CommRingCat.of F))}
    (x : ComplexCharacterParameter F P) (y : AdelicGroupPoints F P) :
    parameterPower F P x y * parameterPower F P (-x) y = 1 := by
  simp only [parameterPower, map_neg, LinearMap.neg_apply, ← Complex.exp_add, add_neg_cancel,
    Complex.exp_zero]

private theorem polynomialFunctions_zero_const {V : Type*} [AddCommGroup V] [Module ℝ V] :
    ∀ q ∈ polynomialFunctions V 0, ∀ v w : V, q v = q w := by
  intro q hq
  induction hq using Submodule.span_induction with
  | mem q' hq' =>
    obtain ⟨k, hk, ℓ, rfl⟩ := hq'
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    intro v w
    simp
  | zero => intro v w; rfl
  | add q₁ q₂ _ _ h₁ h₂ => intro v w; simp only [Pi.add_apply, h₁ v w, h₂ v w]
  | smul c q' _ h => intro v w; simp only [Pi.smul_apply, h v w]

/-- Equivariance with exponent `x` under the positive split component is a polynomial orbit of
degree `0` with exponent `x`. -/
theorem hasPolynomialOrbit_zero_of_positive_mul (J : StandardIndex F G fam.i fam.ν)
    {x : ComplexCharacterParameter F (fam.P J)}
    {f : Fun}
    (hf : ∀ y ∈ fam.positiveSplitComponent J, ∀ g : AdelicGroupPoints F G,
      f (map F (fam.P J) G (fam.p J) y * g) = parameterPower F (fam.P J) x y * f g) :
    fam.HasPolynomialOrbit J x 0 f := by
  intro g
  have h1 : (fun _ : RealCharacterDual F (fam.P J) => (1 : ℂ)) ∈
      polynomialFunctions (RealCharacterDual F (fam.P J)) 0 :=
    Submodule.subset_span ⟨0, le_rfl, Fin.elim0, by funext v; simp⟩
  refine ⟨f g • fun _ => (1 : ℂ), (polynomialFunctions _ 0).smul_mem (f g) h1, fun y hy => ?_⟩
  have hinv := parameterPower_mul_neg x y
  simp only [unnormalizedAction, Pi.smul_apply, smul_eq_mul, mul_one]
  rw [hf y hy g]
  linear_combination (f g) * hinv

/-- A polynomial orbit of degree `0` with exponent `x` is equivariance with exponent `x` under the
positive split component. -/
theorem positive_mul_of_hasPolynomialOrbit_zero (J : StandardIndex F G fam.i fam.ν)
    {x : ComplexCharacterParameter F (fam.P J)}
    {f : Fun} (hf : fam.HasPolynomialOrbit J x 0 f) :
    ∀ y ∈ fam.positiveSplitComponent J, ∀ g : AdelicGroupPoints F G,
      f (map F (fam.P J) G (fam.p J) y * g) = parameterPower F (fam.P J) x y * f g := by
  intro y hy g
  obtain ⟨q, hq, hqx⟩ := hf g
  have hconst : ∀ v w, q v = q w := polynomialFunctions_zero_const q hq
  have h1 := hqx 1 (one_mem _)
  have hy' := hqx y hy
  have hpow1 : parameterPower F (fam.P J) (-x) 1 = 1 := by
    simp [parameterPower]
  simp only [unnormalizedAction, map_one, one_mul, hpow1, mul_one] at h1 hy'
  rw [hconst (characterLog F (fam.P J) y) (characterLog F (fam.P J) 1), ← h1] at hy'
  have hinv := parameterPower_mul_neg x y
  linear_combination (parameterPower F (fam.P J) x y) * hy' -
    (f (map F (fam.P J) G (fam.p J) y * g)) * hinv

/-- **The twist of a split-equivariant form.** If `ψ(a g) = a^{ρ_J} ψ(g)` for `a` in the
canonical subgroup `A_J` of `M_J(𝔸)` (`IsSplitComponentEquivariant`), then the twist
`ψ_μ(g) = ψ(g) m_{P_J}(g)^μ` satisfies `ψ_μ(a g) = a^{μ + ρ_J} ψ_μ(g)`. -/
theorem parameterTwist_splitCentre_mul (J : StandardIndex F G fam.i fam.ν)
    {K : Subgroup (AdelicGroupPoints F G)}
    (hK : IsIwasawaCompact (fam.p J) K) {ψ : Fun}
    (hψ : IsSplitComponentEquivariant (fam.p J) (fam.l J) ψ)
    (mu : ComplexCharacterParameter F (fam.P J)) :
    ∀ a ∈ RestrictionSplitCentre.canonicalSubgroup F (fam.M J), ∀ g : AdelicGroupPoints F G,
      hK.parameterTwist ψ mu (map F (fam.P J) G (fam.p J) (map F (fam.M J) (fam.P J) (fam.l J) a) * g) =
        parameterPower F (fam.P J) (mu + halfModulusParameter F (fam.P J))
          (map F (fam.M J) (fam.P J) (fam.l J) a) * hK.parameterTwist ψ mu g := by
  intro a ha g
  simp only [IsIwasawaCompact.parameterTwist]
  rw [hψ a ha g, hK.heightPower_map_mul]
  simp only [parameterPower, map_add, LinearMap.add_apply, Complex.exp_add]
  ring

end SplitCentre

namespace NestedLeviParabolic

variable {fam} {L J : StandardIndex F G fam.i fam.ν} (t : NestedLeviParabolic fam L J)

/-- **The defining sum of a relative series.** Let `P_L ⊆ P_J` and let `f` be left invariant
under `U_L(𝔸) M_L(F)` with `f(y g) = y^x f(g)` for `y` in the positive split component of
`P_L(𝔸)`. Then the relative sum `∑_{γ ∈ P_L(F) \ P_J(F)} f(γ g)` satisfies the same equation for
`y` in the positive split component of `P_J(𝔸)`, with the exponent `x` restricted to the split
component of `P_J` (`nestedExponentRestrict`). No summability is needed: for a nonsummable
sum both sides are `0`. -/
theorem relativeEisensteinSeries_positive_mul (hLJ : L ≤ J) {f : Fun}
    (hf : IsLeftInvariantUnder F G
      (parabolicQuotientSubgroup F (fam.p L) (fam.iU L) (fam.l L)) f)
    {x : ComplexCharacterParameter F (fam.P L)}
    (hx : ∀ y ∈ fam.positiveSplitComponent L, ∀ g : AdelicGroupPoints F G,
      f (map F (fam.P L) G (fam.p L) y * g) = parameterPower F (fam.P L) x y * f g) :
    ∀ y ∈ fam.positiveSplitComponent J, ∀ g : AdelicGroupPoints F G,
      t.relativeEisensteinSeries f (map F (fam.P J) G (fam.p J) y * g) =
        parameterPower F (fam.P J) (fam.nestedExponentRestrict hLJ x) y *
          t.relativeEisensteinSeries f g := by
  intro y hy g
  have hJ := fam.positive_mul_of_hasPolynomialOrbit_zero J
    (fam.nestedPolynomialOrbitRestriction L J hLJ x 0 f
      (fam.hasPolynomialOrbit_zero_of_positive_mul L hx))
  have hact : fam.unnormalizedAction J y f = fun g' =>
      parameterPower F (fam.P J) (fam.nestedExponentRestrict hLJ x) y * f g' := by
    funext g'
    exact hJ y hy g'
  have h := congrFun (t.relativeEisensteinSeries_unnormalizedAction hLJ hf ⟨y, hy⟩).1 g
  change t.relativeEisensteinSeries (fam.unnormalizedAction J y f) g =
    t.relativeEisensteinSeries f (map F (fam.P J) G (fam.p J) y * g) at h
  rw [← h, hact]
  exact tsum_mul_left

/-- **A continuation of a relative series.** Let `P_L ⊆ P_J`, let `ψ` be left invariant under
`U_L(𝔸) M_L(F)` and split-equivariant (`ψ(a g) = a^{ρ_L} ψ(g)` for `a ∈ A_L`), and let `E` be
meromorphic in `μ ∈ X^*(P_L) ⊗ ℂ` with domain of holomorphy `D`, equal to the relative series of
the twists `ψ_μ` on a set `O` of parameters that is open and nonempty in every linear chart.
Then at every `μ ∈ D`, `E(μ)(a g) = a^{x} E(μ)(g)` for `a` in the canonical subgroup `A_J` of
`M_J(𝔸)`, with `x = μ_J + ρ_J` the restriction of `μ` to `A_J` (`nestedExponentRestrict`) plus
the half-modulus parameter of `P_J`. -/
theorem relativeContinuation_splitCentre_mul (hLJ : L ≤ J)
    {K : Subgroup (AdelicGroupPoints F G)} (hKL : IsIwasawaCompact (fam.p L) K) {ψ : Fun}
    (hψ : IsLeftInvariantUnder F G
      (parabolicQuotientSubgroup F (fam.p L) (fam.iU L) (fam.l L)) ψ)
    (hψa : IsSplitComponentEquivariant (fam.p L) (fam.l L) ψ)
    {E : ComplexCharacterParameter F (fam.P L) → Fun}
    {D : Set (ComplexCharacterParameter F (fam.P L))}
    (hE : ∀ g, IsMeromorphicInCoordinatesOn (fun mu => E mu g) D)
    (O : Set (ComplexCharacterParameter F (fam.P L)))
    (hO : ∀ {n : ℕ} (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F (fam.P L)),
      IsOpen (e ⁻¹' O) ∧ (e ⁻¹' O).Nonempty)
    (hreg : ∀ mu ∈ O, E mu = t.relativeEisensteinSeries (hKL.parameterTwist ψ mu))
    {mu : ComplexCharacterParameter F (fam.P L)} (hmu : mu ∈ D) :
    ∀ a ∈ RestrictionSplitCentre.canonicalSubgroup F (fam.M J), ∀ g : AdelicGroupPoints F G,
      E mu (map F (fam.P J) G (fam.p J) (map F (fam.M J) (fam.P J) (fam.l J) a) * g) =
        parameterPower F (fam.P J)
          (fam.nestedExponentRestrict hLJ mu + halfModulusParameter F (fam.P J))
          (map F (fam.M J) (fam.P J) (fam.l J) a) * E mu g := by
  intro a ha g
  let y := map F (fam.M J) (fam.P J) (fam.l J) a
  have hy : y ∈ fam.positiveSplitComponent J := fam.map_levi_mem_positiveSplitComponent J ha
  let : FiniteDimensional ℂ (ComplexCharacterParameter F (fam.P L)) := (hE g).1
  have hfac : IsMeromorphicInCoordinatesOn (fun mu : ComplexCharacterParameter F (fam.P L) =>
      parameterPower F (fam.P J)
        (fam.nestedExponentRestrict hLJ mu + halfModulusParameter F (fam.P J)) y) Set.univ :=
    isMeromorphicInCoordinatesOn_univ fun n e =>
      differentiable_parameterPower_affine ((fam.nestedExponentRestrict hLJ).comp e.toLinearMap)
        (halfModulusParameter F (fam.P J)) y
  have hrhs := hfac.mul (hE g)
  let e₀ := (Module.finBasis ℂ (ComplexCharacterParameter F (fam.P L))).equivFun.symm
  obtain ⟨hOo, hOne⟩ := hO e₀
  have heq := (hE (map F (fam.P J) G (fam.p J) y * g)).eqOn_of_eqOn_open hrhs e₀ hOo hOne
    (fun s hs => ?_) ⟨hmu, Set.mem_univ _, hmu⟩
  · simpa only [Pi.mul_apply] using heq
  · have hs' : e₀ s ∈ O := hs.1
    change E (e₀ s) (map F (fam.P J) G (fam.p J) y * g) =
      parameterPower F (fam.P J)
        (fam.nestedExponentRestrict hLJ (e₀ s) + halfModulusParameter F (fam.P J)) y *
          E (e₀ s) g
    rw [hreg _ hs']
    have hrel := t.relativeEisensteinSeries_positive_mul hLJ
      (fam.isLeftInvariantUnder_parameterTwist L hKL hψ (e₀ s))
      (fam.positive_mul_of_splitCentre_mul L (fam.parameterTwist_splitCentre_mul L hKL hψa (e₀ s)))
      y hy g
    rw [hrel, map_add, fam.nestedExponentRestrict_halfModulusParameter hLJ]

section Imaginary

attribute [local instance] relativeImaginaryIsAffineHomLevi relativeImaginaryMonoSplit
  relativeImaginaryFintypeWeyl relativeImaginaryMonoRoot

private local instance equivarianceLeviFiniteType (J : StandardIndex F G fam.i fam.ν) :
    LocallyOfFiniteType (fam.M J).X.hom :=
  fam.finiteTypeM J

/-- **The continuations of `RelativeEisensteinImaginaryContinuationStatement`.** Let `P_L ⊆ P_J`,
let `ψ` be left invariant under `U_L(𝔸) M_L(F)` and split-equivariant, and let `E` be meromorphic
in `μ ∈ X^*(P_L) ⊗ ℂ` with domain of holomorphy `D`, equal to the relative series of the twists
`ψ_μ` whenever the parameter of the intrinsic parabolic `P_L ∩ M_J` of `M_J` corresponding to
`μ` is `R`-regular for the intrinsic root presentation. Then at every `μ ∈ D`,
`E(μ)(a g) = a^{μ_J + ρ_J} E(μ)(g)` for `a` in the canonical subgroup `A_J` of `M_J(𝔸)`. -/
theorem relativeImaginaryContinuation_splitCentre_mul (hLJ : L ≤ J)
    {K : Subgroup (AdelicGroupPoints F G)} (hKL : IsIwasawaCompact (fam.p L) K) {ψ : Fun}
    (hψ : IsLeftInvariantUnder F G
      (parabolicQuotientSubgroup F (fam.p L) (fam.iU L) (fam.l L)) ψ)
    (hψa : IsSplitComponentEquivariant (fam.p L) (fam.l L) ψ)
    {E : ComplexCharacterParameter F (fam.P L) → Fun}
    {D : Set (ComplexCharacterParameter F (fam.P L))}
    (hE : ∀ g, IsMeromorphicInCoordinatesOn (fun mu => E mu g) D) (R : ℝ)
    (hreg : ∀ mu : ComplexCharacterParameter F (fam.P L),
      (⟨⟨(fam.intrinsicStandardFamily J).T, (fam.intrinsicStandardFamily J).i,
          (fam.intrinsicStandardFamily J).ν, (fam.intrinsicStandardIndex J L hLJ).val,
          (fam.intrinsicStandardFamily J).f (fam.intrinsicStandardIndex J L hLJ)⟩,
        (fam.intrinsicStandardFamily J).isCompatible (fam.intrinsicStandardIndex J L hLJ)⟩ :
        ParabolicRootPresentation
          ((fam.intrinsicStandardFamily J).p (fam.intrinsicStandardIndex J L hLJ))
          ((fam.intrinsicStandardFamily J).l (fam.intrinsicStandardIndex J L hLJ))
          ((fam.intrinsicStandardFamily J).a (fam.intrinsicStandardIndex J L hLJ))).IsRegularParameter
        ((fam.intrinsicStandardFamily J).isCompatible
          (fam.intrinsicStandardIndex J L hLJ)).splitComponent.1.isSplitSubtorus.1
        fam.maximalSplit.isSplitSubtorus.1 R (fam.intrinsicNestedParameterEquiv hLJ mu) →
      E mu = t.relativeEisensteinSeries (hKL.parameterTwist ψ mu))
    {mu : ComplexCharacterParameter F (fam.P L)} (hmu : mu ∈ D) :
    ∀ a ∈ RestrictionSplitCentre.canonicalSubgroup F (fam.M J), ∀ g : AdelicGroupPoints F G,
      E mu (map F (fam.P J) G (fam.p J) (map F (fam.M J) (fam.P J) (fam.l J) a) * g) =
        parameterPower F (fam.P J)
          (fam.nestedExponentRestrict hLJ mu + halfModulusParameter F (fam.P J))
          (map F (fam.M J) (fam.P J) (fam.l J) a) * E mu g :=
  t.relativeContinuation_splitCentre_mul hLJ hKL hψ hψa hE _
    (fun e => isOpen_nonempty_preimage_regularParameter
      (⟨⟨(fam.intrinsicStandardFamily J).T, (fam.intrinsicStandardFamily J).i,
          (fam.intrinsicStandardFamily J).ν, (fam.intrinsicStandardIndex J L hLJ).val,
          (fam.intrinsicStandardFamily J).f (fam.intrinsicStandardIndex J L hLJ)⟩,
        (fam.intrinsicStandardFamily J).isCompatible (fam.intrinsicStandardIndex J L hLJ)⟩ :
        ParabolicRootPresentation
          ((fam.intrinsicStandardFamily J).p (fam.intrinsicStandardIndex J L hLJ))
          ((fam.intrinsicStandardFamily J).l (fam.intrinsicStandardIndex J L hLJ))
          ((fam.intrinsicStandardFamily J).a (fam.intrinsicStandardIndex J L hLJ)))
      ((fam.intrinsicStandardFamily J).isCompatible
          (fam.intrinsicStandardIndex J L hLJ)).splitComponent.1.isSplitSubtorus.1
      fam.maximalSplit.isSplitSubtorus.1
      (fam.intrinsicStandardFamily J).connectedReductive R
      (fam.intrinsicNestedParameterEquiv hLJ) e)
    hreg hmu

/-- `relativeImaginaryContinuation_splitCentre_mul` for an outer index `J'` equal to `J`: the
equivariance holds for the split component of `P_{J'}`, with exponent `μ_{J'} + ρ_{J'}`. -/
theorem relativeImaginaryContinuation_splitCentre_mul_of_eq (hLJ : L ≤ J)
    {J' : StandardIndex F G fam.i fam.ν} (hJJ' : J = J') (hLJ' : L ≤ J')
    {K : Subgroup (AdelicGroupPoints F G)} (hKL : IsIwasawaCompact (fam.p L) K) {ψ : Fun}
    (hψ : IsLeftInvariantUnder F G
      (parabolicQuotientSubgroup F (fam.p L) (fam.iU L) (fam.l L)) ψ)
    (hψa : IsSplitComponentEquivariant (fam.p L) (fam.l L) ψ)
    {E : ComplexCharacterParameter F (fam.P L) → Fun}
    {D : Set (ComplexCharacterParameter F (fam.P L))}
    (hE : ∀ g, IsMeromorphicInCoordinatesOn (fun mu => E mu g) D) (R : ℝ)
    (hreg : ∀ mu : ComplexCharacterParameter F (fam.P L),
      (⟨⟨(fam.intrinsicStandardFamily J).T, (fam.intrinsicStandardFamily J).i,
          (fam.intrinsicStandardFamily J).ν, (fam.intrinsicStandardIndex J L hLJ).val,
          (fam.intrinsicStandardFamily J).f (fam.intrinsicStandardIndex J L hLJ)⟩,
        (fam.intrinsicStandardFamily J).isCompatible (fam.intrinsicStandardIndex J L hLJ)⟩ :
        ParabolicRootPresentation
          ((fam.intrinsicStandardFamily J).p (fam.intrinsicStandardIndex J L hLJ))
          ((fam.intrinsicStandardFamily J).l (fam.intrinsicStandardIndex J L hLJ))
          ((fam.intrinsicStandardFamily J).a (fam.intrinsicStandardIndex J L hLJ))).IsRegularParameter
        ((fam.intrinsicStandardFamily J).isCompatible
          (fam.intrinsicStandardIndex J L hLJ)).splitComponent.1.isSplitSubtorus.1
        fam.maximalSplit.isSplitSubtorus.1 R (fam.intrinsicNestedParameterEquiv hLJ mu) →
      E mu = t.relativeEisensteinSeries (hKL.parameterTwist ψ mu))
    {mu : ComplexCharacterParameter F (fam.P L)} (hmu : mu ∈ D) :
    ∀ a ∈ RestrictionSplitCentre.canonicalSubgroup F (fam.M J'), ∀ g : AdelicGroupPoints F G,
      E mu (map F (fam.P J') G (fam.p J') (map F (fam.M J') (fam.P J') (fam.l J') a) * g) =
        parameterPower F (fam.P J')
          (fam.nestedExponentRestrict hLJ' mu + halfModulusParameter F (fam.P J'))
          (map F (fam.M J') (fam.P J') (fam.l J') a) * E mu g := by
  subst hJJ'
  exact t.relativeImaginaryContinuation_splitCentre_mul hLJ hKL hψ hψa hE R hreg hmu

end Imaginary

end NestedLeviParabolic

end StandardParabolicFamily

end Langlands.Global
