import Langlands.Global.AdelicRegularizedTruncatedInnerProduct
import Langlands.Analysis.Meromorphic.TwistedIntegralContinuation
import Langlands.Global.ArthurTruncationRelativeFiniteness
import Langlands.Global.ArthurRelativeTruncationFiniteSum

/-! # Holomorphy and continuation values of the regularized inner product `I_P`

The `ω`-twisted integral `I_P(φ, ψ, τ̂_P, T, ω)` (`twistedTruncatedInnerProduct`) is a finite sum
of integrals of the form `∫ f(q) e^{ω(H(q))} dq` with `H(q) = H_Q(q) ∈ 𝔞_0`. The abstract module
`Langlands.Analysis.Meromorphic.TwistedIntegralContinuation` shows that such a sum is holomorphic
on the interior of its (convex) region of absolute convergence, and derives the uniqueness,
openness, holomorphy and gluing properties of its continuation values. This module checks the
hypotheses of that module for `I_P`:

* `levelProjection_height_rational_mul`: `H_Q(γ x) = H_Q(x)` for `γ ∈ Q(F)`, so that
  `q ↦ ℓ(H_Q(q))` is well defined and measurable on `Q(F) \ G(𝔸)¹`;
* `isConvexHolomorphicOn_twistedTruncatedInnerProduct`: the absolute convergence set is convex in
  linear coordinates, and `I_P` is holomorphic on its interior;
* `hasRegularizedTruncatedInnerProduct_iff`: the values of Lapid's regularization are the
  continuation values of the abstract module;

and then proves the clauses of `RegularizedTruncatedInnerProductBasicStatement` as separate
theorems. They give uniqueness of the value (`regularizedTruncatedInnerProduct_eq`), openness of
the set of points with a value, and holomorphy of the regularized value there. Given a continuation
value somewhere, they give the value of the convergent integral wherever it converges on an open
set (`hasRegularizedTruncatedInnerProduct_of_convergent`). For finite families with a value for
each pair at the chosen parameter and a common open convergence region, they give sesquilinearity
(`hasRegularizedTruncatedInnerProduct_linearCombination`).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

namespace Langlands.Global.ArthurTruncation

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace AdelicGroupPoints
  ArthurParabolicSpaces Langlands.Analysis.Meromorphic

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "Roots" => characterLattice T
local notation "Δ" => simpleRelativeRoots i ν
local notation "Points" => AdelicGroupPoints F G
local notation "Pᵣ[" J "]" => parabolicRationalSubgroup F (Standard.parabolicHom i ν J)
local notation "H₀" => height hi hK hρ
local notation "Proj[" J "]" => ArthurRelative.levelProjection hG hi ν D J

section Height

omit [LocallyOfFiniteType G.X.hom] in
include hν in
/-- The projection `H_J(x)` of the height to `𝔞_J` is left invariant under the rational points
`P_J(F)` of the standard parabolic subgroup `P_J`: `H_0(a x) − H_0(x)` lies in the coroot span of
`J`, which the projection to `𝔞_J` kills. -/
theorem levelProjection_height_rational_mul {J : Set Roots} (hJ : J ⊆ Δ)
    (a : rationalSubgroup F G) (ha : a ∈ Pᵣ[J]) (x : Points) :
    Proj[J] (H₀ ((a : Points) * x)) = Proj[J] (H₀ x) := by
  have hv := height_sub_mem_parabolicCorootSpan hG hi hν D hK hρ hJ a ha x
  have hp : Proj[J] (H₀ ((a : Points) * x) - H₀ x) = 0 := by
    rw [← ArthurRelative.levelProjection_eq_projectionOnto hG hi hν D hJ,
      Submodule.projectionOnto_apply_of_mem_right _ hv]
    rfl
  rwa [map_sub, sub_eq_zero] at hp

omit [LocallyOfFiniteType G.X.hom] in
include hν in
/-- `H_J` is left invariant under the rational points `P_J(F) ∩ G(𝔸)¹` inside `G(𝔸)¹`. -/
theorem levelProjection_height_parabolicNormOne_mul {J : Set Roots} (hJ : J ⊆ Δ)
    (a : parabolicNormOneSubgroup i ν J) (x : normOneSubgroup F G) :
    Proj[J] (H₀ (((a : normOneSubgroup F G) * x : normOneSubgroup F G) : Points)) =
      Proj[J] (H₀ (x : Points)) := by
  obtain ⟨w, hw, hwγ⟩ := Subgroup.mem_map.mp a.2.2
  have h := levelProjection_height_rational_mul hG hi hν D hK hρ hJ w hw (x : Points)
  have hwa : (w : Points) = ((a : normOneSubgroup F G) : Points) := hwγ
  rw [Subgroup.coe_mul, ← hwa]
  exact h

omit [LocallyOfFiniteType G.X.hom] [Mono i.hom.hom.left] in
/-- Real linear forms of the height are continuous on `G(𝔸)`. -/
theorem continuous_realLinearMap_height (f : V T →ₗ[ℝ] ℝ) :
    Continuous (fun x : Points => f (H₀ x)) := by
  have hcm (m : RealCharacterParameter F (Standard.parabolicScheme i ν ∅)) :
      Continuous (realParameterPairing F _ m) := by
    induction m using TensorProduct.inductionOn with
    | tmul t χ =>
      exact (continuous_const.mul (continuous_dualEval F _ χ)).congr fun x =>
        (realParameterPairing_tmul F _ t χ x).symm
    | add x y hx hy => exact (hx.add hy).congr fun _ => by simp
  obtain ⟨v, hv⟩ := (isPerfPair_of_isSplitTorus hi.isSplitSubtorus.1).bijective_left.surjective f
  obtain ⟨m, hm⟩ := hρ.surjective v
  rw [← hv, ← hm]
  exact ((hcm m).comp hK.continuous_height).congr fun x =>
    (pair_toA0 hi.isSplitSubtorus.1 hρ (hK.height x) m).symm

omit [LocallyOfFiniteType G.X.hom] [Mono i.hom.hom.left] in
/-- Complex-valued real linear forms of the height are continuous on `G(𝔸)`. -/
theorem continuous_complexLinearMap_height (ℓ : V T →ₗ[ℝ] ℂ) :
    Continuous (fun x : Points => ℓ (H₀ x)) := by
  have hre := continuous_realLinearMap_height hi hK hρ (Complex.reLm.comp ℓ)
  have him := continuous_realLinearMap_height hi hK hρ (Complex.imLm.comp ℓ)
  have h : (fun x : Points => ℓ (H₀ x)) = fun x =>
      ((Complex.reLm.comp ℓ (H₀ x) : ℝ) : ℂ) + ((Complex.imLm.comp ℓ (H₀ x) : ℝ) : ℂ) * Complex.I := by
    funext x
    simp [Complex.re_add_im]
  rw [h]
  exact (Complex.continuous_ofReal.comp hre).add
    ((Complex.continuous_ofReal.comp him).mul continuous_const)

omit [LocallyOfFiniteType G.X.hom] in
include hν in
/-- For every complex-valued real linear form `ℓ`, the function `q ↦ ℓ(H_J(q))` on
`P_J(F) \ G(𝔸)¹`, evaluated through the chosen representative `q.out`, is measurable: it is the
descent of the continuous `P_J(F)`-invariant function `x ↦ ℓ(H_J(x))`. -/
theorem measurable_levelProjection_height_out {J : Set Roots} (hJ : J ⊆ Δ)
    (ℓ : V T →ₗ[ℝ] ℂ) :
    Measurable (fun q : LeftCosetSpace (parabolicNormOneSubgroup i ν J) =>
      ℓ (Proj[J] (H₀ ((q.out : normOneSubgroup F G) : Points)))) := by
  let g : normOneSubgroup F G → ℂ := fun x => ℓ (Proj[J] (H₀ (x : Points)))
  have hg : Continuous g :=
    (continuous_complexLinearMap_height hi hK hρ (ℓ.comp Proj[J])).comp continuous_subtype_val
  have hinv : ∀ (a : parabolicNormOneSubgroup i ν J) (x : normOneSubgroup F G),
      g ((a : normOneSubgroup F G) * x) = g x := fun a x => by
    simp only [g]
    rw [levelProjection_height_parabolicNormOne_mul hG hi hν D hK hρ hJ a x]
  have heq : (fun q : LeftCosetSpace (parabolicNormOneSubgroup i ν J) => g q.out) =
      LeftCosetSpace.lift _ g hinv := by
    funext q
    conv_rhs => rw [← Quotient.out_eq q]
    rfl
  change Measurable (fun q : LeftCosetSpace (parabolicNormOneSubgroup i ν J) => g q.out)
  rw [heq]
  exact measurable_from_quotient.mpr hg.measurable

end Height

section Continuation

/-- The integrand of the `Q`-term of `I_P` is the integrand at `ω = 0` times `e^{ω(H_Q)}`. -/
theorem twistedPairingIntegrand_eq_mul_cexp (SQ SP : Finset Roots) (Tp : V T)
    (ω : V T →ₗ[ℝ] ℂ) (φ ψ : Points → ℂ) (x : Points) :
    twistedPairingIntegrand hG hi D hK hρ SQ SP Tp ω φ ψ x =
      twistedPairingIntegrand hG hi D hK hρ SQ SP Tp 0 φ ψ x *
        Complex.exp (ω (Proj[(SQ : Set Roots)] (H₀ x))) := by
  simp only [twistedPairingIntegrand, LinearMap.zero_apply, Complex.exp_zero]
  ring

include hν in
/-- **`I_P` is holomorphic on the interior of its absolute convergence set.** The set
`{ω | IsTwistedTruncatedInnerProductConvergent …}` is convex in linear coordinates and
`ω ↦ I_P(φ, ψ, τ̂_P, T, ω)` is holomorphic on its interior. -/
theorem isConvexHolomorphicOn_twistedTruncatedInnerProduct
    (μ₁ : Measure (normOneSubgroup F G)) {SP : Finset Roots} (hSP : SP ⊆ simpleFinset ν hG hi)
    (Tp : V T) (φ ψ : Points → ℂ) :
    IsConvexHolomorphicOn (fun ω => twistedTruncatedInnerProduct hG hi D hK hρ μ₁ SP Tp φ ψ ω)
      {ω | IsTwistedTruncatedInnerProductConvergent hG hi D hK hρ μ₁ SP Tp φ ψ ω} := by
  have hH : ∀ SQ ∈ SP.powerset, ∀ ℓ : V T →ₗ[ℝ] ℂ,
      AEStronglyMeasurable
        (fun q : LeftCosetSpace (parabolicNormOneSubgroup i ν (SQ : Set Roots)) =>
          ℓ (Proj[(SQ : Set Roots)] (H₀ ((q.out : normOneSubgroup F G) : Points))))
        (parabolicNormOneQuotientMeasure i ν (SQ : Set Roots) μ₁) := fun SQ hSQ ℓ =>
    (measurable_levelProjection_height_out hG hi hν D hK hρ
      (fun _ h => (mem_simpleFinset hG hi).mp (hSP (Finset.mem_powerset.mp hSQ h))) ℓ
      ).aestronglyMeasurable
  have h := isConvexHolomorphicOn_sum_integral_mul_cexp
    (β := fun SQ : Finset Roots => LeftCosetSpace (parabolicNormOneSubgroup i ν (SQ : Set Roots)))
    (fun SQ => parabolicNormOneQuotientMeasure i ν (SQ : Set Roots) μ₁) SP.powerset
    (fun SQ q => twistedPairingIntegrand hG hi D hK hρ SQ SP Tp 0 φ ψ
      ((q.out : normOneSubgroup F G) : Points))
    (fun SQ q => Proj[(SQ : Set Roots)] (H₀ ((q.out : normOneSubgroup F G) : Points))) hH
  have hC : {ω | IsTwistedTruncatedInnerProductConvergent hG hi D hK hρ μ₁ SP Tp φ ψ ω} =
      {ω : V T →ₗ[ℝ] ℂ | ∀ SQ ∈ SP.powerset,
        Integrable (fun q : LeftCosetSpace (parabolicNormOneSubgroup i ν (SQ : Set Roots)) =>
          twistedPairingIntegrand hG hi D hK hρ SQ SP Tp 0 φ ψ
              ((q.out : normOneSubgroup F G) : Points) *
            Complex.exp (ω (Proj[(SQ : Set Roots)] (H₀ ((q.out : normOneSubgroup F G) : Points)))))
          (parabolicNormOneQuotientMeasure i ν (SQ : Set Roots) μ₁)} := by
    ext ω
    simp only [mem_ofPred_eq, IsTwistedTruncatedInnerProductConvergent,
      twistedPairingIntegrand_eq_mul_cexp hG hi D hK hρ (ω := ω)]
  rw [hC]
  refine h.congr fun ω _ => ?_
  simp only [twistedTruncatedInnerProduct, twistedPairingIntegrand_eq_mul_cexp hG hi D hK hρ (ω := ω)]

/-- The values of Lapid's regularization of `I_P` are the continuation values, in the sense of
`HasContinuationValue`, of `ω ↦ I_P(φ, ψ, τ̂_P, T, ω)` from its region of absolute convergence. -/
theorem hasRegularizedTruncatedInnerProduct_iff (μ₁ : Measure (normOneSubgroup F G))
    (SP : Finset Roots) (Tp : V T) (φ ψ : Points → ℂ) (ω₀ : V T →ₗ[ℝ] ℂ) (v : ℂ) :
    HasRegularizedTruncatedInnerProduct hG hi D hK hρ μ₁ SP Tp φ ψ ω₀ v ↔
      HasContinuationValue (fun ω => twistedTruncatedInnerProduct hG hi D hK hρ μ₁ SP Tp φ ψ ω)
        {ω | IsTwistedTruncatedInnerProductConvergent hG hi D hK hρ μ₁ SP Tp φ ψ ω} ω₀ v :=
  Iff.rfl

include hν in
/-- **Clause 1: uniqueness.** Every value of the continuation of `I_P` at `ω₀` is the regularized
value `regularizedTruncatedInnerProduct` at `ω₀`. -/
theorem regularizedTruncatedInnerProduct_eq (μ₁ : Measure (normOneSubgroup F G))
    {SP : Finset Roots} (hSP : SP ⊆ simpleFinset ν hG hi) (Tp : V T) (φ ψ : Points → ℂ)
    {ω₀ : V T →ₗ[ℝ] ℂ} {v : ℂ}
    (h : HasRegularizedTruncatedInnerProduct hG hi D hK hρ μ₁ SP Tp φ ψ ω₀ v) :
    regularizedTruncatedInnerProduct hG hi D hK hρ μ₁ SP Tp φ ψ ω₀ = v := by
  unfold regularizedTruncatedInnerProduct
  exact choose_eq_of_hasContinuationValue
    (isConvexHolomorphicOn_twistedTruncatedInnerProduct hG hi hν D hK hρ μ₁ hSP Tp φ ψ)
    (P := fun ω v => HasRegularizedTruncatedInnerProduct hG hi D hK hρ μ₁ SP Tp φ ψ ω v)
    (hasRegularizedTruncatedInnerProduct_iff hG hi D hK hρ μ₁ SP Tp φ ψ) h

/-- **Clause 2, openness.** The set of points at which the continuation of `I_P` has a value is
open in linear coordinates. -/
theorem isOpen_preimage_setOf_hasRegularizedTruncatedInnerProduct
    (μ₁ : Measure (normOneSubgroup F G)) (SP : Finset Roots) (Tp : V T) (φ ψ : Points → ℂ)
    (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] (V T →ₗ[ℝ] ℂ)) :
    IsOpen (e ⁻¹' {ω₀ | ∃ v, HasRegularizedTruncatedInnerProduct hG hi D hK hρ μ₁ SP Tp φ ψ ω₀ v}) :=
  isOpen_preimage_setOf_hasContinuationValue _ _ n e

include hν in
/-- **Clause 2, holomorphy.** The regularized value of `I_P` is holomorphic in linear coordinates
on the set of points at which the continuation has a value. -/
theorem isHolomorphicInCoordinatesOn_regularizedTruncatedInnerProduct
    (μ₁ : Measure (normOneSubgroup F G)) {SP : Finset Roots} (hSP : SP ⊆ simpleFinset ν hG hi)
    (Tp : V T) (φ ψ : Points → ℂ) :
    IsHolomorphicInCoordinatesOn
      (fun ω => regularizedTruncatedInnerProduct hG hi D hK hρ μ₁ SP Tp φ ψ ω)
      {ω₀ | ∃ v, HasRegularizedTruncatedInnerProduct hG hi D hK hρ μ₁ SP Tp φ ψ ω₀ v} := by
  have : Module.Finite ℝ (V T) := hi.isSplitSubtorus.1.finite_realCocharacterSpace
  have : FiniteDimensional ℂ (V T →ₗ[ℝ] ℂ) := Module.Finite.of_restrictScalars_finite ℝ ℂ _
  exact isHolomorphicInCoordinatesOn_of_hasContinuationValue
    (J := fun ω => twistedTruncatedInnerProduct hG hi D hK hρ μ₁ SP Tp φ ψ ω)
    (C := {ω | IsTwistedTruncatedInnerProductConvergent hG hi D hK hρ μ₁ SP Tp φ ψ ω})
    fun _ _ h => regularizedTruncatedInnerProduct_eq hG hi hν D hK hρ μ₁ hSP Tp φ ψ h

include hν in
/-- **Clause 3: the value of the convergent integral.** If the continuation of `I_P` has a value
at some point and the integrals converge absolutely on a set `W ∋ ω₀` open in linear coordinates,
then `I_P(φ, ψ, τ̂_P, T, ω₀)` is a value of the continuation at `ω₀`. -/
theorem hasRegularizedTruncatedInnerProduct_of_convergent (μ₁ : Measure (normOneSubgroup F G))
    {SP : Finset Roots} (hSP : SP ⊆ simpleFinset ν hG hi) (Tp : V T) (φ ψ : Points → ℂ)
    (h₁ : ∃ (ω₁ : V T →ₗ[ℝ] ℂ) (v₁ : ℂ),
      HasRegularizedTruncatedInnerProduct hG hi D hK hρ μ₁ SP Tp φ ψ ω₁ v₁)
    {W : Set (V T →ₗ[ℝ] ℂ)}
    (hWo : ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] (V T →ₗ[ℝ] ℂ)), IsOpen (e ⁻¹' W))
    {ω₀ : V T →ₗ[ℝ] ℂ} (hω₀ : ω₀ ∈ W)
    (hW : ∀ ω ∈ W, IsTwistedTruncatedInnerProductConvergent hG hi D hK hρ μ₁ SP Tp φ ψ ω) :
    HasRegularizedTruncatedInnerProduct hG hi D hK hρ μ₁ SP Tp φ ψ ω₀
      (twistedTruncatedInnerProduct hG hi D hK hρ μ₁ SP Tp φ ψ ω₀) := by
  obtain ⟨ω₁, v₁, h₁⟩ := h₁
  exact HasContinuationValue.of_mem_isOpen
    (isConvexHolomorphicOn_twistedTruncatedInnerProduct hG hi hν D hK hρ μ₁ hSP Tp φ ψ) h₁ hWo
    (fun ω hω => hW ω hω) hω₀

end Continuation

section LinearCombinations

open Langlands.Automorphic.GroupSchemeFunctions

include hν in
/-- The integrand of the `Q`-term of `I_P` is sesquilinear in finite linear combinations of
continuous functions left invariant under the rational points `N_R(F)` of the unipotent radical
of every standard parabolic `R ⊆ Q` (`relativeTruncation_linearCombination`). -/
theorem twistedPairingIntegrand_linearCombination {SQ : Finset Roots}
    (hSQ : SQ ⊆ simpleFinset ν hG hi) (SP : Finset Roots) (Tp : V T) (ω : V T →ₗ[ℝ] ℂ)
    {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] (φs : I₁ → Points → ℂ) (ψs : I₂ → Points → ℂ)
    (hφc : ∀ a, Continuous (φs a)) (hψc : ∀ b, Continuous (ψs b))
    (hφi : ∀ a, ∀ SR ⊆ SQ,
      IsLeftInvariantUnder F G (rationalImage F (Standard.unipotentHom i ν (SR : Set Roots)))
        (φs a))
    (hψi : ∀ b, ∀ SR ⊆ SQ,
      IsLeftInvariantUnder F G (rationalImage F (Standard.unipotentHom i ν (SR : Set Roots)))
        (ψs b))
    (c : I₁ → ℂ) (c' : I₂ → ℂ) (x : Points) :
    twistedPairingIntegrand hG hi D hK hρ SQ SP Tp ω (fun y => ∑ a, c a * φs a y)
        (fun y => ∑ b, c' b * ψs b y) x =
      ∑ a, ∑ b, c a * (starRingEnd ℂ) (c' b) *
        twistedPairingIntegrand hG hi D hK hρ SQ SP Tp ω (φs a) (ψs b) x := by
  simp only [twistedPairingIntegrand]
  rw [relativeTruncation_linearCombination hG hi hν D hK hρ hSQ Tp Finset.univ c φs
      (fun a _ => hφc a) (fun a _ => hφi a),
    relativeTruncation_linearCombination hG hi hν D hK hρ hSQ Tp Finset.univ c' ψs
      (fun b _ => hψc b) (fun b _ => hψi b),
    map_sum, Finset.sum_mul_sum]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul]
  ring

include hν in
/-- **Clause 4: sesquilinearity.** Let `φ_a`, `ψ_b` be finite families of continuous functions left
invariant under `N_R(F)` for every standard parabolic `R ⊆ P`, such that every pair `φ_a`, `ψ_b`
has the continuation value `v_{ab}` at `ω₀`. If the integrals of all pairs converge absolutely on
a common nonempty set `W` open in linear coordinates, then `∑_a c_a φ_a`, `∑_b d_b ψ_b` have the
continuation value `∑_{a,b} c_a conj(d_b) v_{ab}` at `ω₀`. -/
theorem hasRegularizedTruncatedInnerProduct_linearCombination
    (μ₁ : Measure (normOneSubgroup F G)) {SP : Finset Roots} (hSP : SP ⊆ simpleFinset ν hG hi)
    (Tp : V T) {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] (φs : I₁ → Points → ℂ)
    (ψs : I₂ → Points → ℂ) (hφc : ∀ a, Continuous (φs a)) (hψc : ∀ b, Continuous (ψs b))
    (hφi : ∀ a, ∀ SR ⊆ SP,
      IsLeftInvariantUnder F G (rationalImage F (Standard.unipotentHom i ν (SR : Set Roots)))
        (φs a))
    (hψi : ∀ b, ∀ SR ⊆ SP,
      IsLeftInvariantUnder F G (rationalImage F (Standard.unipotentHom i ν (SR : Set Roots)))
        (ψs b))
    (c : I₁ → ℂ) (c' : I₂ → ℂ) {ω₀ : V T →ₗ[ℝ] ℂ} {v : I₁ → I₂ → ℂ}
    (hv : ∀ a b,
      HasRegularizedTruncatedInnerProduct hG hi D hK hρ μ₁ SP Tp (φs a) (ψs b) ω₀ (v a b))
    {W : Set (V T →ₗ[ℝ] ℂ)}
    (hWo : ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] (V T →ₗ[ℝ] ℂ)), IsOpen (e ⁻¹' W))
    (hWne : W.Nonempty)
    (hW : ∀ ω ∈ W, ∀ a b,
      IsTwistedTruncatedInnerProductConvergent hG hi D hK hρ μ₁ SP Tp (φs a) (ψs b) ω) :
    HasRegularizedTruncatedInnerProduct hG hi D hK hρ μ₁ SP Tp
      (fun x => ∑ a, c a * φs a x) (fun x => ∑ b, c' b * ψs b x) ω₀
      (∑ a, ∑ b, c a * (starRingEnd ℂ) (c' b) * v a b) := by
  have : Module.Finite ℝ (V T) := hi.isSplitSubtorus.1.finite_realCocharacterSpace
  have : FiniteDimensional ℂ (V T →ₗ[ℝ] ℂ) := Module.Finite.of_restrictScalars_finite ℝ ℂ _
  have hexp : ∀ SQ ∈ SP.powerset, ∀ (ω : V T →ₗ[ℝ] ℂ) (x : Points),
      twistedPairingIntegrand hG hi D hK hρ SQ SP Tp ω (fun y => ∑ a, c a * φs a y)
          (fun y => ∑ b, c' b * ψs b y) x =
        ∑ a, ∑ b, c a * (starRingEnd ℂ) (c' b) *
          twistedPairingIntegrand hG hi D hK hρ SQ SP Tp ω (φs a) (ψs b) x :=
    fun SQ hSQ ω x => by
      have hQP := Finset.mem_powerset.mp hSQ
      exact twistedPairingIntegrand_linearCombination hG hi hν D hK hρ (hQP.trans hSP) SP Tp ω
        φs ψs hφc hψc (fun a SR hR => hφi a SR (hR.trans hQP))
        (fun b SR hR => hψi b SR (hR.trans hQP)) c c' x
  have hconv : ∀ ω ∈ W, IsTwistedTruncatedInnerProductConvergent hG hi D hK hρ μ₁ SP Tp
      (fun x => ∑ a, c a * φs a x) (fun x => ∑ b, c' b * ψs b x) ω := fun ω hω SQ hSQ => by
    simp only [hexp SQ hSQ ω]
    exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      (hW ω hω a b SQ hSQ).const_mul _
  refine hasContinuationValue_sum₂
    (fun a b => isConvexHolomorphicOn_twistedTruncatedInnerProduct hG hi hν D hK hρ μ₁ hSP Tp
      (φs a) (ψs b))
    (fun a b => c a * (starRingEnd ℂ) (c' b)) hv hWo hWne (fun ω hω a b => hW ω hω a b) hconv ?_
  intro ω hω
  simp only [twistedTruncatedInnerProduct]
  calc _ = ∑ SQ ∈ SP.powerset, ∑ a, ∑ b, c a * (starRingEnd ℂ) (c' b) *
        ∫ q, twistedPairingIntegrand hG hi D hK hρ SQ SP Tp ω (φs a) (ψs b)
            ((q.out : normOneSubgroup F G) : Points)
          ∂(parabolicNormOneQuotientMeasure i ν (SQ : Set Roots) μ₁) := by
        refine Finset.sum_congr rfl fun SQ hSQ => ?_
        simp only [hexp SQ hSQ ω]
        rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
          (hW ω hω a b SQ hSQ).const_mul _]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [integral_finsetSum _ fun b _ => (hW ω hω a b SQ hSQ).const_mul _]
        exact Finset.sum_congr rfl fun b _ => integral_const_mul _ _
    _ = _ := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

include hν in
/-- **Clause 4 for automorphic forms.** The sesquilinearity of
`hasRegularizedTruncatedInnerProduct_linearCombination` for finite families of automorphic forms
on `P(F) U_P(𝔸) \ G(𝔸)` for the canonical standard parabolic family: they are continuous and
left invariant under `N_R(F)` for every standard parabolic `R ⊆ P`
(`isLeftInvariantUnder_unipotent_of_isAutomorphicOn`). -/
theorem hasRegularizedTruncatedInnerProduct_linearCombination_of_isAutomorphicOn
    [IsAffine G.X.left] (μ₁ : Measure (normOneSubgroup F G)) {SP : Finset Roots}
    (hSP : SP ⊆ simpleFinset ν hG hi) (Tp : V T) {d N : ℕ}
    (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (Kinf : Subgroup (InfiniteAdelicGroupPoints F G)) (rho : MatrixRepresentation G (Fin N))
    {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] (φs : I₁ → Points → ℂ) (ψs : I₂ → Points → ℂ)
    (hφ : ∀ a, (StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).IsAutomorphicOn hsmooth
      Kinf rho ((StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).finsetIndex SP) (φs a))
    (hψ : ∀ b, (StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).IsAutomorphicOn hsmooth
      Kinf rho ((StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).finsetIndex SP) (ψs b))
    (c : I₁ → ℂ) (c' : I₂ → ℂ) {ω₀ : V T →ₗ[ℝ] ℂ} {v : I₁ → I₂ → ℂ}
    (hv : ∀ a b,
      HasRegularizedTruncatedInnerProduct hG hi D hK hρ μ₁ SP Tp (φs a) (ψs b) ω₀ (v a b))
    {W : Set (V T →ₗ[ℝ] ℂ)}
    (hWo : ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] (V T →ₗ[ℝ] ℂ)), IsOpen (e ⁻¹' W))
    (hWne : W.Nonempty)
    (hW : ∀ ω ∈ W, ∀ a b,
      IsTwistedTruncatedInnerProductConvergent hG hi D hK hρ μ₁ SP Tp (φs a) (ψs b) ω) :
    HasRegularizedTruncatedInnerProduct hG hi D hK hρ μ₁ SP Tp
      (fun x => ∑ a, c a * φs a x) (fun x => ∑ b, c' b * ψs b x) ω₀
      (∑ a, ∑ b, c a * (starRingEnd ℂ) (c' b) * v a b) :=
  hasRegularizedTruncatedInnerProduct_linearCombination hG hi hν D hK hρ μ₁ hSP Tp φs ψs
    (fun a => (hφ a).2.1.1) (fun b => (hψ b).2.1.1)
    (fun a _ hR => isLeftInvariantUnder_unipotent_of_isAutomorphicOn hG hi hν hR hSP hsmooth Kinf
      rho (hφ a))
    (fun b _ hR => isLeftInvariantUnder_unipotent_of_isAutomorphicOn hG hi hν hR hSP hsmooth Kinf
      rho (hψ b))
    c c' hv hWo hWne hW

end LinearCombinations

end Langlands.Global.ArthurTruncation
