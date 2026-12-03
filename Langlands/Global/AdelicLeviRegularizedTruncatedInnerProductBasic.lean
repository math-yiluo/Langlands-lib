import Langlands.Global.AdelicLeviRegularizedTruncatedInnerProduct
import Langlands.Global.AdelicRegularizedTruncatedInnerProductBasic

/-! # Holomorphy and continuation values of the regularized Levi integral

For the Levi component `M_Q` of a standard parabolic subgroup `Q`, the weighted adelic version
of the `K`-average of Lapid's norm-one integral `I^{M_Q}` (`leviTwistedTruncatedInnerProduct`)
is a finite sum over `R ⊆ Q` of iterated integrals over `K` and `(R ∩ M_Q)(F) \ M_Q(𝔸)`.
Where they converge absolutely, these are integrals over the product space of the form
`∫ f(z) e^{ω(H(z))} dz`, with
`H(k, m) = H_R(m) − H_Q(m) ∈ 𝔞_0`. The abstract module
`Langlands.Analysis.Meromorphic.TwistedIntegralContinuation` shows that such a sum is holomorphic
on the interior of its (convex) region of absolute convergence, and derives the uniqueness,
openness, holomorphy and gluing properties of its continuation values. This module checks the
hypotheses of that module for the Levi integral:

* `levelProjection_height_leviParabolicRational_mul`: `H_J(γ x) = H_J(x)` for `γ ∈ (R ∩ M_Q)(F)`
  and `R ⊆ J`, so that `m ↦ ℓ(H_R(m) − H_Q(m))` is well defined and measurable on
  `(R ∩ M_Q)(F) \ M_Q(𝔸)`;
* `isConvexHolomorphicOn_leviTwistedTruncatedInnerProduct`: the Levi integral is holomorphic on
  the interior of its region of absolute convergence;
* `hasRegularizedLeviTruncatedInnerProduct_iff`: the values of the regularization are the
  continuation values of the abstract module;

and then proves the clauses of `LeviRegularizedTruncatedInnerProductBasicStatement` as separate
theorems: uniqueness of the value (`regularizedLeviTruncatedInnerProduct_eq`), openness of the set
of points with a value and holomorphy of the regularized value there, the value of the convergent
integral where it converges on an open set (`hasRegularizedLeviTruncatedInnerProduct_of_convergent`),
and sesquilinearity in finite linear combinations of forms whose pairs converge on a common open
region (`hasRegularizedLeviTruncatedInnerProduct_linearCombination`).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

namespace Langlands.Global.ArthurTruncation

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace AdelicGroupPoints
  ArthurParabolicSpaces Langlands.Analysis.Meromorphic

variable {F : Type} [Field F] [NumberField F]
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
local notation "Levi[" J "]" => AdelicGroupPoints F (Standard.leviScheme i ν J)
local notation "H₀" => height hi hK hρ
local notation "Proj[" J "]" => ArthurRelative.levelProjection hG hi ν D J

section Quotient

/-- The quotient measure on `(R ∩ M_Q)(F) \ M_Q(𝔸)` of an s-finite measure is s-finite. -/
instance sFinite_leviParabolicQuotientMeasure (JR JQ : Set Roots) (μM : Measure Levi[JQ])
    [SFinite μM] : SFinite (leviParabolicQuotientMeasure i ν JR JQ μM) := by
  unfold leviParabolicQuotientMeasure LeftCosetSpace.discreteQuotientMeasure
    LeftCosetSpace.quotientMeasure
  infer_instance

end Quotient

section Height

/-- The adelic-point map of a composite is the composite of the adelic-point maps. -/
private theorem map_comp_apply' {H₁ H₂ H₃ : GroupScheme (Spec (CommRingCat.of F))} (f : H₁ ⟶ H₂)
    (g : H₂ ⟶ H₃) (y : AdelicGroupPoints F H₁) :
    map F H₁ H₃ (f ≫ g) y = map F H₂ H₃ g (map F H₁ H₂ f y) := by
  simp only [map_apply, GroupScheme.affinePointsTarget_apply, Grp.comp_hom_hom, Category.assoc]

omit [LocallyOfFiniteType G.X.hom] in
include hν in
/-- The projection `H_J` of the height is left invariant under the rational points
`(R ∩ M_Q)(F)` of `M_Q`, read in `G(𝔸)`, whenever `Δ_0^R ⊆ J ⊆ Δ_0`: such a point lies in `R(F)`,
hence in the rational points of the standard parabolic subgroup `P_J ⊇ R`. -/
theorem levelProjection_height_leviParabolicRational_mul {JR JQ J : Set Roots} (hRJ : JR ⊆ J)
    (hJ : J ⊆ Δ) (a : leviParabolicRationalSubgroup i ν JR JQ) (x : Points) :
    Proj[J] (H₀ (map F _ G (Standard.parabolicHom i ν JQ)
        (map F _ _ (Standard.leviToParabolic i ν JQ) (a : Levi[JQ])) * x)) =
      Proj[J] (H₀ x) := by
  obtain ⟨w, hw, hwa⟩ := Subgroup.mem_map.mp (Subgroup.mem_comap.mp (Subgroup.mem_inf.mp a.2).2)
  have h := levelProjection_height_rational_mul hG hi hν D hK hρ hJ w
    (parabolicRationalSubgroup_mono hG hi hν hRJ hJ hw) x
  have hwa' : (w : Points) = map F _ G (Standard.parabolicHom i ν JQ)
      (map F _ _ (Standard.leviToParabolic i ν JQ) (a : Levi[JQ])) := by
    rw [← map_comp_apply']
    exact hwa
  rw [← hwa']
  exact h

omit [LocallyOfFiniteType G.X.hom] in
include hν in
/-- For every complex-valued real linear form `ℓ`, the function
`q ↦ ℓ(H_R(q) − H_Q(q))` on `(R ∩ M_Q)(F) \ M_Q(𝔸)`, evaluated through the chosen representative
`q.out` read in `G(𝔸)`, is measurable: it is the descent of a continuous left
`(R ∩ M_Q)(F)`-invariant function on `M_Q(𝔸)`. -/
theorem measurable_leviHeightDifference_out {SR SQ : Finset Roots} (hRQ : SR ⊆ SQ)
    (hSQ : SQ ⊆ simpleFinset ν hG hi) (ℓ : V T →ₗ[ℝ] ℂ) :
    Measurable (fun q : LeftCosetSpace
        (leviParabolicRationalSubgroup i ν (SR : Set Roots) (SQ : Set Roots)) =>
      ℓ (Proj[(SR : Set Roots)] (H₀ (map F _ G (Standard.parabolicHom i ν (SQ : Set Roots))
            (map F _ _ (Standard.leviToParabolic i ν (SQ : Set Roots)) q.out))) -
        Proj[(SQ : Set Roots)] (H₀ (map F _ G (Standard.parabolicHom i ν (SQ : Set Roots))
            (map F _ _ (Standard.leviToParabolic i ν (SQ : Set Roots)) q.out))))) := by
  have hQΔ : (SQ : Set Roots) ⊆ Δ := fun _ h => (mem_simpleFinset hG hi).mp (hSQ h)
  have hRQ' : (SR : Set Roots) ⊆ (SQ : Set Roots) := Finset.coe_subset.mpr hRQ
  let emb : Levi[(SQ : Set Roots)] → Points := fun m =>
    map F _ G (Standard.parabolicHom i ν (SQ : Set Roots))
      (map F _ _ (Standard.leviToParabolic i ν (SQ : Set Roots)) m)
  have hemb : Continuous emb := (map F _ G _).continuous.comp (map F _ _ _).continuous
  have hembmul : ∀ a b, emb (a * b) = emb a * emb b := fun a b => by
    simp only [emb, map_mul]
  let g : Levi[(SQ : Set Roots)] → ℂ := fun m =>
    ℓ (Proj[(SR : Set Roots)] (H₀ (emb m)) - Proj[(SQ : Set Roots)] (H₀ (emb m)))
  have hg : Continuous g :=
    (continuous_complexLinearMap_height hi hK hρ
      (ℓ.comp (Proj[(SR : Set Roots)] - Proj[(SQ : Set Roots)]))).comp hemb
  have hinv : ∀ (a : leviParabolicRationalSubgroup i ν (SR : Set Roots) (SQ : Set Roots))
      (m : Levi[(SQ : Set Roots)]), g ((a : Levi[(SQ : Set Roots)]) * m) = g m := fun a m => by
    simp only [g, hembmul]
    rw [levelProjection_height_leviParabolicRational_mul hG hi hν D hK hρ subset_rfl
        (hRQ'.trans hQΔ) a (emb m),
      levelProjection_height_leviParabolicRational_mul hG hi hν D hK hρ hRQ' hQΔ a (emb m)]
  have heq : (fun q : LeftCosetSpace
      (leviParabolicRationalSubgroup i ν (SR : Set Roots) (SQ : Set Roots)) => g q.out) =
      LeftCosetSpace.lift _ g hinv := by
    funext q
    conv_rhs => rw [← Quotient.out_eq q]
    rfl
  change Measurable (fun q : LeftCosetSpace
    (leviParabolicRationalSubgroup i ν (SR : Set Roots) (SQ : Set Roots)) => g q.out)
  rw [heq]
  exact measurable_from_quotient.mpr hg.measurable

end Height

section Continuation

variable {SQ : Finset (characterLattice T)}
  (μM : Measure (AdelicGroupPoints F
    (Standard.leviScheme i ν (SQ : Set (characterLattice T))))) (Tp : V T) {n : ℕ}
  (e : (Fin n → ℝ) ≃ₗ[ℝ]
    RealCharacterParameter F (Standard.parabolicScheme i ν (SQ : Set (characterLattice T))))
  (β : (Fin n → ℝ) → ℝ)
  (x x' : ComplexCharacterParameter F
    (Standard.parabolicScheme i ν (SQ : Set (characterLattice T))))

/-- The integrand of the `R`-term of the Levi integral is the integrand at `ω = 0` times
`e^{ω(H_R − H_Q)}`. -/
theorem leviTwistedPairingIntegrand_eq_mul_cexp (SR : Finset Roots) (ω : V T →ₗ[ℝ] ℂ)
    (φ ψ : Points → ℂ) (k : K) (m : Levi[(SQ : Set Roots)]) :
    leviTwistedPairingIntegrand hG hi D hK hρ SR SQ Tp e β x x' ω φ ψ k m =
      leviTwistedPairingIntegrand hG hi D hK hρ SR SQ Tp e β x x' 0 φ ψ k m *
        Complex.exp (ω
          (Proj[(SR : Set Roots)] (H₀ (map F _ G (Standard.parabolicHom i ν (SQ : Set Roots))
              (map F _ _ (Standard.leviToParabolic i ν (SQ : Set Roots)) m))) -
            Proj[(SQ : Set Roots)] (H₀ (map F _ G (Standard.parabolicHom i ν (SQ : Set Roots))
              (map F _ _ (Standard.leviToParabolic i ν (SQ : Set Roots)) m))))) := by
  simp only [leviTwistedPairingIntegrand, LinearMap.zero_apply, Complex.exp_zero]
  ring

include hν in
/-- The weighted full-Levi integral `leviTwistedTruncatedInnerProduct`, for the given `μM`, `β`,
`x` and `x'`, has a convex region of absolute convergence in linear coordinates and is
holomorphic on its interior. On this region Fubini identifies each iterated integral over `K` and
`(R ∩ M_Q)(F) \ M_Q(𝔸)` with the integral over the product space, to which
`isConvexHolomorphicOn_sum_integral_mul_cexp` applies. -/
theorem isConvexHolomorphicOn_leviTwistedTruncatedInnerProduct
    (hSQ : SQ ⊆ simpleFinset ν hG hi) [SFinite μM] (φ ψ : Points → ℂ) :
    IsConvexHolomorphicOn
      (fun ω => leviTwistedTruncatedInnerProduct hG hi D hK hρ SQ μM Tp e β x x' φ ψ ω)
      {ω | IsLeviTwistedTruncatedInnerProductConvergent hG hi D hK hρ SQ μM Tp e β x x' φ ψ ω} := by
  have hH : ∀ SR ∈ SQ.powerset, ∀ ℓ : V T →ₗ[ℝ] ℂ,
      AEStronglyMeasurable
        (fun z : K × LeftCosetSpace
            (leviParabolicRationalSubgroup i ν (SR : Set Roots) (SQ : Set Roots)) =>
          ℓ (Proj[(SR : Set Roots)] (H₀ (map F _ G (Standard.parabolicHom i ν (SQ : Set Roots))
                (map F _ _ (Standard.leviToParabolic i ν (SQ : Set Roots)) z.2.out))) -
            Proj[(SQ : Set Roots)] (H₀ (map F _ G (Standard.parabolicHom i ν (SQ : Set Roots))
                (map F _ _ (Standard.leviToParabolic i ν (SQ : Set Roots)) z.2.out)))))
        ((compactHaarProbability F G K hK.isCompact).prod
          (leviParabolicQuotientMeasure i ν (SR : Set Roots) (SQ : Set Roots) μM)) :=
    fun SR hSR ℓ => ((measurable_leviHeightDifference_out hG hi hν D hK hρ
      (Finset.mem_powerset.mp hSR) hSQ ℓ).comp measurable_snd).aestronglyMeasurable
  have h := isConvexHolomorphicOn_sum_integral_mul_cexp
    (β := fun SR : Finset Roots => K × LeftCosetSpace
      (leviParabolicRationalSubgroup i ν (SR : Set Roots) (SQ : Set Roots)))
    (fun SR => (compactHaarProbability F G K hK.isCompact).prod
      (leviParabolicQuotientMeasure i ν (SR : Set Roots) (SQ : Set Roots) μM)) SQ.powerset
    (fun SR z => leviTwistedPairingIntegrand hG hi D hK hρ SR SQ Tp e β x x' 0 φ ψ z.1 z.2.out)
    (fun SR z => Proj[(SR : Set Roots)] (H₀ (map F _ G (Standard.parabolicHom i ν (SQ : Set Roots))
          (map F _ _ (Standard.leviToParabolic i ν (SQ : Set Roots)) z.2.out))) -
        Proj[(SQ : Set Roots)] (H₀ (map F _ G (Standard.parabolicHom i ν (SQ : Set Roots))
          (map F _ _ (Standard.leviToParabolic i ν (SQ : Set Roots)) z.2.out)))) hH
  have hC : {ω | IsLeviTwistedTruncatedInnerProductConvergent hG hi D hK hρ SQ μM Tp e β x x'
      φ ψ ω} =
      {ω : V T →ₗ[ℝ] ℂ | ∀ SR ∈ SQ.powerset,
        Integrable (fun z : K × LeftCosetSpace
            (leviParabolicRationalSubgroup i ν (SR : Set Roots) (SQ : Set Roots)) =>
          leviTwistedPairingIntegrand hG hi D hK hρ SR SQ Tp e β x x' 0 φ ψ z.1 z.2.out *
            Complex.exp (ω
              (Proj[(SR : Set Roots)] (H₀ (map F _ G (Standard.parabolicHom i ν (SQ : Set Roots))
                  (map F _ _ (Standard.leviToParabolic i ν (SQ : Set Roots)) z.2.out))) -
                Proj[(SQ : Set Roots)] (H₀ (map F _ G (Standard.parabolicHom i ν (SQ : Set Roots))
                  (map F _ _ (Standard.leviToParabolic i ν (SQ : Set Roots)) z.2.out))))))
          ((compactHaarProbability F G K hK.isCompact).prod
            (leviParabolicQuotientMeasure i ν (SR : Set Roots) (SQ : Set Roots) μM))} := by
    ext ω
    simp only [mem_ofPred_eq, IsLeviTwistedTruncatedInnerProductConvergent,
      leviTwistedPairingIntegrand_eq_mul_cexp hG hi D hK hρ Tp e β x x' (ω := ω)]
  rw [hC]
  refine h.congr fun ω hω => ?_
  simp only [leviTwistedTruncatedInnerProduct,
    leviTwistedPairingIntegrand_eq_mul_cexp hG hi D hK hρ Tp e β x x' (ω := ω)]
  exact Finset.sum_congr rfl fun SR hSR => (integral_prod _ (hω SR hSR)).symm

/-- `HasRegularizedLeviTruncatedInnerProduct` gives the `HasContinuationValue` relation for
`leviTwistedTruncatedInnerProduct` with the given Haar measure, weight `β` and parameters `x`, `x'`,
using its region of absolute convergence. -/
theorem hasRegularizedLeviTruncatedInnerProduct_iff (φ ψ : Points → ℂ) (ω₀ : V T →ₗ[ℝ] ℂ)
    (v : ℂ) :
    HasRegularizedLeviTruncatedInnerProduct hG hi D hK hρ SQ μM Tp e β x x' φ ψ ω₀ v ↔
      HasContinuationValue
        (fun ω => leviTwistedTruncatedInnerProduct hG hi D hK hρ SQ μM Tp e β x x' φ ψ ω)
        {ω | IsLeviTwistedTruncatedInnerProductConvergent hG hi D hK hρ SQ μM Tp e β x x' φ ψ ω}
        ω₀ v :=
  Iff.rfl

include hν in
/-- **Clause 1: uniqueness.** Every value of the continuation of the Levi integral at `ω₀` is the
regularized value `regularizedLeviTruncatedInnerProduct` at `ω₀`. -/
theorem regularizedLeviTruncatedInnerProduct_eq (hSQ : SQ ⊆ simpleFinset ν hG hi) [SFinite μM]
    (φ ψ : Points → ℂ) {ω₀ : V T →ₗ[ℝ] ℂ} {v : ℂ}
    (h : HasRegularizedLeviTruncatedInnerProduct hG hi D hK hρ SQ μM Tp e β x x' φ ψ ω₀ v) :
    regularizedLeviTruncatedInnerProduct hG hi D hK hρ SQ μM Tp e β x x' φ ψ ω₀ = v := by
  unfold regularizedLeviTruncatedInnerProduct
  exact choose_eq_of_hasContinuationValue
    (isConvexHolomorphicOn_leviTwistedTruncatedInnerProduct hG hi hν D hK hρ μM Tp e β x x' hSQ
      φ ψ)
    (P := fun ω v => HasRegularizedLeviTruncatedInnerProduct hG hi D hK hρ SQ μM Tp e β x x' φ ψ
      ω v)
    (hasRegularizedLeviTruncatedInnerProduct_iff hG hi D hK hρ μM Tp e β x x' φ ψ) h

/-- **Clause 2, openness.** The set of points at which the continuation of the Levi integral has
a value is open in linear coordinates. -/
theorem isOpen_preimage_setOf_hasRegularizedLeviTruncatedInnerProduct (φ ψ : Points → ℂ) (N : ℕ)
    (c : (Fin N → ℂ) ≃ₗ[ℂ] (V T →ₗ[ℝ] ℂ)) :
    IsOpen (c ⁻¹' {ω₀ | ∃ v,
      HasRegularizedLeviTruncatedInnerProduct hG hi D hK hρ SQ μM Tp e β x x' φ ψ ω₀ v}) :=
  isOpen_preimage_setOf_hasContinuationValue _ _ N c

include hν in
/-- **Clause 2, holomorphy.** The regularized value of the Levi integral is holomorphic in linear
coordinates on the set of points at which the continuation has a value. -/
theorem isHolomorphicInCoordinatesOn_regularizedLeviTruncatedInnerProduct
    (hSQ : SQ ⊆ simpleFinset ν hG hi) [SFinite μM] (φ ψ : Points → ℂ) :
    IsHolomorphicInCoordinatesOn
      (fun ω => regularizedLeviTruncatedInnerProduct hG hi D hK hρ SQ μM Tp e β x x' φ ψ ω)
      {ω₀ | ∃ v, HasRegularizedLeviTruncatedInnerProduct hG hi D hK hρ SQ μM Tp e β x x' φ ψ
        ω₀ v} := by
  have : Module.Finite ℝ (V T) := hi.isSplitSubtorus.1.finite_realCocharacterSpace
  have : FiniteDimensional ℂ (V T →ₗ[ℝ] ℂ) := Module.Finite.of_restrictScalars_finite ℝ ℂ _
  exact isHolomorphicInCoordinatesOn_of_hasContinuationValue
    (J := fun ω => leviTwistedTruncatedInnerProduct hG hi D hK hρ SQ μM Tp e β x x' φ ψ ω)
    (C := {ω | IsLeviTwistedTruncatedInnerProductConvergent hG hi D hK hρ SQ μM Tp e β x x' φ ψ
      ω})
    fun _ _ h => regularizedLeviTruncatedInnerProduct_eq hG hi hν D hK hρ μM Tp e β x x' hSQ φ ψ h

include hν in
/-- **Clause 3: the value of the convergent integral.** If the continuation of the Levi integral
has a value at some point and the integrals converge absolutely on a set `W ∋ ω₀` open in linear
coordinates, then the value of the integral at `ω₀` is a value of the continuation at `ω₀`. -/
theorem hasRegularizedLeviTruncatedInnerProduct_of_convergent (hSQ : SQ ⊆ simpleFinset ν hG hi)
    [SFinite μM] (φ ψ : Points → ℂ)
    (h₁ : ∃ (ω₁ : V T →ₗ[ℝ] ℂ) (v₁ : ℂ),
      HasRegularizedLeviTruncatedInnerProduct hG hi D hK hρ SQ μM Tp e β x x' φ ψ ω₁ v₁)
    {W : Set (V T →ₗ[ℝ] ℂ)}
    (hWo : ∀ (N : ℕ) (c : (Fin N → ℂ) ≃ₗ[ℂ] (V T →ₗ[ℝ] ℂ)), IsOpen (c ⁻¹' W))
    {ω₀ : V T →ₗ[ℝ] ℂ} (hω₀ : ω₀ ∈ W)
    (hW : ∀ ω ∈ W,
      IsLeviTwistedTruncatedInnerProductConvergent hG hi D hK hρ SQ μM Tp e β x x' φ ψ ω) :
    HasRegularizedLeviTruncatedInnerProduct hG hi D hK hρ SQ μM Tp e β x x' φ ψ ω₀
      (leviTwistedTruncatedInnerProduct hG hi D hK hρ SQ μM Tp e β x x' φ ψ ω₀) := by
  obtain ⟨ω₁, v₁, h₁⟩ := h₁
  exact HasContinuationValue.of_mem_isOpen
    (isConvexHolomorphicOn_leviTwistedTruncatedInnerProduct hG hi hν D hK hρ μM Tp e β x x' hSQ
      φ ψ) h₁ hWo (fun ω hω => hW ω hω) hω₀

section LinearCombinations

open Langlands.Automorphic.GroupSchemeFunctions

omit [NumberField F] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [Mono i.hom.hom.left] in
/-- Expansion of `X (∑_a c_a A_a) conj(∑_b d_b B_b) E t` into a double sum. -/
private theorem mul_sum_mul_conj_sum_expand {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂]
    (X E t : ℂ) (c : I₁ → ℂ) (c' : I₂ → ℂ) (A : I₁ → ℂ) (B : I₂ → ℂ) :
    X * (∑ a, c a * A a) * (starRingEnd ℂ) (∑ b, c' b * B b) * E * t =
      ∑ a, ∑ b, c a * (starRingEnd ℂ) (c' b) * (X * A a * (starRingEnd ℂ) (B b) * E * t) := by
  calc _ = (∑ a, c a * A a) * (starRingEnd ℂ) (∑ b, c' b * B b) * (X * E * t) := by ring
    _ = _ := by
      rw [map_sum, Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_mul]
      ring

include hν in
/-- The integrand of the `R`-term of the Levi integral is sesquilinear in finite linear
combinations of continuous functions left invariant under the rational points `N_{R'}(F)` of the
unipotent radical of every standard parabolic `R' ⊆ R` (`relativeTruncation_linearCombination`). -/
theorem leviTwistedPairingIntegrand_linearCombination {SR : Finset Roots}
    (hSR : SR ⊆ simpleFinset ν hG hi) (ω : V T →ₗ[ℝ] ℂ) {I₁ I₂ : Type*} [Fintype I₁]
    [Fintype I₂] (φs : I₁ → Points → ℂ) (ψs : I₂ → Points → ℂ)
    (hφc : ∀ a, Continuous (φs a)) (hψc : ∀ b, Continuous (ψs b))
    (hφi : ∀ a, ∀ SR' ⊆ SR,
      IsLeftInvariantUnder F G (rationalImage F (Standard.unipotentHom i ν (SR' : Set Roots)))
        (φs a))
    (hψi : ∀ b, ∀ SR' ⊆ SR,
      IsLeftInvariantUnder F G (rationalImage F (Standard.unipotentHom i ν (SR' : Set Roots)))
        (ψs b))
    (c : I₁ → ℂ) (c' : I₂ → ℂ) (k : K) (m : Levi[(SQ : Set Roots)]) :
    leviTwistedPairingIntegrand hG hi D hK hρ SR SQ Tp e β x x' ω (fun y => ∑ a, c a * φs a y)
        (fun y => ∑ b, c' b * ψs b y) k m =
      ∑ a, ∑ b, c a * (starRingEnd ℂ) (c' b) *
        leviTwistedPairingIntegrand hG hi D hK hρ SR SQ Tp e β x x' ω (φs a) (ψs b) k m := by
  simp only [leviTwistedPairingIntegrand]
  rw [relativeTruncation_linearCombination hG hi hν D hK hρ hSR Tp Finset.univ c φs
      (fun a _ => hφc a) (fun a _ => hφi a),
    relativeTruncation_linearCombination hG hi hν D hK hρ hSR Tp Finset.univ c' ψs
      (fun b _ => hψc b) (fun b _ => hψi b)]
  exact mul_sum_mul_conj_sum_expand _ _ _ c c' _ _

include hν in
/-- **Clause 4: sesquilinearity.** Let `φ_a`, `ψ_b` be finite families of continuous functions left
invariant under `N_R(F)` for every standard parabolic `R ⊆ Q`, such that every pair `φ_a`, `ψ_b`
has the continuation value `v_{ab}` of the Levi integral at `ω₀`. If the integrals of all pairs
converge absolutely on a common nonempty set `W` open in linear coordinates, then
`∑_a c_a φ_a`, `∑_b d_b ψ_b` have the continuation value `∑_{a,b} c_a conj(d_b) v_{ab}` at
`ω₀`. -/
theorem hasRegularizedLeviTruncatedInnerProduct_linearCombination
    (hSQ : SQ ⊆ simpleFinset ν hG hi) [SFinite μM] {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂]
    (φs : I₁ → Points → ℂ) (ψs : I₂ → Points → ℂ) (hφc : ∀ a, Continuous (φs a))
    (hψc : ∀ b, Continuous (ψs b))
    (hφi : ∀ a, ∀ SR ⊆ SQ,
      IsLeftInvariantUnder F G (rationalImage F (Standard.unipotentHom i ν (SR : Set Roots)))
        (φs a))
    (hψi : ∀ b, ∀ SR ⊆ SQ,
      IsLeftInvariantUnder F G (rationalImage F (Standard.unipotentHom i ν (SR : Set Roots)))
        (ψs b))
    (c : I₁ → ℂ) (c' : I₂ → ℂ) {ω₀ : V T →ₗ[ℝ] ℂ} {v : I₁ → I₂ → ℂ}
    (hv : ∀ a b, HasRegularizedLeviTruncatedInnerProduct hG hi D hK hρ SQ μM Tp e β x x' (φs a)
      (ψs b) ω₀ (v a b))
    {W : Set (V T →ₗ[ℝ] ℂ)}
    (hWo : ∀ (N : ℕ) (L : (Fin N → ℂ) ≃ₗ[ℂ] (V T →ₗ[ℝ] ℂ)), IsOpen (L ⁻¹' W))
    (hWne : W.Nonempty)
    (hW : ∀ ω ∈ W, ∀ a b, IsLeviTwistedTruncatedInnerProductConvergent hG hi D hK hρ SQ μM Tp e β
      x x' (φs a) (ψs b) ω) :
    HasRegularizedLeviTruncatedInnerProduct hG hi D hK hρ SQ μM Tp e β x x'
      (fun g => ∑ a, c a * φs a g) (fun g => ∑ b, c' b * ψs b g) ω₀
      (∑ a, ∑ b, c a * (starRingEnd ℂ) (c' b) * v a b) := by
  have : Module.Finite ℝ (V T) := hi.isSplitSubtorus.1.finite_realCocharacterSpace
  have : FiniteDimensional ℂ (V T →ₗ[ℝ] ℂ) := Module.Finite.of_restrictScalars_finite ℝ ℂ _
  have hexp : ∀ SR ∈ SQ.powerset, ∀ (ω : V T →ₗ[ℝ] ℂ) (k : K) (m : Levi[(SQ : Set Roots)]),
      leviTwistedPairingIntegrand hG hi D hK hρ SR SQ Tp e β x x' ω (fun y => ∑ a, c a * φs a y)
          (fun y => ∑ b, c' b * ψs b y) k m =
        ∑ a, ∑ b, c a * (starRingEnd ℂ) (c' b) *
          leviTwistedPairingIntegrand hG hi D hK hρ SR SQ Tp e β x x' ω (φs a) (ψs b) k m :=
    fun SR hSR ω k m => by
      have hRQ := Finset.mem_powerset.mp hSR
      exact leviTwistedPairingIntegrand_linearCombination hG hi hν D hK hρ Tp e β x x'
        (hRQ.trans hSQ) ω φs ψs hφc hψc (fun a R hR => hφi a R (hR.trans hRQ))
        (fun b R hR => hψi b R (hR.trans hRQ)) c c' k m
  have hconv : ∀ ω ∈ W, IsLeviTwistedTruncatedInnerProductConvergent hG hi D hK hρ SQ μM Tp e β
      x x' (fun g => ∑ a, c a * φs a g) (fun g => ∑ b, c' b * ψs b g) ω := fun ω hω SR hSR => by
    simp only [hexp SR hSR ω]
    exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      (hW ω hω a b SR hSR).const_mul _
  refine hasContinuationValue_sum₂
    (fun a b => isConvexHolomorphicOn_leviTwistedTruncatedInnerProduct hG hi hν D hK hρ μM Tp e
      β x x' hSQ (φs a) (ψs b))
    (fun a b => c a * (starRingEnd ℂ) (c' b)) hv hWo hWne (fun ω hω a b => hW ω hω a b) hconv ?_
  intro ω hω
  simp only [leviTwistedTruncatedInnerProduct]
  calc _ = ∑ SR ∈ SQ.powerset, ∑ a, ∑ b, c a * (starRingEnd ℂ) (c' b) *
        ∫ k : K, ∫ q, leviTwistedPairingIntegrand hG hi D hK hρ SR SQ Tp e β x x' ω (φs a)
            (ψs b) k q.out
          ∂(leviParabolicQuotientMeasure i ν (SR : Set Roots) (SQ : Set Roots) μM)
        ∂(compactHaarProbability F G K hK.isCompact) := by
        refine Finset.sum_congr rfl fun SR hSR => ?_
        refine (integral_prod _ (hconv ω hω SR hSR)).symm.trans ?_
        simp only [hexp SR hSR ω]
        rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
          (hW ω hω a b SR hSR).const_mul _]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [integral_finsetSum _ fun b _ => (hW ω hω a b SR hSR).const_mul _]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [integral_const_mul]
        exact congrArg _ (integral_prod _ (hW ω hω a b SR hSR))
    _ = _ := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

include hν in
/-- **Clause 4 for automorphic forms.** The sesquilinearity of
`hasRegularizedLeviTruncatedInnerProduct_linearCombination` for finite families of automorphic
forms on `Q(F) U_Q(𝔸) \ G(𝔸)` for the canonical standard parabolic family: they are continuous
and left invariant under `N_R(F)` for every standard parabolic `R ⊆ Q`
(`isLeftInvariantUnder_unipotent_of_isAutomorphicOn`). -/
theorem hasRegularizedLeviTruncatedInnerProduct_linearCombination_of_isAutomorphicOn
    [IsAffine G.X.left] (hSQ : SQ ⊆ simpleFinset ν hG hi) [SFinite μM] {d N : ℕ}
    (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (Kinf : Subgroup (InfiniteAdelicGroupPoints F G)) (rho : MatrixRepresentation G (Fin N))
    {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] (φs : I₁ → Points → ℂ) (ψs : I₂ → Points → ℂ)
    (hφ : ∀ a, (StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).IsAutomorphicOn hsmooth
      Kinf rho ((StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).finsetIndex SQ) (φs a))
    (hψ : ∀ b, (StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).IsAutomorphicOn hsmooth
      Kinf rho ((StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).finsetIndex SQ) (ψs b))
    (c : I₁ → ℂ) (c' : I₂ → ℂ) {ω₀ : V T →ₗ[ℝ] ℂ} {v : I₁ → I₂ → ℂ}
    (hv : ∀ a b, HasRegularizedLeviTruncatedInnerProduct hG hi D hK hρ SQ μM Tp e β x x' (φs a)
      (ψs b) ω₀ (v a b))
    {W : Set (V T →ₗ[ℝ] ℂ)}
    (hWo : ∀ (N : ℕ) (L : (Fin N → ℂ) ≃ₗ[ℂ] (V T →ₗ[ℝ] ℂ)), IsOpen (L ⁻¹' W))
    (hWne : W.Nonempty)
    (hW : ∀ ω ∈ W, ∀ a b, IsLeviTwistedTruncatedInnerProductConvergent hG hi D hK hρ SQ μM Tp e β
      x x' (φs a) (ψs b) ω) :
    HasRegularizedLeviTruncatedInnerProduct hG hi D hK hρ SQ μM Tp e β x x'
      (fun g => ∑ a, c a * φs a g) (fun g => ∑ b, c' b * ψs b g) ω₀
      (∑ a, ∑ b, c a * (starRingEnd ℂ) (c' b) * v a b) :=
  hasRegularizedLeviTruncatedInnerProduct_linearCombination hG hi hν D hK hρ μM Tp e β x x' hSQ
    φs ψs (fun a => (hφ a).2.1.1) (fun b => (hψ b).2.1.1)
    (fun a _ hR => isLeftInvariantUnder_unipotent_of_isAutomorphicOn hG hi hν hR hSQ hsmooth Kinf
      rho (hφ a))
    (fun b _ hR => isLeftInvariantUnder_unipotent_of_isAutomorphicOn hG hi hν hR hSQ hsmooth Kinf
      rho (hψ b))
    c c' hv hWo hWne hW

end LinearCombinations

end Continuation

end Langlands.Global.ArthurTruncation
