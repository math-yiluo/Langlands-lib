import Langlands.Endoscopy.Real.ProductRealCommonOccurrence
import Langlands.Representation.RealReductive.EllipticCartanConstituentFormula

/-! # Separation of finite sums on the regular compact Cartan -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open MeasureTheory RealReductive RealReductive.RealReductiveGroup Langlands.Archimedean
open scoped RealReductive _root_.InnerProductSpace

universe u v w r
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  (ht : R.IsCompactCartan 𝔥) {μ : Measure R.zeroGroup} {π σ : HilbertRepresentation.{v,w} G}
  {Θ Ψ : R.zeroGroup → ℂ}

/-- An irreducible discrete series term with a specified ordinary regular character. -/
structure DiscreteTerm (R : RealReductiveGroup A G) (μ : Measure R.zeroGroup)
    (π : HilbertRepresentation.{v,w} G) (Θ : R.zeroGroup → ℂ) : Prop where
  irreducible : π.IsIrreducible
  discrete : IsDiscreteSeries R π μ
  character : IsRegularCharacterFunction π 1 μ Θ

namespace DiscreteTerm

theorem transfer (hσ : DiscreteTerm R μ σ Ψ) (he : π.IsEquivalent σ) :
    IsRegularCharacterFunction π 1 μ Ψ := by
  obtain ⟨e,he⟩ := he
  refine ⟨hσ.character.1,hσ.character.2.1,fun f hf =>
    hasTraceOn_of_continuousLinearEquiv σ.action π.action _ _ _ _ e.symm ?_ (hσ.character.2.2 f hf)⟩
  intro g y
  apply e.injective
  rw [he,e.apply_symm_apply,e.apply_symm_apply]

variable [ConnectedSpace G] [μ.IsHaarMeasure]

include ht in
/-- A single test on the elliptic regular locus detects the equivalence class of `π`.
Its value on that class is independent of the particular representative. -/
theorem exists_test (hπ : DiscreteTerm R μ π Θ) :
    ∃ (f : R.zeroGroup → ℂ) (z : ℂ), z ≠ 0 ∧
      ∀ (σ : HilbertRepresentation.{v,w} G) (Ψ : R.zeroGroup → ℂ), DiscreteTerm R μ σ Ψ →
        Integrable (fun g => f g * Ψ g) μ ∧
          (∫ g in R.cartanRegularConjugates 𝔥, f g * Ψ g ∂μ) = if π.IsEquivalent σ then z else 0 := by
  let hI := R.isInnerType_of_connectedSpace
  have hz := R.zeroGroup_eq_top_of_isCompactCartan ht
  obtain ⟨x,hx,hx0⟩ := R.exists_nonzero_kFiniteVector hπ.irreducible
  let f (g : G) := ⟪x, π.action g⁻¹ x⟫_ℂ
  have hf : Continuous f := (continuous_inner_action_right (π := π) x x).comp continuous_inv
  have hc := discreteCoefficientCuspidality R hI hz μ inferInstance π hπ.irreducible hπ.discrete x hx x hx
  have hw := InnerOrbital.temperedCharacterWeightIntegrable_of_denseInner.{u,v,w} R
    (InnerOrbital.of_connected R hI)
  refine ⟨fun g => f g,diagonalSchurFactor R μ π x * (‖x‖ ^ 2 : ℝ),?_,?_⟩
  · exact mul_ne_zero (discreteSeries_diagonal_pairing hI hz hπ.irreducible hπ.discrete hx hx0).1
      (Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr hx0)))
  intro σ Ψ hσ
  have hint := hc.integrable_mul_discreteSeriesCharacter hf ht hw hσ.irreducible hσ.discrete hσ.character
  refine ⟨hint,?_⟩
  rw [← R.integral_mul_regularCharacter_of_noncompact_vanishing hz ht continuous_const hσ.character
    hint (hc.hasVanishingNoncompactOrbitalIntegrals hf ht μ)]
  split
  next he =>
    exact discreteSeries_character_self_integral hI hz hπ.irreducible hπ.discrete hx hx0
      (hσ.transfer he) hint
  next he =>
    exact not_ne_iff.mp fun hn => he (isEquivalent_of_discreteSeries_character_integral_ne_zero
      hI hz hπ.irreducible hπ.discrete hσ.irreducible hσ.discrete hx hσ.character hn)

variable {ι : Type r} [Fintype ι] {ρ : ι → HilbertRepresentation.{v,w} G}
  {θ : ι → R.zeroGroup → ℂ}

include ht in
theorem sum_test (hπ : DiscreteTerm R μ π Θ) :
    ∃ (f : R.zeroGroup → ℂ) (z : ℂ), z ≠ 0 ∧
      ∀ (ι : Type r) [Fintype ι] (ρ : ι → HilbertRepresentation.{v,w} G) (θ : ι → R.zeroGroup → ℂ),
        (∀ i, DiscreteTerm R μ (ρ i) (θ i)) → ∀ b : ι → ℂ,
          (∫ g in R.cartanRegularConjugates 𝔥, f g * (∑ i, b i * θ i g) ∂μ) =
            (∑ i, if π.IsEquivalent (ρ i) then b i else 0) * z := by
  obtain ⟨f,z,hz,htest⟩ := hπ.exists_test ht
  refine ⟨f,z,hz,?_⟩
  intro ι _ ρ θ hρ b
  simp only [Finset.mul_sum,mul_left_comm (f _),Finset.sum_mul]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul,(htest _ _ (hρ i)).2]
    split <;> simp
  · exact fun i _ => ((htest _ _ (hρ i)).1.integrableOn).const_mul _

variable {κ : Type r} [Fintype κ] {τ : κ → HilbertRepresentation.{v,w} G}
  {ψ : κ → R.zeroGroup → ℂ}

include ht in
/-- Equality of weighted sums on the regular Cartan detects the total coefficient
of each equivalence class, allowing repeated terms. -/
theorem coefficient_eq (hπ : DiscreteTerm R μ π Θ)
    (hρ : ∀ i, DiscreteTerm R μ (ρ i) (θ i)) (hτ : ∀ j, DiscreteTerm R μ (τ j) (ψ j))
    (b : ι → ℂ) (d : κ → ℂ)
    (he : ∀ t : R.cartanSubgroup 𝔥, R.IsRegular (t : G) →
      (∑ i, b i * θ i t) = ∑ j, d j * ψ j t) :
    (∑ i, if π.IsEquivalent (ρ i) then b i else 0) =
      ∑ j, if π.IsEquivalent (τ j) then d j else 0 := by
  obtain ⟨f,z,hz,test⟩ := sum_test.{u,v,w,r} ht hπ
  apply mul_right_cancel₀ hz
  rw [← test ι ρ θ hρ b, ← test κ τ ψ hτ d]
  apply setIntegral_congr_fun (R.measurableSet_cartanRegularConjugates 𝔥)
  rintro _ ⟨x,t,hr,rfl⟩
  apply congrArg (f _ * ·)
  refine Eq.trans ?_ ((he t hr).trans ?_)
  · refine Finset.sum_congr rfl fun i _ => congrArg (b i * ·) ?_
    exact R.regularCharacterFunction_innerConj_eq R.isInnerType_of_connectedSpace x
      continuous_const (hρ i).character t hr
  · refine Finset.sum_congr rfl fun j _ => congrArg (d j * ·) ?_
    exact (R.regularCharacterFunction_innerConj_eq R.isInnerType_of_connectedSpace x
      continuous_const (hτ j).character t hr).symm

include ht in
/-- Each summand of an unweighted sum must occur in any weighted expansion of it
on the regular Cartan. -/
theorem exists_equivalent (hρ : ∀ i, DiscreteTerm R μ (ρ i) (θ i))
    (hτ : ∀ j, DiscreteTerm R μ (τ j) (ψ j)) (d : κ → ℂ)
    (he : ∀ t : R.cartanSubgroup 𝔥, R.IsRegular (t : G) →
      (∑ i, θ i t) = ∑ j, d j * ψ j t) (i : ι) :
    ∃ j, (ρ i).IsEquivalent (τ j) := by
  have heq := coefficient_eq ht (hρ i) hρ hτ (fun _ => 1) d (by simpa using he)
  by_contra! hn
  have hpos : 0 < (Finset.univ.filter fun k => (ρ i).IsEquivalent (ρ k)).card :=
    Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨ContinuousLinearEquiv.refl ℂ _, fun _ _ => rfl⟩⟩⟩
  simp only [hn, ite_false, Finset.sum_const_zero, Finset.sum_boole, Nat.cast_eq_zero] at heq
  exact hpos.ne' heq

end DiscreteTerm
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
