import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerPlaceSplittingStatement
import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerPlaceCorrectionStatement

/-!
# The fibre identity from the splitting and the Corrections identity

This module proves that the splitting `KPThetaWhittakerPlaceSplittingStatement` of the Jacquet
integral at an added place and the Corrections identity `KPThetaWhittakerPlaceCorrectionStatement`
together imply the fibre identity `KPThetaWhittakerPlaceFibreStatement` of the coefficient functions
of Kazhdan and Patterson (*Metaplectic forms*, p. 119, as corrected on p. 419 of their
*Corrections*).

* `finsum_mul_eq_mul_of_forall_eq_mul`: the algebra of the step: if `Λ'(i) = L J(i)` for every `i`
  and `∑ᶠ i, c(i) J(i) = T c₀`, then `∑ᶠ i, c(i) Λ'(i) = T c₀ L`; no finiteness is needed, since
  `ℂ` has no zero divisors (`mul_finsum`);
* `kpThetaWhittakerPlaceFibreProperties_of_splitting` and
  `kpThetaWhittakerPlaceFibreStatement_of_splitting`: the reduction.

Take `S₀` the union of the sets `S₀` of the two statements and of the finitely many places outside
`kpNumberFieldTamePlaces n` (`eventually_kpNumberFieldTamePlaces`). A place `v ∉ S₀` is then a
finite place, at which `exists_isKPPlaceHaar` gives a Haar measure `μ_v` on `K_v` with
`μ_v(𝒪_v) = 1`. The splitting rewrites each `Λ_{S ∪ {v}}(η ι_v(u), f)` of the fibre sum as
`Λ_S(η, f) J_v(u)`, the factor `Λ_S(η, f)` comes out of the sum, and the Corrections identity
evaluates the remaining sum `∑_u c_{S ∪ {v}}(η ι_v(u)) J_v(u)` as `T_v c_{S ∪ {v}}(η)`.
-/

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField Langlands.Analysis.Meromorphic
open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u v w

/-- If `Λ'(i) = L J(i)` for every `i` and `∑ᶠ i, c(i) J(i) = T c₀`, then
`∑ᶠ i, c(i) Λ'(i) = T c₀ L`. -/
theorem finsum_mul_eq_mul_of_forall_eq_mul {ι : Type*} (c Λ' J : ι → ℂ) (L T c₀ : ℂ)
    (h₁ : ∀ i, Λ' i = L * J i) (h₂ : ∑ᶠ i, c i * J i = T * c₀) :
    ∑ᶠ i, c i * Λ' i = T * c₀ * L := by
  simp_rw [h₁, mul_left_comm (c _) L]
  rw [← mul_finsum, h₂, mul_comm]

section PlaceFibre

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {n : ℕ} [NeZero n]
  {r : ℕ} {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ε : A →* ℂˣ) (μ : @Measure (Adeles K) (borel (Adeles K)))


/-- The splitting of the Jacquet integral at an added place and the Corrections identity imply the
fibre identity, on the cover given by `D`. -/
theorem kpThetaWhittakerPlaceFibreProperties_of_splitting
    (hsplit : KPThetaWhittakerPlaceSplittingProperties D c hOpen hπ hA σ hσ ε μ)
    (hcorr : KPThetaWhittakerPlaceCorrectionProperties D c hOpen hπ hA σ hσ ε μ) :
    KPThetaWhittakerPlaceFibreProperties D c hOpen hπ hA σ hσ ε μ := by
  classical
  intro ω l hω hl hex χ hχ Λ hΛ Eis U hEis hmero θ hθ H hH hc hB ω' hω' ψ hψc hψK hψ1
  obtain ⟨S₁, hS₁⟩ := hsplit ω hω H hH hc hB ω' hω' ψ hψc hψK hψ1
  obtain ⟨S₂, hS₂⟩ :=
    hcorr ω l hω hl hex χ hχ Λ hΛ Eis U hEis hmero θ hθ H hH hc hB ω' hω' ψ hψc hψK hψ1
  have hfin := eventually_cofinite.mp (eventually_kpNumberFieldTamePlaces (K := K) n)
  refine ⟨S₁ ∪ S₂ ∪ hfin.toFinset, fun S hS v hv cS' hcS' f hf hpure η hη => ?_⟩
  have hvT : v ∈ kpNumberFieldTamePlaces (K := K) n := by
    by_contra h
    exact hv (hS (Finset.mem_union_right _ (hfin.mem_toFinset.mpr h)))
  obtain ⟨w, rfl⟩ : ∃ w, v = Sum.inl w := by
    rcases v with w | w
    · exact ⟨w, rfl⟩
    · exact (show False from hvT).elim
  obtain ⟨μv, hμv⟩ := exists_isKPPlaceHaar (K := K) w
  have h₁ := hS₁ S ((Finset.subset_union_left.trans Finset.subset_union_left).trans hS) _ hv μv hμv
    f hf hpure η hη
  have h₂ := hS₂ S ((Finset.subset_union_right.trans Finset.subset_union_left).trans hS) _ hv cS'
    hcS' μv hμv η hη
  exact finsum_mul_eq_mul_of_forall_eq_mul _ _ _ _ _ _ (fun x => h₁ _) h₂

end PlaceFibre

/-- The splitting `KPThetaWhittakerPlaceSplittingStatement` and the Corrections identity
`KPThetaWhittakerPlaceCorrectionStatement` imply the fibre identity
`KPThetaWhittakerPlaceFibreStatement`. -/
theorem kpThetaWhittakerPlaceFibreStatement_of_splitting
    (hsplit : KPThetaWhittakerPlaceSplittingStatement.{u})
    (hcorr : KPThetaWhittakerPlaceCorrectionStatement.{u}) :
    KPThetaWhittakerPlaceFibreStatement.{u} := by
  intro K _ _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε μ hε hμ
  exact kpThetaWhittakerPlaceFibreProperties_of_splitting _ _ _ _ _ _ _ _ _
    (hsplit K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε μ hε hμ)
    (hcorr K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε μ hε hμ)

end Langlands.KazhdanPatterson
