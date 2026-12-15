import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerFiniteExpansionProof
import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerCompatibilityProof
import Langlands.Covering.KazhdanPatterson.KPPlaceSetTorusCosets

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField Langlands.Analysis.Meromorphic
open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold _root_.Topology

attribute [local instance] trivialCoefficientAction

universe u v w

section Correction

variable {K : Type u} [Field K] [NumberField K]

/-- The correction factor `T(S)` is nonzero because each finite place contributes a product
of geometric sums
`1 + q⁻¹ + ⋯ + q^{-k}` of a nonnegative real number `q⁻¹`. -/
theorem kpWhittakerCorrection_ne_zero (r : ℕ) (S : Finset (KTheory.NumberFieldPlace K)) :
    kpWhittakerCorrection (K := K) r S ≠ 0 := by
  unfold kpWhittakerCorrection
  refine Finset.prod_ne_zero_iff.2 fun v _ => ?_
  rcases v with P | w
  · simp only [Sum.elim_inl]
    refine Finset.prod_ne_zero_iff.2 fun k _ => ?_
    have hx : (0 : ℝ) ≤ ((Ideal.absNorm P.asIdeal : ℝ))⁻¹ := by positivity
    have hpos := geom_sum_pos hx (Nat.succ_ne_zero k)
    have hcast : (∑ j ∈ Finset.range (k + 1), ((Ideal.absNorm P.asIdeal : ℂ)⁻¹) ^ j) =
        ((∑ j ∈ Finset.range (k + 1), ((Ideal.absNorm P.asIdeal : ℝ)⁻¹) ^ j : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast]
    exact_mod_cast hpos.ne'
  · simp

end Correction

section Subgroups

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

/-- Every element of a restricted product of local subgroups lies in `G̃_𝔸(S)` for some finite
set `S` of places. -/
theorem exists_mem_kpPlaceSetCover {H : ∀ v, Subgroup (D.localCocycle v).Extension}
    {h : D.cocycle.Extension} (hh : h ∈ kpAdelicLocalProduct D H) :
    ∃ S, h ∈ kpPlaceSetCover D S := by
  classical
  obtain ⟨x, -, rfl⟩ := Subgroup.mem_map.1 hh
  have hfin := Filter.eventually_cofinite.1 x.2
  refine ⟨hfin.toFinset, ?_⟩
  unfold kpPlaceSetCover kpAdelicLocalProduct
  refine Subgroup.mem_map.2 ⟨x, ?_, rfl⟩
  show ∀ v, x v ∈ (if v ∈ hfin.toFinset then ⊤ else D.liftedLevel v)
  intro v
  by_cases hv : v ∈ hfin.toFinset
  · simp only [hv, ↓reduceIte]
    exact Subgroup.mem_top _
  · simp only [hv, ↓reduceIte]
    by_contra hxv
    exact hv ((Set.Finite.mem_toFinset hfin).2 hxv)

end Subgroups

section Reduction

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

/-- The finite expansions and their compatibility in `S` give the limit formula by taking
`C(η) = c_S(η) T(S)` for any large `S` with `η ∈ G̃_𝔸(S)`. -/
theorem kpThetaWhittakerProperties_of_expansion
    (hE : KPThetaWhittakerExpansionProperties D c hOpen hπ hA σ hσ ε μ)
    (hC : KPThetaWhittakerCompatibilityProperties D c hOpen hπ hA σ hσ ε μ) :
    KPThetaWhittakerProperties D c hOpen hπ hA σ hσ ε μ := by
  classical
  intro ω l hω hl hexc χ hχ Λ hΛ Eis U hEis hmer θ hθ H hH hc hB ω' hω' ψ hψc hψK hψ
  obtain ⟨S₁, hS₁⟩ :=
    hE ω l hω hl hexc χ hχ Λ hΛ Eis U hEis hmer θ hθ H hH hc hB ω' hω' ψ hψc hψK hψ
  obtain ⟨S₂, hS₂⟩ :=
    hC ω l hω hl hexc χ hχ Λ hΛ Eis U hEis hmer θ hθ H hH hc hB ω' hω' ψ hψc hψK hψ
  set S₀ := S₁ ∪ S₂ with hS₀
  have hS₀₁ : S₁ ⊆ S₀ := Finset.subset_union_left
  have hS₀₂ : S₂ ⊆ S₀ := Finset.subset_union_right
  set T : Finset (KTheory.NumberFieldPlace K) → ℂ := kpWhittakerCorrection r with hT
  -- coefficient functions at the sets of places containing `S₀`
  let cS : Finset (KTheory.NumberFieldPlace K) → D.cocycle.Extension → ℂ := fun S =>
    if hS : S₀ ⊆ S then (hS₁ S (hS₀₁.trans hS)).choose else 0
  have hcS : ∀ S, S₀ ⊆ S →
      IsKPThetaWhittakerCoefficientAt D c hOpen hπ hA σ hσ μ ω θ H hB ω' ψ S (cS S) := by
    intro S hS
    simp only [cS, hS, ↓reduceDIte]
    exact (hS₁ S (hS₀₁.trans hS)).choose_spec
  -- `c_S(η) T(S)` does not depend on `S ⊇ S₀` with `η ∈ G̃_𝔸(S)`
  have key : ∀ S S', S₀ ⊆ S → S₀ ⊆ S' → ∀ η, η ∈ kpPlaceSetCover D S →
      η ∈ kpPlaceSetCover D S' → cS S η * T S = cS S' η * T S' := by
    intro S S' hS hS' η hηS hηS'
    have hU : S₀ ⊆ S ∪ S' := hS.trans Finset.subset_union_left
    by_cases hη : η ∈ kpAdelicTorusPreimage D
    · have e1 := hS₂ S (S ∪ S') (hS₀₂.trans hS) Finset.subset_union_left (cS S) (cS (S ∪ S'))
        (hcS S hS) (hcS _ hU) η ⟨hη, hηS⟩
      have e2 := hS₂ S' (S ∪ S') (hS₀₂.trans hS') Finset.subset_union_right (cS S')
        (cS (S ∪ S')) (hcS S' hS') (hcS _ hU) η ⟨hη, hηS'⟩
      rw [e1, e2]
    · rw [(hcS S hS).1 η fun h => hη h.1, (hcS S' hS').1 η fun h => hη h.1]
      simp
  let C : D.cocycle.Extension → ℂ := fun η =>
    if h : ∃ S, η ∈ kpPlaceSetCover D S then
      cS (S₀ ∪ h.choose) η * T (S₀ ∪ h.choose) else 0
  have hCval : ∀ S, S₀ ⊆ S → ∀ η, η ∈ kpPlaceSetCover D S → C η = cS S η * T S := by
    intro S hS η hηS
    have h : ∃ S, η ∈ kpPlaceSetCover D S := ⟨S, hηS⟩
    simp only [C, h, ↓reduceDIte]
    exact key _ S Finset.subset_union_left hS η
      (kpPlaceSetCover_mono D Finset.subset_union_right h.choose_spec) hηS
  refine ⟨C, ?_, ?_⟩
  · -- the transformation law
    intro h η hη
    obtain ⟨Sh, hSh⟩ := exists_mem_kpPlaceSetCover D h.2
    by_cases hex : ∃ S, η ∈ kpPlaceSetCover D S
    · obtain ⟨Sη, hSη⟩ := hex
      set S := S₀ ∪ (Sh ∪ Sη) with hSdef
      have hS : S₀ ⊆ S := Finset.subset_union_left
      have hhS : (h : D.cocycle.Extension) ∈ kpPlaceSetCover D S :=
        kpPlaceSetCover_mono D (Finset.subset_union_left.trans Finset.subset_union_right) hSh
      have hηS : η ∈ kpPlaceSetCover D S :=
        kpPlaceSetCover_mono D (Finset.subset_union_right.trans Finset.subset_union_right) hSη
      rw [hCval S hS _ ((kpPlaceSetCover D S).mul_mem hhS hηS), hCval S hS η hηS,
        (hcS S hS).2.1 h η hhS ⟨hη, hηS⟩]
      ring
    · have hex' : ¬ ∃ S, (h : D.cocycle.Extension) * η ∈ kpPlaceSetCover D S := by
        rintro ⟨S', hS'⟩
        refine hex ⟨Sh ∪ S', ?_⟩
        have h1 := kpPlaceSetCover_mono D (Finset.subset_union_left (s₂ := S')) hSh
        have h2 := kpPlaceSetCover_mono D (Finset.subset_union_right (s₁ := Sh)) hS'
        simpa using (kpPlaceSetCover D (Sh ∪ S')).mul_mem
          ((kpPlaceSetCover D (Sh ∪ S')).inv_mem h1) h2
      simp only [C, hex, hex', ↓reduceDIte, mul_zero]
  · -- the limit is eventually constant
    intro f₀ hf₀ f hf hff₀ hF
    obtain ⟨F, hF1, hFf⟩ := hF
    have hfin := Filter.eventually_cofinite.1 hF1
    have hlev : letI := D.adelicTopology
        HasFiniteLevel (kpNumberFieldAdelicProjection D) f := by
      let := D.adelicTopology
      exact ((mem_borelInducedFunctions _ _ _ _ _ f).mp hf).2.2.1
    obtain ⟨Sf, hSf⟩ := D.exists_finset_forall_mem_liftedLevelAway_mul_eq_of_hasFiniteLevel hlev
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (S₀ ∪ hfin.toFinset ∪ Sf)] with S hS
    have hS0 : S₀ ⊆ S := (Finset.subset_union_left.trans Finset.subset_union_left).trans hS
    have hSfS : Sf ⊆ S := Finset.subset_union_right.trans hS
    have hFS : ∀ v ∉ S, ∀ k ∈ D.liftedLevel v, F v k = 1 := by
      intro v hv
      by_contra hne
      exact hv (hS (Finset.mem_union_left _ (Finset.mem_union_right _ (by simpa using hne))))
    have hinv : ∀ y ∈ D.liftedLevelAway (S : Set (KTheory.NumberFieldPlace K)),
        ∀ g : D.cocycle.Extension, f (g * y) = f g := by
      intro y hy g
      obtain ⟨x, hx, h1, rfl⟩ := D.mem_liftedLevelAway_iff.mp hy
      exact hSf _ (D.mem_liftedLevelAway_iff.mpr
        ⟨x, hx, fun v hv => h1 v (Finset.mem_coe.mpr (hSfS (Finset.mem_coe.mp hv))), rfl⟩) g
    have hexp := (hcS S hS0).2.2 f₀ hf₀ f hf hff₀ ⟨F, hFS, hFf⟩ hinv
    rw [hexp]
    have hterm : ∀ q : Quotient (QuotientGroup.rightRel
        ((kpAdelicLocalProduct D H ⊓ kpPlaceSetCover D S).subgroupOf
          (kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D S))),
        C (Quotient.out q).1 *
          (letI := D.adelicTopology;
           kpPlaceSetWhittakerIntegral
            (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ ψ
            (kpPlaceSetCover D S : Set D.cocycle.Extension) f (Quotient.out q).1) =
        T S * (cS S (Quotient.out q).1 *
          (letI := D.adelicTopology;
           kpPlaceSetWhittakerIntegral
            (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ ψ
            (kpPlaceSetCover D S : Set D.cocycle.Extension) f (Quotient.out q).1)) := by
      intro q
      rw [hCval S hS0 _ (Quotient.out q).2.2]
      ring
    rw [finsum_congr hterm, ← mul_finsum, ← mul_assoc, inv_mul_cancel₀
      (kpWhittakerCorrection_ne_zero r S), one_mul]

end Reduction

/-- The limit formula of Theorem II.2.2 follows from the finite expansions and their compatibility
in `S` on the number field cover. -/
theorem kpThetaWhittakerStatement_of_expansion (hE : KPThetaWhittakerExpansionStatement.{u})
    (hC : KPThetaWhittakerCompatibilityStatement.{u}) : KPThetaWhittakerStatement.{u} := by
  intro K _ _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε μ hε hμ
  exact kpThetaWhittakerProperties_of_expansion _ c hOpen hπ _ _ _ ε μ
    (hE K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε μ hε hμ)
    (hC K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε μ hε hμ)

/-- Kazhdan–Patterson, Theorem II.2.2, with the normalization of the Corrections.
The normalized sums eventually equal the Whittaker coefficient of the exceptional form. -/
theorem kpThetaWhittakerStatement : KPThetaWhittakerStatement.{u} :=
  kpThetaWhittakerStatement_of_expansion kpThetaWhittakerExpansion kpThetaWhittakerCompatibility

end Langlands.KazhdanPatterson
