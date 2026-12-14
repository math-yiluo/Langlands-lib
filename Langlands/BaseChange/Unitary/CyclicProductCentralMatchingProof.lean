import Langlands.BaseChange.Unitary.CyclicProductCentralMatching
import Langlands.BaseChange.Unitary.CyclicProductClassMatchingProof
import Langlands.BaseChange.ExactNormTwistedMatching

/-! # Interchanging central averages and cyclic orbital integrals -/

noncomputable section

open MeasureTheory Topology Langlands.QuotientIntegration Langlands.TraceFormula
open scoped CompactlySupported NNReal Pointwise

namespace Langlands.BaseChange.Unitary

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    {A : Type*} [TopologicalSpace A] [T2Space A]

omit [T2Space G] [T2Space H] in
private theorem compact_translate_support {Q : Type*} [TopologicalSpace Q] [T2Space Q]
    {U : Q → H} (hU : IsClosedEmbedding U) {P : H → G} (hP : Continuous P)
    {B : Set G} (hB : IsCompact B) (hUB : ∀ q, P (U q) ∈ B)
    {s : A → G} (hs : IsClosedEmbedding s) {t : A → H} (ht : Continuous t)
    (he : ∀ a y, P (t a * y) = s a * P y) (φ : C_c(H, ℂ)) :
    HasCompactSupport (fun z : A × Q => φ (t z.1 * U z.2)) := by
  let S := tsupport φ
  have hS : IsCompact S := φ.hasCompactSupport
  let C := s ⁻¹' ((P '' S) * B⁻¹)
  have hC : IsCompact C := hs.isCompact_preimage ((hS.image hP).mul hB.inv)
  apply HasCompactSupport.of_support_subset_isCompact
    (hC.prod (hU.isCompact_preimage ((hC.image ht).inv.mul hS)))
  rintro ⟨a, q⟩ h
  have hy : t a * U q ∈ S := subset_tsupport φ h
  have ha : a ∈ C := by
    change s a ∈ (P '' S) * B⁻¹
    refine ⟨P (t a * U q), Set.mem_image_of_mem P hy, (P (U q))⁻¹,
      Set.inv_mem_inv.mpr (hUB q), ?_⟩
    rw [he]
    exact mul_inv_cancel_right _ _
  refine ⟨ha, ?_⟩
  change U q ∈ (t '' C)⁻¹ * S
  exact ⟨(t a)⁻¹, Set.inv_mem_inv.mpr (Set.mem_image_of_mem t ha), t a * U q, hy,
    inv_mul_cancel_left _ _⟩

omit [T2Space H] in
private def leftTest (x : H) (φ : C_c(H, ℂ)) : C_c(H, ℂ) :=
  ⟨⟨fun y => φ (x * y), φ.continuous.comp (continuous_const.mul continuous_id)⟩,
    φ.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft x)⟩

omit [T2Space G] in
private theorem orbital_average [SecondCountableTopology H] [LocallyCompactSpace H]
    [SecondCountableTopology A] [LocallyCompactSpace A] [MeasurableSpace A] [BorelSpace A]
    (ξ : Measure A) [IsFiniteMeasureOnCompacts ξ] (σ : H →* H) (δ : H)
    (ν : Measure (LeftQuotient (twistedCentralizer σ δ))) [IsFiniteMeasureOnCompacts ν]
    (hU : IsClosedEmbedding (twistedOrbitFunction σ δ id)) {P : H → G} (hP : Continuous P)
    {B : Set G} (hB : IsCompact B) (hUB : ∀ x, P (twistedConj σ x δ) ∈ B)
    {s : A → G} (hs : IsClosedEmbedding s) {t : A → H} (ht : Continuous t)
    (he : ∀ a y, P (t a * y) = s a * P y) (φ : C_c(H, ℂ)) :
    twistedOrbitalIntegral σ δ ν (fun y => ∫ a, φ (t a * y) ∂ξ) =
      ∫ a, twistedOrbitalIntegral σ δ ν (leftTest (t a) φ) ∂ξ := by
  let Z := twistedCentralizer σ δ
  let U := twistedOrbitFunction σ δ id
  let : T2Space (LeftQuotient Z) := hU.isEmbedding.t2Space
  let : SecondCountableTopology (LeftQuotient Z) :=
    (leftQuotient_isOpenQuotientMap Z).secondCountableTopology
  let : LocallyCompactSpace (LeftQuotient Z) := leftQuotient_locallyCompactSpace Z
  have hq : ∀ q, P (U q) ∈ B := by
    intro q
    induction q using Quotient.inductionOn with
    | h x => exact hUB x
  have hc : Continuous (fun z : A × LeftQuotient Z => φ (t z.1 * U z.2)) :=
    φ.continuous.comp ((ht.comp continuous_fst).mul (hU.continuous.comp continuous_snd))
  have hf : Integrable (Function.uncurry (fun a q => φ (t a * U q))) (ξ.prod ν) :=
    hc.integrable_of_hasCompactSupport (compact_translate_support hU hP hB hq hs ht he φ)
  have horb (f : H → ℂ) : twistedOrbitFunction σ δ f = fun q => f (U q) := by
    funext q
    induction q using Quotient.inductionOn with
    | h x => rfl
  simp only [twistedOrbitalIntegral, horb]
  exact (integral_integral_swap hf).symm

omit [T2Space H] [T2Space G] in
private theorem translate_matching [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H]
    [BorelSpace H] (μ : Measure G) [μ.IsMulLeftInvariant] (η : Measure H) [η.IsMulLeftInvariant]
    (P : H → G) (f : C_c(G, ℂ)) (φ : C_c(H, ℂ))
    (hmatch : ∀ q : C_c(G, ℂ), (∀ x y : G, q (y⁻¹ * x * y) = q x) →
      (∫ x, f x * q x ∂μ) = ∫ y, φ y * q (P y) ∂η)
    (s : G) (t : H) (hs : ∀ x, Commute s x) (ht : ∀ y, P (t * y) = s * P y)
    (q : C_c(G, ℂ)) (hq : ∀ x y : G, q (y⁻¹ * x * y) = q x) :
    (∫ x, leftTest s f x * q x ∂μ) = ∫ y, leftTest t φ y * q (P y) ∂η := by
  have he (x y : G) : leftTest s⁻¹ q (y⁻¹ * x * y) = leftTest s⁻¹ q x := by
    change q (s⁻¹ * (y⁻¹ * x * y)) = q (s⁻¹ * x)
    rw [← mul_assoc, ← mul_assoc, (hs y⁻¹).inv_left.eq, mul_assoc y⁻¹, hq]
  have hh := hmatch (leftTest s⁻¹ q) he
  change (∫ x, f x * q (s⁻¹ * x) ∂μ) = ∫ y, φ y * q (s⁻¹ * P y) ∂η at hh
  rw [← integral_mul_left_eq_self (μ := μ) (fun x => f x * q (s⁻¹ * x)) s,
    ← integral_mul_left_eq_self (μ := η) (fun y => φ y * q (s⁻¹ * P y)) t] at hh
  simp only [ht, inv_mul_cancel_left] at hh
  exact hh

set_option maxHeartbeats 800000 in
/-- The factor on the lower orbital integral is precisely the pushforward
factor for the parameter of the central average. -/
theorem cyclicProductCentralMatching : CyclicProductCentralMatching := by
  intro G H K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ μ _ _ η _ _ ρ _ _
    j hj horb m κ σ hshift hwrap hσ f φ hmatch δ
  dsimp only
  intro μC _ _ μZ _ _ νC νZ hC hZ he A _ _ _ _ _ _ ξ _ d r s t hr hd hs hcen ht hp
  let P := fun y : H => (List.ofFn (κ y)).prod
  let β := P δ
  let τ := MonoidHom.id G
  have hP : Continuous P := (splitProductFiberChart m (G := G)).symm.continuous.fst.comp
    κ.continuous
  let B := Set.range fun x : G => twistedConj τ x β
  have hB : IsCompact B := by
    have hb : B = Set.range (fun k : K => (j k)⁻¹ * β * j k) := by
      ext z
      constructor
      · rintro ⟨x, rfl⟩
        obtain ⟨k, hk⟩ := horb β x
        exact ⟨k, hk.symm⟩
      · rintro ⟨k, rfl⟩
        exact ⟨j k, rfl⟩
    rw [hb]
    exact isCompact_range (by fun_prop)
  have hU : IsClosedEmbedding (twistedOrbitFunction τ β id) :=
    isClosedEmbedding_twistedOrbitFunction_id τ continuous_id β hB.isClosed
  have hV := isClosedEmbedding_twistedOrbitFunction_cyclicProduct κ σ τ hshift hwrap δ hU
  have hVB (x : H) : P (twistedConj σ x δ) ∈ B :=
    ⟨κ x 0, (orderedProduct_twistedConj κ σ τ hshift hwrap δ x).symm⟩
  let : νC.Regular := hC.regular
  let : νZ.Regular := hZ.regular
  rw [orbital_average ξ σ δ νC hV hP hB hVB (hs.comp hr) ht hp φ,
    orbital_average ξ τ β νZ hU continuous_id hB (fun x => ⟨x, rfl⟩)
      hs hs.continuous (fun _ _ => rfl) f]
  let F := fun a => twistedOrbitalIntegral τ β νZ (leftTest (s a) f)
  change _ = d • ∫ a, F a ∂ξ
  rw [← integral_smul_nnreal_measure, ← hd, hr.integral_map F]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun a => cyclicProductClassMatching μ η ρ j hj horb κ σ
    hshift hwrap hσ (leftTest (s (r a)) f) (leftTest (t a) φ)
    (translate_matching μ η P f φ hmatch _ _ (hcen (r a)) (hp a)) δ μC μZ νC νZ hC hZ he

end Langlands.BaseChange.Unitary
