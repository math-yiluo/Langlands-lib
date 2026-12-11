import Langlands.Shimura.Unitary.HarrisClozelAbstractStableMatching
import Langlands.BaseChange.TwistedOrbitalEquiv

/-! # Stable fibre matching under isomorphisms of local data

Let `eG : G ≃ₜ* G₂` and `eH : H ≃ₜ* H₂` be isomorphisms of topological groups carrying the local
data `(θ, p, j)` to `(θ₂, p₂, j₂)`. Stable matching of `φ₂ ∘ eG` and `f₂ ∘ eH` for the first data
gives stable matching of `φ₂` and `f₂` for the second data with the image measures. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open CategoryTheory Topology MeasureTheory MeasureTheory.Measure
open Langlands.TraceFormula Langlands.QuotientIntegration Langlands.Shimura.KottwitzLocal
open Langlands.BaseChange
open scoped NNReal ENNReal

namespace Langlands.Shimura.HarrisClozel

attribute [local instance high] leftQuotientBorel
attribute [local instance] leftQuotientBorelSpace subgroupBorelSpace' subgroupSecondCountable'
  QuotientIntegration.isMulRightInvariant_map

/-- Carrying a right-invariant measure along an equality of subgroups keeps right invariance. -/
local instance instIsMulRightInvariantTransportMap {G : Type*} [Group G]
    [TopologicalSpace G] [MeasurableSpace G] {H H' : Subgroup G} (h : H' = H) (m0 : Measure H)
    [m0.IsMulRightInvariant] : (transportOrbitSubgroupMeasure h m0).IsMulRightInvariant :=
  transportOrbitSubgroupMeasure_isMulRightInvariant h m0

section Sets

variable {G : Type*} [Group G] {G₂ : Type*} [Group G₂]

/-- Representatives of the twisted classes of `X` carried along an intertwining isomorphism to
representatives of the twisted classes of a set `X₂` with `x ∈ X ↔ e x ∈ X₂`. -/
def mapConjugacyRepresentatives (e : G ≃* G₂) {θ : G →* G} {θ₂ : G₂ →* G₂}
    (he : ∀ x, e (θ x) = θ₂ (e x)) {X : Set G} {X₂ : Set G₂} (hX : ∀ x, x ∈ X ↔ e x ∈ X₂)
    (r : ConjugacyRepresentatives θ X) : ConjugacyRepresentatives θ₂ X₂ where
  count := r.count
  rep k := ⟨e (r.rep k), (hX _).1 (r.rep k).2⟩
  covers x := by
    obtain ⟨k, g, -, hg⟩ := r.covers ⟨e.symm x, (hX _).2 (by rw [e.apply_symm_apply]; exact x.2)⟩
    refine ⟨k, e g, Subgroup.mem_top _, ?_⟩
    have h := congrArg e hg
    simp only [map_mul, map_inv, he, e.apply_symm_apply] at h
    exact h
  distinct k k' h := by
    obtain ⟨g, -, hg⟩ := h
    refine r.distinct k k' ⟨e.symm g, Subgroup.mem_top _, ?_⟩
    apply e.injective
    simp only [map_mul, map_inv, he, e.apply_symm_apply] at hg ⊢
    exact hg

@[simp] theorem mapConjugacyRepresentatives_count (e : G ≃* G₂) {θ : G →* G} {θ₂ : G₂ →* G₂}
    (he : ∀ x, e (θ x) = θ₂ (e x)) {X : Set G} {X₂ : Set G₂} (hX : ∀ x, x ∈ X ↔ e x ∈ X₂)
    (r : ConjugacyRepresentatives θ X) : (mapConjugacyRepresentatives e he hX r).count = r.count :=
  rfl

@[simp] theorem mapConjugacyRepresentatives_rep (e : G ≃* G₂) {θ : G →* G} {θ₂ : G₂ →* G₂}
    (he : ∀ x, e (θ x) = θ₂ (e x)) {X : Set G} {X₂ : Set G₂} (hX : ∀ x, x ∈ X ↔ e x ∈ X₂)
    (r : ConjugacyRepresentatives θ X) (k : Fin r.count) :
    ((mapConjugacyRepresentatives e he hX r).rep k : G₂) = e (r.rep k) :=
  rfl

/-- An intertwining isomorphism carries the twisted norm fibre of `p` onto that of `e p`. -/
theorem mem_twistedNormFibre_map_iff (e : G ≃* G₂) {θ : G →* G} {θ₂ : G₂ →* G₂}
    (he : ∀ x, e (θ x) = θ₂ (e x)) {p : G} {p₂ : G₂} (hp : e p = p₂) (y : G) :
    y ∈ twistedNormFibre θ p ↔ e y ∈ twistedNormFibre θ₂ p₂ := by
  change y * θ y = p ↔ e y * θ₂ (e y) = p₂
  rw [← he, ← map_mul, ← hp, e.injective.eq_iff]

variable {H : Type*} [Group H] {H₂ : Type*} [Group H₂]

/-- Compatible isomorphisms carry the points of `H` conjugate to `p` onto those of `H₂`
conjugate to `p₂`. -/
theorem mem_conjugateStableSet_map_iff (eG : G ≃* G₂) (eH : H ≃* H₂) {j : H →* G}
    {j₂ : H₂ →* G₂} (hje : ∀ u, eG (j u) = j₂ (eH u)) {p : G} {p₂ : G₂} (hp : eG p = p₂)
    (u : H) : u ∈ conjugateStableSet j p ↔ eH u ∈ conjugateStableSet j₂ p₂ := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨eG g, ?_⟩
    rw [← hje, hg, ← hp, map_mul, map_mul, map_inv]
  · rintro ⟨g, hg⟩
    refine ⟨eG.symm g, ?_⟩
    apply eG.injective
    rw [hje, hg, ← hp, map_mul, map_mul, map_inv, eG.apply_symm_apply]

/-- Representatives of the twisted classes of the fibre of `p`, carried to the fibre of `p₂`. -/
def mapFibreRepresentatives (e : G ≃* G₂) {θ : G →* G} {θ₂ : G₂ →* G₂}
    (he : ∀ x, e (θ x) = θ₂ (e x)) {p : G} {p₂ : G₂} (hp : e p = p₂)
    (rD : ConjugacyRepresentatives θ (twistedNormFibre θ p)) :
    ConjugacyRepresentatives θ₂ (twistedNormFibre θ₂ p₂) :=
  mapConjugacyRepresentatives e he (mem_twistedNormFibre_map_iff e he hp) rD

/-- Representatives of the conjugacy classes of `conjugateStableSet j p`, carried to
`conjugateStableSet j₂ p₂`. -/
def mapStableRepresentatives (eG : G ≃* G₂) (eH : H ≃* H₂) {j : H →* G} {j₂ : H₂ →* G₂}
    (hje : ∀ u, eG (j u) = j₂ (eH u)) {p : G} {p₂ : G₂} (hp : eG p = p₂)
    (rU : ConjugacyRepresentatives (MonoidHom.id H) (conjugateStableSet j p)) :
    ConjugacyRepresentatives (MonoidHom.id H₂) (conjugateStableSet j₂ p₂) :=
  mapConjugacyRepresentatives eH (fun _ => rfl) (mem_conjugateStableSet_map_iff eG eH hje hp) rU

/-- The conjugating elements of the carried representatives. -/
theorem mapStableRepresentatives_conj (eG : G ≃* G₂) (eH : H ≃* H₂) {j : H →* G}
    {j₂ : H₂ →* G₂} (hje : ∀ u, eG (j u) = j₂ (eH u)) {p : G} {p₂ : G₂} (hp : eG p = p₂)
    (rU : ConjugacyRepresentatives (MonoidHom.id H) (conjugateStableSet j p))
    (gU : Fin rU.count → G) (hgU : ∀ l, j (rU.rep l : H) = (gU l)⁻¹ * p * gU l)
    (l : Fin (mapStableRepresentatives eG eH hje hp rU).count) :
    j₂ ((mapStableRepresentatives eG eH hje hp rU).rep l : H₂) =
      (eG (gU l))⁻¹ * p₂ * eG (gU l) := by
  change j₂ (eH (rU.rep l)) = _
  rw [← hje, hgU, ← hp, map_mul, map_mul, map_inv]

end Sets

section Matching

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G]
  {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H]
  [BorelSpace H]
  {G₂ : Type*} [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂] [MeasurableSpace G₂]
  [BorelSpace G₂]
  {H₂ : Type*} [Group H₂] [TopologicalSpace H₂] [IsTopologicalGroup H₂] [MeasurableSpace H₂]
  [BorelSpace H₂]
  {θ : G →* G} {p : G} {j : H →* G} {θ₂ : G₂ →* G₂} {p₂ : G₂} {j₂ : H₂ →* G₂}

/-- **Transport of stable matching.** Let `eG : G ≃ₜ* G₂` and `eH : H ≃ₜ* H₂` carry `θ`, `p`,
`j` to `θ₂`, `p₂`, `j₂`. If `φ₂ ∘ eG` and `f₂ ∘ eH` match stably for the first data with the
measures `mG`, `mG'`, then `φ₂` and `f₂` match stably for the second data with the image
measures, the image base point, the image representatives and the image conjugating elements. -/
theorem IsStableFibreMatching.map (eG : G ≃ₜ* G₂) (eH : H ≃ₜ* H₂)
    (hθe : ∀ x, eG (θ x) = θ₂ (eG x)) (hpe : eG p = p₂) (hje : ∀ u, eG (j u) = j₂ (eH u))
    {hθ : ∀ c, θ (θ c) = c} {hp : θ p = p}
    {hC : ∀ c d : G, Commute c p → Commute d p → Commute c d} {hj : IsEmbedding j}
    {hrange : ∀ c, θ c = c → ∃ u, j u = c} {hjθ : ∀ u, θ (j u) = j u}
    (hθ₂ : ∀ c, θ₂ (θ₂ c) = c) (hp₂ : θ₂ p₂ = p₂)
    (hC₂ : ∀ c d : G₂, Commute c p₂ → Commute d p₂ → Commute c d) (hj₂ : IsEmbedding j₂)
    (hrange₂ : ∀ c, θ₂ c = c → ∃ u, j₂ u = c) (hjθ₂ : ∀ u, θ₂ (j₂ u) = j₂ u)
    {y₀ : G} {hy₀ : y₀ ∈ twistedNormFibre θ p}
    {rD : ConjugacyRepresentatives θ (twistedNormFibre θ p)}
    {rU : ConjugacyRepresentatives (MonoidHom.id H) (conjugateStableSet j p)}
    {gU : Fin rU.count → G} {hgU : ∀ l, j (rU.rep l : H) = (gU l)⁻¹ * p * gU l}
    {mG : Measure G} {mG' : Measure H} {φ₂ : G₂ → ℂ} {f₂ : H₂ → ℂ}
    (h : IsStableFibreMatching hθ hp hC hj hrange hjθ hy₀ rD rU gU hgU mG mG' (φ₂ ∘ eG)
      (f₂ ∘ eH)) :
    IsStableFibreMatching hθ₂ hp₂ hC₂ hj₂ hrange₂ hjθ₂
      ((mem_twistedNormFibre_map_iff eG.toMulEquiv hθe hpe y₀).1 hy₀)
      (mapFibreRepresentatives eG.toMulEquiv hθe hpe rD)
      (mapStableRepresentatives eG.toMulEquiv eH.toMulEquiv hje hpe rU) (fun l => eG (gU l))
      (mapStableRepresentatives_conj eG.toMulEquiv eH.toMulEquiv hje hpe rU gU hgU)
      (Measure.map eG mG) (Measure.map eH mG') φ₂ f₂ := by
  classical
  intro mC₂ _ _ ν₂ ν₂' hν₂ hν₂'
  have hy₂ := (mem_twistedNormFibre_map_iff eG.toMulEquiv hθe hpe y₀).1 hy₀
  let e₀ := twistedCentralizerEquiv eG θ θ₂ hθe y₀
  let mC : Measure (twistedCentralizer θ y₀) := Measure.map e₀.symm mC₂
  have _ : mC.IsHaarMeasure := e₀.symm.isHaarMeasure_map mC₂
  have _ : mC.IsMulRightInvariant := isMulRightInvariant_map e₀.symm mC₂
  let eQ : ∀ k : Fin rD.count, LeftQuotient (twistedCentralizer θ (rD.rep k : G)) ≃ₜ
      LeftQuotient (twistedCentralizer θ₂ (eG (rD.rep k : G))) :=
    fun k => twistedOrbitQuotientEquiv eG θ θ₂ hθe (rD.rep k : G)
  let eQ' : ∀ l : Fin rU.count, LeftQuotient (twistedCentralizer (MonoidHom.id H) (rU.rep l : H)) ≃ₜ
      LeftQuotient (twistedCentralizer (MonoidHom.id H₂) (eH (rU.rep l : H))) :=
    fun l => twistedOrbitQuotientEquiv eH (MonoidHom.id H) (MonoidHom.id H₂) (fun _ => rfl)
      (rU.rep l : H)
  let ν : ∀ k : Fin rD.count, Measure (LeftQuotient (twistedCentralizer θ (rD.rep k : G))) :=
    fun k => Measure.map (eQ k).symm (ν₂ k)
  let ν' : ∀ l : Fin rU.count,
      Measure (LeftQuotient (twistedCentralizer (MonoidHom.id H) (rU.rep l : H))) :=
    fun l => Measure.map (eQ' l).symm (ν₂' l)
  have hback (k : Fin rD.count) : Measure.map (eQ k) (ν k) = ν₂ k := by
    change Measure.map (eQ k) (Measure.map (eQ k).symm (ν₂ k)) = ν₂ k
    rw [Measure.map_map (eQ k).continuous.measurable (eQ k).symm.continuous.measurable,
      Homeomorph.self_comp_symm, Measure.map_id]
  have hback' (l : Fin rU.count) : Measure.map (eQ' l) (ν' l) = ν₂' l := by
    change Measure.map (eQ' l) (Measure.map (eQ' l).symm (ν₂' l)) = ν₂' l
    rw [Measure.map_map (eQ' l).continuous.measurable (eQ' l).symm.continuous.measurable,
      Homeomorph.self_comp_symm, Measure.map_id]
  have hmG : Measure.map eG.symm (Measure.map eG mG) = mG := by
    rw [Measure.map_map (map_continuous eG.symm).measurable (map_continuous eG).measurable]
    have h1 : (⇑eG.symm ∘ ⇑eG) = id := funext eG.symm_apply_apply
    rw [h1, Measure.map_id]
  have hmG' : Measure.map eH.symm (Measure.map eH mG') = mG' := by
    rw [Measure.map_map (map_continuous eH.symm).measurable (map_continuous eH).measurable]
    have h1 : (⇑eH.symm ∘ ⇑eH) = id := funext eH.symm_apply_apply
    rw [h1, Measure.map_id]
  have key := h mC ν ν' ?_ ?_
  · refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_)
      (key.trans (Finset.sum_congr rfl fun l _ => ?_))
    · calc _ = twistedOrbitalIntegral θ₂ (eG (rD.rep k : G)) (Measure.map (eQ k) (ν k)) φ₂ :=
            congrArg (fun m => twistedOrbitalIntegral θ₂ (eG (rD.rep k : G)) m φ₂) (hback k).symm
        _ = _ := (integrable_and_twistedOrbitalIntegral_map_equiv eG θ θ₂ hθe (rD.rep k : G)
            (ν k) φ₂).2
    · calc _ = twistedOrbitalIntegral (MonoidHom.id H₂) (eH (rU.rep l : H))
              (Measure.map (eQ' l) (ν' l)) f₂ :=
            ((integrable_and_twistedOrbitalIntegral_map_equiv eH (MonoidHom.id H)
              (MonoidHom.id H₂) (fun _ => rfl) (rU.rep l : H) (ν' l) f₂).2).symm
        _ = _ := congrArg (fun m => twistedOrbitalIntegral (MonoidHom.id H₂) (eH (rU.rep l : H))
              m f₂) (hback' l)
  · intro k
    have hc := isCompatible_map_equiv eG.symm (twistedCentralizer θ₂ (eG (rD.rep k : G)))
      (twistedCentralizer θ (rD.rep k : G))
      (twistedCentralizerEquiv eG θ θ₂ hθe (rD.rep k : G)).symm (fun _ => rfl) (eQ k).symm
      (fun x => (eQ k).symm_apply_eq.2 (by
        rw [show (eQ k) (Quotient.mk _ (eG.symm x)) = Quotient.mk _ (eG (eG.symm x)) from rfl,
          eG.apply_symm_apply]))
      (Measure.map eG mG) _ (ν₂ k) (hν₂ k)
    rw [hmG] at hc
    refine isCompatible_of_measure_eq ?_ hc
    rw [transportOrbitSubgroupMeasure_eq_map, transportOrbitSubgroupMeasure_eq_map,
      Measure.map_map
        (map_continuous (twistedCentralizerEquiv eG θ θ₂ hθe (rD.rep k : G)).symm).measurable
        (Continuous.subtype_mk continuous_subtype_val _).measurable,
      Measure.map_map (Continuous.subtype_mk continuous_subtype_val _).measurable
        (map_continuous e₀.symm).measurable]
    rfl
  · intro l
    have hc := isCompatible_map_equiv eH.symm
      (twistedCentralizer (MonoidHom.id H₂) (eH (rU.rep l : H)))
      (twistedCentralizer (MonoidHom.id H) (rU.rep l : H))
      (twistedCentralizerEquiv eH (MonoidHom.id H) (MonoidHom.id H₂) (fun _ => rfl)
        (rU.rep l : H)).symm (fun _ => rfl) (eQ' l).symm
      (fun x => (eQ' l).symm_apply_eq.2 (by
        rw [show (eQ' l) (Quotient.mk _ (eH.symm x)) = Quotient.mk _ (eH (eH.symm x)) from rfl,
          eH.apply_symm_apply]))
      (Measure.map eH mG') _ (ν₂' l) (hν₂' l)
    rw [hmG'] at hc
    refine isCompatible_of_measure_eq ?_ hc
    rw [Measure.map_map (map_continuous (twistedCentralizerEquiv eH (MonoidHom.id H)
        (MonoidHom.id H₂) (fun _ => rfl) (rU.rep l : H)).symm).measurable
        (map_continuous (fibreCentralizerConjEquiv hθ₂ hp₂ hC₂ hy₂ hj₂ hrange₂ hjθ₂
          (mapStableRepresentatives_conj eG.toMulEquiv eH.toMulEquiv hje hpe rU gU hgU l))
          ).measurable,
      Measure.map_map (map_continuous (fibreCentralizerConjEquiv hθ hp hC hy₀ hj hrange hjθ
          (hgU l))).measurable (map_continuous e₀.symm).measurable]
    congr 1
    funext z
    apply Subtype.ext
    apply hj.injective
    apply eG.injective
    change eG (j (eH.symm (fibreCentralizerConjEquiv hθ₂ hp₂ hC₂ hy₂ hj₂ hrange₂ hjθ₂
        (mapStableRepresentatives_conj eG.toMulEquiv eH.toMulEquiv hje hpe rU gU hgU l) z :
          H₂))) =
      eG (j (fibreCentralizerConjEquiv hθ hp hC hy₀ hj hrange hjθ (hgU l) (e₀.symm z) : H))
    rw [hje, eH.apply_symm_apply, fibreCentralizerConjEquiv_apply,
      fibreCentralizerConjEquiv_apply, map_mul, map_mul, map_inv]
    change _ = _ * eG (eG.symm z) * _
    rw [eG.apply_symm_apply]
    rfl

/-- **Transport of stable matching, any representatives.** Under the hypotheses of
`IsStableFibreMatching.map`, with `mG`, `mG'` Haar measures, `θ₂` continuous and `G₂` a locally
compact second countable Hausdorff group, `φ₂` and `f₂` match stably for the second data with the
image measures, for every base point, all representatives and all conjugating elements. -/
theorem IsStableFibreMatching.of_equiv [T2Space G₂] [LocallyCompactSpace G₂]
    [SecondCountableTopology G₂] [MeasurableMul H₂] (hθc₂ : Continuous θ₂)
    (eG : G ≃ₜ* G₂) (eH : H ≃ₜ* H₂)
    (hθe : ∀ x, eG (θ x) = θ₂ (eG x)) (hpe : eG p = p₂) (hje : ∀ u, eG (j u) = j₂ (eH u))
    {hθ : ∀ c, θ (θ c) = c} {hp : θ p = p}
    {hC : ∀ c d : G, Commute c p → Commute d p → Commute c d} {hj : IsEmbedding j}
    {hrange : ∀ c, θ c = c → ∃ u, j u = c} {hjθ : ∀ u, θ (j u) = j u}
    (hθ₂ : ∀ c, θ₂ (θ₂ c) = c) (hp₂ : θ₂ p₂ = p₂)
    (hC₂ : ∀ c d : G₂, Commute c p₂ → Commute d p₂ → Commute c d) (hj₂ : IsEmbedding j₂)
    (hrange₂ : ∀ c, θ₂ c = c → ∃ u, j₂ u = c) (hjθ₂ : ∀ u, θ₂ (j₂ u) = j₂ u)
    {y₀ : G} {hy₀ : y₀ ∈ twistedNormFibre θ p}
    {rD : ConjugacyRepresentatives θ (twistedNormFibre θ p)}
    {rU : ConjugacyRepresentatives (MonoidHom.id H) (conjugateStableSet j p)}
    {gU : Fin rU.count → G} {hgU : ∀ l, j (rU.rep l : H) = (gU l)⁻¹ * p * gU l}
    {mG : Measure G} [mG.IsHaarMeasure] {mG' : Measure H} [mG'.IsHaarMeasure]
    {φ₂ : G₂ → ℂ} {f₂ : H₂ → ℂ}
    (h : IsStableFibreMatching hθ hp hC hj hrange hjθ hy₀ rD rU gU hgU mG mG' (φ₂ ∘ eG)
      (f₂ ∘ eH))
    {y₂ : G₂} (hy₂ : y₂ ∈ twistedNormFibre θ₂ p₂)
    (rD₂ : ConjugacyRepresentatives θ₂ (twistedNormFibre θ₂ p₂))
    (rU₂ : ConjugacyRepresentatives (MonoidHom.id H₂) (conjugateStableSet j₂ p₂))
    (gU₂ : Fin rU₂.count → G₂) (hgU₂ : ∀ l, j₂ (rU₂.rep l : H₂) = (gU₂ l)⁻¹ * p₂ * gU₂ l) :
    IsStableFibreMatching hθ₂ hp₂ hC₂ hj₂ hrange₂ hjθ₂ hy₂ rD₂ rU₂ gU₂ hgU₂
      (Measure.map eG mG) (Measure.map eH mG') φ₂ f₂ := by
  have _ : (Measure.map eG mG).IsHaarMeasure := eG.isHaarMeasure_map mG
  have _ : (Measure.map eH mG').IsHaarMeasure := eH.isHaarMeasure_map mG'
  exact (h.map eG eH hθe hpe hje hθ₂ hp₂ hC₂ hj₂ hrange₂ hjθ₂).of_representatives hθc₂ hy₂ rD₂
    rU₂ gU₂ hgU₂

end Matching

end Langlands.Shimura.HarrisClozel
