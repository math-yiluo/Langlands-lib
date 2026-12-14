import Langlands.Shimura.Unitary.HarrisClozelStableMatchingTransport

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 850000

open Topology MeasureTheory MeasureTheory.Measure Langlands.Shimura.KottwitzLocal
open Langlands.BaseChange

namespace Langlands.Shimura.HarrisClozel

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H]

/-- Stable fibre matching for all choices of representatives, measured relative to
fixed ambient measures. All structural hypotheses are explicit arguments. -/
def MatchesOnFibre (θ : G →* G) (j : H →* G) (p : G) (mG : Measure G) (mH : Measure H)
    (φ : G → ℂ) (f : H → ℂ) : Prop :=
  ∀ (hθ : ∀ c, θ (θ c) = c) (hp : θ p = p)
    (hC : ∀ c d : G, Commute c p → Commute d p → Commute c d) (hj : IsEmbedding j)
    (hrange : ∀ c, θ c = c → ∃ u, j u = c) (hjθ : ∀ u, θ (j u) = j u)
    {y : G} (hy : y ∈ twistedNormFibre θ p)
    (rD : ConjugacyRepresentatives θ (twistedNormFibre θ p))
    (rU : ConjugacyRepresentatives (MonoidHom.id H) (conjugateStableSet j p))
    (gU : Fin rU.count → G) (hgU : ∀ l, j (rU.rep l : H) = (gU l)⁻¹ * p * gU l),
    IsStableFibreMatching hθ hp hC hj hrange hjθ hy rD rU gU hgU mG mH φ f

variable {L : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [MeasurableSpace L] [BorelSpace L]

/-- Pull a stable match back through a chart of the linear group alone, when the chart
measure is the image of the specified ambient measure. -/
theorem MatchesOnFibre.pullback [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableMul H] {θ : G →* G} {j : H →* G} {p : G}
    {τ : L →* L} {i : H →* L} {q : L}
    (ht : Continuous θ) (e : G ≃ₜ* L) (he : ∀ x, e (θ x) = τ (e x))
    (heq : e p = q) (hei : ∀ x, e (j x) = i x)
    {mG : Measure G} {mH : Measure H} [mG.IsHaarMeasure] [mH.IsHaarMeasure]
    {φ : L → ℂ} {f : H → ℂ} (hm : MatchesOnFibre τ i q (Measure.map e mG) mH φ f) :
    MatchesOnFibre θ j p mG mH (φ ∘ e) f := by
  intro hθ hp hC hj hrange hjθ y hy rD rU gU hgU
  let r := ContinuousMulEquiv.refl H
  have hi : ∀ x, e (j x) = i (r x) := hei
  have hτ : ∀ x, τ (τ x) = x := by
    intro x
    obtain ⟨z, rfl⟩ := e.surjective x
    rw [← he, ← he, hθ]
  have hq : τ q = q := by rw [← heq, ← he, hp]
  have hc : ∀ x z, Commute x q → Commute z q → Commute x z := by
    intro x z hx hz
    obtain ⟨a, rfl⟩ := e.surjective x
    obtain ⟨b, rfl⟩ := e.surjective z
    rw [← heq] at hx hz
    have h₁ := hx.map e.symm
    have h₂ := hz.map e.symm
    simp only [ContinuousMulEquiv.symm_apply_apply] at h₁ h₂
    exact (hC a b h₁ h₂).map e
  have hi' : IsEmbedding i := by
    have h : (⇑i) = e ∘ j := (funext hei).symm
    rw [h]
    exact e.toHomeomorph.isEmbedding.comp hj
  have hri : ∀ x, τ x = x → ∃ u, i u = x := by
    intro x hx
    obtain ⟨a, rfl⟩ := e.surjective x
    obtain ⟨u, hu⟩ := hrange a (e.injective ((he a).trans hx))
    exact ⟨u, by rw [← hei, hu]⟩
  have hit : ∀ u, τ (i u) = i u := fun u => by rw [← hei, ← he, hjθ]
  have hy' := (mem_twistedNormFibre_map_iff e.toMulEquiv he heq y).1 hy
  let sD := mapFibreRepresentatives e.toMulEquiv he heq rD
  let sU := mapStableRepresentatives e.toMulEquiv r.toMulEquiv hi heq rU
  have hs := mapStableRepresentatives_conj e.toMulEquiv r.toMulEquiv hi heq rU gU hgU
  have h := hm hτ hq hc hi' hri hit hy' sD sU (fun l => e (gU l)) hs
  have he' : ∀ x, e.symm (τ x) = θ (e.symm x) := fun x =>
    e.injective (by rw [he, e.apply_symm_apply, e.apply_symm_apply])
  have hq' : e.symm q = p := by rw [← heq, e.symm_apply_apply]
  have hi'' : ∀ x, e.symm (i x) = j (r x) := fun x => by rw [← hei, e.symm_apply_apply]; rfl
  have hφ : φ = (φ ∘ e) ∘ e.symm := by ext x; simp
  rw [hφ] at h
  have := e.isHaarMeasure_map mG
  have h' := IsStableFibreMatching.of_equiv (φ₂ := φ ∘ e) (f₂ := f) ht e.symm r he' hq' hi''
    hθ hp hC hj hrange hjθ h hy rD rU gU hgU
  have h1 : Measure.map e.symm (Measure.map e mG) = mG := by
    rw [Measure.map_map (show Measurable ⇑e.symm from e.symm.continuous.measurable)
      (show Measurable ⇑e from e.continuous.measurable)]
    rw [show (⇑e.symm) ∘ (⇑e) = id from funext e.symm_apply_apply, Measure.map_id]
  have h2 : Measure.map r mH = mH := Measure.map_id
  rwa [h1, h2] at h'

end Langlands.Shimura.HarrisClozel
