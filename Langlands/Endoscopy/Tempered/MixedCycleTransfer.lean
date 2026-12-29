import Langlands.Endoscopy.Tempered.MixedCycleTransferStatement
import Langlands.Endoscopy.Tempered.CycleFactorTransferProof
import Langlands.Endoscopy.Tempered.LeviProductTransferProof

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification HarmonicAnalysis MeasureTheory QuotientIntegration
open TraceFormula CycleFactorTransfer
universe b g e a d l k j

namespace LeviOrbitFamily
attribute [local instance] quotientMeasurable quotientBorel

private def alongOrbit {A : Type*} [Group A] [TopologicalSpace A] (σ : A →* A) (x : A) :
    SchwartzBruhat A →ₗ[ℂ] (LeftQuotient (twistedCentralizer σ x) → ℂ) where
  toFun f := twistedOrbitFunction σ x f
  map_add' f h := twistedOrbitFunction_add σ x f h
  map_smul' c f := twistedOrbitFunction_smul σ x c f

variable {ι : Type b} [Fintype ι] [DecidableEq ι]
    {A : ι → Type g} [∀ i, Group (A i)] [∀ i, TopologicalSpace (A i)]
    [∀ i, IsTopologicalGroup (A i)] [∀ i, SecondCountableTopology (A i)]
    [∀ i, T2Space (A i)] [∀ i, LocallyCompactSpace (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, BorelSpace (A i)]
    {Γ : ι → Type a} {μ : ∀ i, Measure (A i)} [∀ i, (μ i).IsHaarMeasure]
    {σ : ∀ i, A i →* A i} (hσ : ∀ i, Continuous (σ i))
    (L : LeviOrbitFamily.{b,g,d,a} Γ μ σ) (γ : ∀ i, Γ i)

omit [DecidableEq ι] in
include hσ in
private theorem tupleIntegrable (r : ∀ i, L.R i (γ i)) (f : SchwartzBruhat (∀ i, A i)) :
    Integrable (alongOrbit (piTwist σ) (fun i => L.point i (γ i) (r i)) f)
      (L.atTuple γ r).quotient := by
  have hf : f ∈ Submodule.span ℂ (Set.range (SchwartzBruhat.piTensor (X := A))) := by
    rw [SchwartzBruhat.span_piTensor]
    exact Submodule.mem_top
  induction hf using Submodule.span_induction with
  | mem _ ht =>
    obtain ⟨t, rfl⟩ := ht
    exact (piTwistedOrbitalIntegral μ σ (piTwist σ) hσ (fun _ _ => rfl)
      (fun i => L.point i (γ i) (r i))
      (fun i => (L.atPoint i (γ i) (r i)).center) (L.atTuple γ r).center
      (fun i => (L.atPoint i (γ i) (r i)).quotient) (L.atTuple γ r).quotient
      (fun i => (L.atPoint i (γ i) (r i)).compatible) (L.atTuple γ r).compatible
      (L.product γ r) (fun i => t i) (fun i => (t i).continuous)
      (fun i => L.integrable i (γ i) (r i) (t i))).1
  | zero => rw [map_zero]; exact integrable_zero _ _ _
  | add x y _ _ hx hy => rw [map_add]; exact hx.add hy
  | smul c x _ hx => rw [map_smul]; exact hx.smul c

/-- The product sum is linear even when integrability is given only at individual factors. -/
def productDistribution (hσ : ∀ i, Continuous (σ i))
    (L : LeviOrbitFamily.{b,g,d,a} Γ μ σ) (γ : ∀ i, Γ i) : Distribution (∀ i, A i) where
  toFun := L.productSum γ
  map_add' f h := by
    unfold productSum
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← mul_add]
    congr 1
    let P := alongOrbit (piTwist σ) (fun i => L.point i (γ i) (r i))
    change (∫ q, P (f + h) q ∂(L.atTuple γ r).quotient) = _
    rw [map_add]
    exact integral_add' (tupleIntegrable hσ L γ r f) (tupleIntegrable hσ L γ r h)
  map_smul' c f := by
    change L.productSum γ (c • f) = c * L.productSum γ f
    unfold productSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_left_comm c]
    congr 1
    let P := alongOrbit (piTwist σ) (fun i => L.point i (γ i) (r i))
    change (∫ q, P (c • f) q ∂(L.atTuple γ r).quotient) = _
    rw [map_smul]
    simp only [Pi.smul_apply, integral_smul]
    rfl

end LeviOrbitFamily

private theorem matchSpan {A B : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] {Δ : Type*} (P : A →ₗ[ℂ] ℂ) (Q : B →ₗ[ℂ] ℂ)
    (O : Δ → A →ₗ[ℂ] ℂ) (E : Δ → B →ₗ[ℂ] ℂ) {s : Set A} (hs : Submodule.span ℂ s = ⊤)
    (ht : ∀ f ∈ s, ∃ h, P f = Q h ∧ ∀ δ, O δ f = E δ h) :
    ∀ f, ∃ h, P f = Q h ∧ ∀ δ, O δ f = E δ h := by
  intro f
  have hf : f ∈ Submodule.span ℂ s := by rw [hs]; exact Submodule.mem_top
  induction hf using Submodule.span_induction with
  | mem x hx => exact ht x hx
  | zero => exact ⟨0, by simp, fun _ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨g,r,hg⟩ := hx
    obtain ⟨h,t,hh⟩ := hy
    exact ⟨g + h, by rw [map_add, map_add, r, t], fun δ => by rw [map_add, map_add, hg δ, hh δ]⟩
  | smul c x _ hx =>
    obtain ⟨g,r,hg⟩ := hx
    exact ⟨c • g, by rw [map_smul, map_smul, r], fun δ => by rw [map_smul, map_smul, hg δ]⟩

set_option maxHeartbeats 2400000 in
/-- Transfer a test through signed cycle coordinates while matching all orbit indices. -/
theorem mixedCycleTransfer : MixedCycleTransferStatement.{b,g,e,a,d,l,k,j} := by
  intro ι _ _ G _ _ _ _ _ _ _ _ _ μ _ θ hθ m Y _ Γ X ν η hη O E Single S ht
    Match total H J α β Φ stable hΦ hS
  let a := Hecke.TestFunction.pullback α.toHomeomorph
  let b := Hecke.TestFunction.pullback β.toHomeomorph
  let L := O.productDistribution hη
  have hId (i : ι) : Continuous (MonoidHom.id (Y i).X) := continuous_id
  let M := E.productDistribution hId
  refine ⟨fun γ => (L γ).comp a.symm.toLinearMap, fun γ => (M γ).comp b.symm.toLinearMap,
    fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  have allTests : ∀ f, ∃ h, Φ (a f) = stable (b h) ∧ ∀ γ, L γ f = M γ h := by
    refine matchSpan (Φ.comp a.toLinearMap) (stable.comp b.toLinearMap) L M
      (SchwartzBruhat.span_piTensor (X := X)) ?_
    rintro _ ⟨f, rfl⟩
    choose z hz using fun i => total i (f i)
    have one (i : ι) : ∃ h : SchwartzBruhat (Y i).X,
        (∀ γ, O.factorSum i γ (f i) = E.factorSum i γ h) ∧ S i h = z i := by
      refine cycleFactorTransfer O E i (hη i) (μ i) (θ i) (hθ i) (m i)
        (ContinuousMulEquiv.refl _) (Single i) (S i) (ht i) (f i) (z i) ?_
      convert hz i using 1
      ext x
      rfl
    choose h ho hv using one
    refine ⟨SchwartzBruhat.piTensor h, ?_, fun γ => ?_⟩
    · exact (hΦ f z hz).trans ((hS h).trans (Finset.prod_congr rfl fun i _ => hv i)).symm
    · change O.productSum γ _ = E.productSum γ _
      rw [O.productSum_piTensor hη, E.productSum_piTensor hId]
      exact Finset.prod_congr rfl fun i _ => ho i (γ i)
  intro f
  obtain ⟨h, hv, ho⟩ := allTests (a.symm f)
  rw [a.apply_symm_apply] at hv
  refine ⟨b h, hv, fun γ => ?_⟩
  change L γ (a.symm f) = M γ (b.symm (b h))
  rw [b.symm_apply_apply]
  exact ho γ

end Langlands.Endoscopy.Tempered
