import Langlands.Endoscopy.CoTempered.OrderedCycles
import Langlands.Endoscopy.CoTempered.OrderedSingleProof
import Langlands.BaseChange.CyclicInductionLeviLift
import Langlands.Representation.CompactCoefficient.GroupTransport
import Langlands.Representation.CuspidalSupport.GroupTransport
import Langlands.Representation.Smooth.Schur.Proof
import Langlands.Representation.Character.WeightedTest

/-! # Product characters and the ordered cycle normalization -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet PacketTable.Transfers HarmonicAnalysis
open BaseChange Tempered MeasureTheory TraceFormula QuotientIntegration
open OrderedProduct OrderedNormalization
attribute [local instance high] LocalGroup.conjugation
open scoped Classical
universe u t v k i g r o a l f b d z

namespace OrderedCycles
variable {ι : Type} [Fintype ι] {Y : ι → LocalGroup.{g}}
    {H : LocalGroup.{g}} (β : H.X ≃ₜ* (∀ j, (Y j).X))
    (F : ∀ j, Family.{g,r,o} (Y j))

set_option maxHeartbeats 1200000 in
private theorem exists_product : ∃ L, Realizes β F L := by
  have models : ∀ a : ∀ j, (F j).J, ∃ c : H.Irr.{g,r},
      Nonempty ((H.model c).representation.Equiv
        ((FiniteTensor.external (fun j => ((Y j).model ((F j).label (a j))).representation)).comp
          β.toMonoidHom)) := by
    intro a
    let ρ := fun j => ((Y j).model ((F j).label (a j))).representation
    have hi : ∀ j, (ρ j).IsIrreducible :=
      fun j => ((F j).label (a j)).val.exists_eq.choose_spec.choose
    have ha : ∀ j, IsAdmissible (ρ j) := fun j => ((F j).label (a j)).property
    have hs := FiniteTensor.isIrreducible_external ρ
      (fun j φ => (admissibleSchur_scalarEndomorphism _ (ha j) (hi j) φ).exists)
    have ht := (isIrreducible_comp_continuousMulEquiv_iff _ β).mpr hs
    have hm := isAdmissible_comp_continuousMulEquiv _ β (FiniteTensor.isAdmissible_external ρ ha)
    let A : SmoothRep.{0,g,r} ℂ H.X :=
      ⟨Rep.of ((FiniteTensor.external ρ).comp β.toMonoidHom), hm.1⟩
    let c := SmoothRep.irreducibleIsoClass A ht
    obtain ⟨e⟩ := (SmoothRep.irreducibleIsoClass_eq_iff_nonempty_equiv
      (B := A) c.exists_eq.choose_spec.choose ht).mp c.exists_eq.choose_spec.choose_spec
    exact ⟨⟨c, isAdmissible_of_equiv e.symm hm⟩, ⟨e⟩⟩
  choose label hlabel using models
  exact ⟨{ J := ∀ j, (F j).J
           label := label
           weight := fun a => ∏ j, (F j).weight (a j) },
    Equiv.refl _, fun a => ⟨rfl, hlabel a⟩⟩

variable [∀ j, SecondCountableTopology (Y j).X]

set_option maxHeartbeats 1600000 in
private theorem theta_product (hβ : H.haar.map β = Measure.pi fun j => (Y j).haar)
    (x : H.Irr.{g,r}) (a : ∀ j, (F j).J)
    (e : (H.model x).representation.Equiv
      ((FiniteTensor.external (fun j => ((Y j).model ((F j).label (a j))).representation)).comp
        β.toMonoidHom))
    (f : ∀ j, SchwartzBruhat (Y j).X) :
    H.theta x (Hecke.TestFunction.pullback β.toHomeomorph (SchwartzBruhat.piTensor f)) =
      ∏ j, (Y j).theta ((F j).label (a j)) (f j) := by
  let ρ := fun j => ((Y j).model ((F j).label (a j))).representation
  have ha : ∀ j, IsAdmissible (ρ j) := fun j => ((F j).label (a j)).property
  have hm := FiniteTensor.isAdmissible_external ρ ha
  have ht := isAdmissible_of_equiv e x.property
  let φ := SchwartzBruhat.piTensor f
  have hp : Hecke.TestFunction.pullback β.symm.toHomeomorph
      (Hecke.TestFunction.pullback β.toHomeomorph φ) = φ := by
    ext y
    change φ (β (β.symm y)) = φ y
    rw [β.apply_symm_apply]
  have hμ : ∀ (ν : Measure (∀ j, (Y j).X)) [ν.IsHaarMeasure],
      ν = Measure.pi (fun j => (Y j).haar) →
      twistedDistribution ν (FiniteTensor.external ρ) hm 1 =
        twistedDistribution (Measure.pi fun j => (Y j).haar) (FiniteTensor.external ρ) hm 1 := by
    intro ν _ h
    subst ν
    rfl
  let := β.isHaarMeasure_map H.haar
  rw [LocalGroup.theta, Character.distribution_eq_of_equiv _ x.property ht e,
    ← twistedDistribution_one, twistedDistribution_comp_equiv β H.haar _ hm ht, hp,
    hμ _ hβ, twistedDistribution_one]
  exact distribution_external_piTensor (fun j => (Y j).haar) ρ ha f

set_option maxHeartbeats 1200000 in
private theorem stable_product (hβ : H.haar.map β = Measure.pi fun j => (Y j).haar)
    (L : Family.{g,r,o} H) (hL : Realizes β F L) (f : ∀ j, SchwartzBruhat (Y j).X) :
    L.stable (Hecke.TestFunction.pullback β.toHomeomorph (SchwartzBruhat.piTensor f)) =
      ∏ j, (F j).stable (f j) := by
  obtain ⟨e, he⟩ := hL
  simp only [Family.stable, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [Fintype.prod_sum, ← e.sum_comp]
  apply Finset.sum_congr rfl
  intro c _
  obtain ⟨hw, ⟨h⟩⟩ := he c
  rw [hw, theta_product β F hβ _ _ h f, Finset.prod_mul_distrib]

private theorem continuous_wrap {X G : Type g} [Group X] [Group G] [TopologicalSpace X]
    [TopologicalSpace G] {n : ℕ} (α : X ≃ₜ* (Fin (n+1) → G)) {η : X →* X}
    (hc : Continuous η) {τ : G →* G} (hw : ∀ x, α (η x) (Fin.last n) = τ (α x 0)) :
    Continuous τ := by
  have hd : Continuous (fun y : G => fun _ : Fin (n+1) => y) := continuous_pi fun _ => continuous_id
  have h := (continuous_apply (Fin.last n)).comp
    (α.continuous.comp (hc.comp (α.symm.continuous.comp hd)))
  exact h.congr fun y => by
    change α (η (α.symm (fun _ => y))) (Fin.last n) = τ y
    rw [hw, α.apply_symm_apply]

end OrderedCycles

open OrderedCycles

set_option maxHeartbeats 4400000 in
/-- Assemble cycle transfer and preserve the original normalization and standard sources. -/
theorem orderedCycles : OrderedCyclesStatement.{u,t,v,k,i,g,r,o,a,l,f,b,d,z} := by
  constructor
  · intro ι _ Y _ H β hβ F
    exact ⟨exists_product β F, stable_product β F hβ⟩
  intro W _ _ L G hpack K x hx Λ S A R p J
  let H := A.P.F.canonicalTopologicalData
  let := H.topology
  let := H.valuativeRel
  let := H.localField
  refine ⟨⟨J.unpaired, J.θ, J.T, J.Q, J.involution, J.lift, J.Y, ?_⟩,
    rfl, rfl, rfl, HEq.rfl⟩
  intro _ s
  obtain ⟨hg, X, V, m, C, hsol, rows⟩ := J.chart s
  refine ⟨hg, X, V, m, C, hsol, ?_⟩
  intro U hu w c hc
  obtain ⟨T, heq⟩ := rows w c hc
  obtain ⟨B, hB⟩ := exists_product T.β T.F
  let blocks : LeviCycles.Blocks.{t,v,k,i,g,max g r,o,d,g} U w :=
    { C := c
      step := hc.step
      label := hc.label
      parity := hc.parity
      X := T.X
      Y := T.Y
      countX := T.countX
      countY := T.countY
      Γ := T.Γ
      η := T.η
      cont := T.cont
      O := T.O
      E := T.E
      α := T.α
      S := fun j => (T.F j).stable
      transfer := by
        intro j
        have tr := (orderedSingle.{t,v,k,i,g,max g r,o,a,d,g} L G hpack hx J.T U hu
          (c.pos ⟨j,0⟩) (c.sign j)).2 T.X T.Y T.O T.E j (c.m j) (T.α j)
            (T.F j).stable (T.geometry j)
        refine ⟨?_, tr⟩
        obtain ⟨_, hw, _⟩ := tr
        exact continuous_wrap (T.α j) (T.cont j) hw
      H := T.H
      β := T.β
      stable := B.stable
      stable_tensor := stable_product T.β T.F T.haar B hB }
  refine ⟨blocks, rfl, ?_⟩
  obtain ⟨hp, hn, hid⟩ := heq
  refine ⟨T.β.toHomeomorph.secondCountableTopology, hp, hn, B, rfl, ?_⟩
  intro e he hm hμ hη φ h hs u v huv hδ
  refine hid B hB e ?_ hm hμ hη φ h hs u v huv.1 huv.2 ?_
  · unfold Reads at he
    rw [hu.1] at he
    exact he
  intro δ
  obtain ⟨f, g, ⟨hf, hg⟩, hh⟩ := hδ δ
  exact ⟨f, g, hf, hg, hh⟩

end Langlands.Endoscopy.CoTempered
