import Langlands.BaseChange.Unitary.SimilitudeTransportedOrbitalProduct
import Langlands.BaseChange.Unitary.SimilitudeAdelicBoxProductProof
import Langlands.BaseChange.Unitary.SimilitudeCentralizerBoxNormalizationProof

/-! # Cancelling transported centralizer masses -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2200
set_option maxHeartbeats 2300000

open AlgebraicGeometry CategoryTheory MeasureTheory
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.QuotientIntegration
open Langlands.GroupScheme Langlands.TraceFormula
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable (k : Type) [Field k] [NumberField k]
  (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffine G.X.left]

private local instance : MeasurableSpace (InfiniteAdelicGroupPoints k G) := borel _
private local instance : BorelSpace (InfiniteAdelicGroupPoints k G) := ⟨rfl⟩

set_option quotPrecheck false
set_option hygiene false in local notation "V" => Langlands.Global.FinitePlace k
set_option hygiene false in local notation "X" => AdelicGroupPoints k G
set_option hygiene false in local notation "Y" => AdelicGroupPoints k H
set_option hygiene false in local notation "I₁" => InfiniteAdelicGroupPoints k G
set_option hygiene false in local notation "I₂" => InfiniteAdelicGroupPoints k H
set_option hygiene false in local notation "p" => fun v : V => atPlace k G (Sum.inr v)
set_option hygiene false in local notation "q" => fun v : V => atPlace k H (Sum.inr v)
set_option hygiene false in local notation "Yv" => fun v : V => PlaceGroupPoints k H (Sum.inr v)

private theorem transfer_set {P Q Z : Type} [Group P] [Group Q] [Group Z]
    [TopologicalSpace P] [T2Space P] [IsTopologicalGroup P] [MeasurableSpace P] [BorelSpace P]
    [TopologicalSpace Q] [T2Space Q] [IsTopologicalGroup Q] [MeasurableSpace Q] [BorelSpace Q]
    [TopologicalSpace Z] (f : Z →ₜ* P) (x : Z)
    (g : twistedCentralizer (MonoidHom.id Z) x → Q) {σ : Q →* Q} {y : Q}
    {m : Measure (twistedCentralizer (MonoidHom.id P) (f x))}
    {n : Measure (twistedCentralizer σ y)}
    (h : ∃ d : twistedCentralizer (MonoidHom.id P) (f x) ≃ₜ* twistedCentralizer σ y,
      Measure.map d m = n ∧ ∀ (a : twistedCentralizer (MonoidHom.id Z) x)
        (b : twistedCentralizer (MonoidHom.id P) (f x)), f a.val = b.val → g a = (d b).val)
    (A : Set P) (hA : IsCompact A) :
    ∃ B : Set Q, MeasurableSet B ∧ n (Subtype.val ⁻¹' B) = m (Subtype.val ⁻¹' A) ∧
      ∀ a : twistedCentralizer (MonoidHom.id Z) x, f a.val ∈ A ↔ g a ∈ B := by
  obtain ⟨d, hd, he⟩ := h
  let B := (fun b => (d b).val) '' (Subtype.val ⁻¹' A)
  have hc := (isClosed_twistedCentralizer (MonoidHom.id P) continuous_id (f x)).isClosedEmbedding_subtypeVal
  have hB : MeasurableSet B := ((hc.isCompact_preimage hA).image
    (show Continuous (fun b => (d b).val) from continuous_subtype_val.comp d.continuous)).measurableSet
  have hb (b) : (d b).val ∈ B ↔ b.val ∈ A := by
    constructor
    · rintro ⟨b', h', hbb⟩
      exact (d.injective (Subtype.ext hbb)) ▸ (show b'.val ∈ A from h')
    · exact fun ha => ⟨b, ha, rfl⟩
  refine ⟨B, hB, ?_, ?_⟩
  · rw [← hd, Measure.map_apply (show Measurable d from d.continuous.measurable)
      (hB.preimage measurable_subtype_coe)]
    exact congrArg m (Set.ext hb)
  · intro a
    have hf : f a.val ∈ twistedCentralizer (MonoidHom.id P) (f x) := by
      apply (mem_twistedCentralizer _ _ _).mpr
      have ha := congrArg f ((mem_twistedCentralizer _ _ _).mp a.property)
      simpa only [MonoidHom.id_apply, map_mul, map_inv] using ha
    rw [he a ⟨_, hf⟩ rfl]
    exact (hb ⟨_, hf⟩).symm

private theorem box_measurable [LocallyOfFiniteType G.X.hom] {S : Finset V}
    (U : SimilitudeTensorLevel k G S) (Θ : X →* X) (x : X) (R : Finset V)
    (A : Set I₁) (B : ∀ v : V, Set (PlaceGroupPoints k G (.inr v)))
    (ha : MeasurableSet A) (hb : ∀ v ∈ R, MeasurableSet (B v)) :
    MeasurableSet (similitudeCentralizerBox k G U Θ x R A B) := by
  have : Countable V := finitePlace_countable k
  simp only [similitudeCentralizerBox, Set.ofPred_and, Set.ofPred_forall]
  exact (ha.preimage ((infinite k G).continuous.comp continuous_subtype_val).measurable).inter
    ((MeasurableSet.iInter fun v => MeasurableSet.iInter fun hv =>
      (hb v hv).preimage ((p v).continuous.comp continuous_subtype_val).measurable).inter
    (MeasurableSet.iInter fun v => MeasurableSet.iInter fun _ =>
      (U.level v).isOpen.measurableSet.preimage ((p v).continuous.comp continuous_subtype_val).measurable))

/-- A single archimedean normalization works for every compatible target. -/
theorem similitudeTransportedOrbitalProduct : SimilitudeTransportedOrbitalProduct := by
  classical
  intro k _ _ G _ _ S U R hSR x M hM n
  obtain ⟨A, mu, hA, hmu, hpos, hnorm⟩ :=
    similitudeCentralizerBoxNormalization k G U R x M n
  refine ⟨mu, hmu, ?_⟩
  intro H _ _ W Θ θ σ hc ht hs hloc hinf y hcomm htail m n' N hN hNr ν hr hν e he hlev hi hv F f
  obtain ⟨A', ha, ham, hae⟩ := transfer_set (infinite k G) x
    (fun a => infinite k H (e a).val) hi A hA
  have fin : ∀ v : V, ∃ B : Set (Yv v), MeasurableSet B ∧ (v ∈ R →
      (n' v).centralizer (q v y) (Subtype.val ⁻¹' B) =
        (n v).centralizer (p v x) (Subtype.val ⁻¹' (U.level v : Set _)) ∧
      ∀ a : twistedCentralizer (MonoidHom.id X) x, p v a.val ∈ U.level v ↔ q v (e a).val ∈ B) := by
    intro v
    by_cases h : v ∈ R
    · obtain ⟨B, hb, hbm, hbe⟩ := transfer_set (p v) x (fun a => q v (e a).val)
        (hv v h) _ (U.compactLevel v)
      exact ⟨B, hb, fun _ => ⟨hbm, hbe⟩⟩
    · exact ⟨∅, MeasurableSet.empty, fun h' => (h h').elim⟩
  choose B hb hbe using fin
  have hm : N (similitudeCentralizerBox k H W Θ y R A' B) =
      M (similitudeCentralizerBox k G U (MonoidHom.id X) x R A (fun v => U.level v)) := by
    rw [← he, Measure.map_apply (show Measurable e from e.continuous.measurable)
      (box_measurable k H W Θ y R A' B ha (fun v _ => hb v))]
    apply congrArg M
    ext a
    simp only [Set.mem_preimage, similitudeCentralizerBox, Set.mem_ofPred_eq]
    exact and_congr (hae a).symm (and_congr
      (forall_congr' fun v => forall_congr' fun h => ((hbe v h).2 a).symm)
      (forall_congr' fun v => forall_congr' fun h => (hlev v h a).symm))
  have hprod := similitudeAdelicBoxProduct k H W R hSR Θ θ σ hc ht hs hloc hinf y hcomm htail
    m n' N ν hν A' B ha (fun v _ => hb v) F f
  have hf := Finset.prod_congr (s₁ := R) (s₂ := R) rfl fun v h =>
    congrArg (fun t : ENNReal => (t.toReal : ℂ)) (hbe v h).1
  dsimp only at hf
  rw [hm, ham, hf, ← hnorm] at hprod
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne') hprod

end Langlands.BaseChange.Unitary
