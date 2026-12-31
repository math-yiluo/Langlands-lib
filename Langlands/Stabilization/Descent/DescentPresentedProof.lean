import Langlands.Stabilization.Descent.DescentPresented

/-! # The vanishing argument with the three character tests -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Endoscopy.SimultaneousTransfer Global GeometricCoefficients Filter
open DescentFibre DescentCharacterFibre DescentDiagram DescentParameters DescentPresented
open scoped Classical RestrictedProduct

universe v w

namespace DescentPresented

variable {F : Type} [Field F] [NumberField F] {X : Triplet F} {V : Finset (Place F)}
  {R : DescentChart X.L} [IsTopologicalGroup R.A]
  {A C : Type} [CommGroup A] [Group C] [TopologicalSpace C] {P : InertiaCover X.L A C}
  {S : Type} [CommGroup S] {π : R.B →* S} {s₀ : S}
  {M : Model X V R P π s₀} {σ : X.base.W →* MulAut S}
  (E : Edges M σ) (p : Classes M → R.Parameters)

private theorem translates (hp : Function.Injective p)
    (hf : ∀ z, z ∈ Set.range p ↔ z ∈ fibre E.p₁ E.p₂ E.r (fun v => (E.φ v).range) E.s E.a)
    (j : Classes M) : ∃ e : homogeneousGroup E ≃ Classes M, ∀ t, p (e t) = t.val * p j := by
  have hm (z : R.Parameters) : z ∈ homogeneousGroup E ↔
      (E.p₁ z = 1 ∧ E.p₂ z = 1) ∧ ∀ v, E.r v z ∈ (E.φ v).range := by
    simp only [homogeneousGroup, homogeneous, Subgroup.mem_inf, MonoidHom.mem_ker,
      Subgroup.mem_iInf, Subgroup.mem_comap]
  have h (i : Classes M) := (hf (p i)).mp ⟨i, rfl⟩
  have ht (t : homogeneousGroup E) : t.val * p j ∈ Set.range p := by
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := (hm _).mp t.property
    apply (hf _).mpr
    refine ⟨by rw [map_mul, h₁, one_mul, (h j).1], by rw [map_mul, h₂, one_mul, (h j).2.1], ?_⟩
    intro v
    rw [map_mul]
    exact (E.φ v).range.mul_mem (h₃ v) ((h j).2.2 v)
  choose e he using ht
  have hi : Function.Injective e := by
    intro x y hxy
    exact Subtype.ext (mul_right_cancel ((he x).symm.trans ((congrArg p hxy).trans (he y))))
  have hs : Function.Surjective e := by
    intro i
    have hk : p i / p j ∈ homogeneousGroup E := by
      apply (hm _).mpr
      refine ⟨⟨by rw [map_div, (h i).1, (h j).1, div_self'],
        by rw [map_div, (h i).2.1, (h j).2.1, div_self']⟩, fun v => ?_⟩
      rw [map_div]
      exact (E.φ v).range.div_mem ((h i).2.2 v) ((h j).2.2 v)
    exact ⟨⟨_, hk⟩, hp ((he ⟨_, hk⟩).trans (div_mul_cancel _ _))⟩
  exact ⟨Equiv.ofBijective e ⟨hi, hs⟩, he⟩

private theorem nonvanishing (red : DescentReductionStatement.{0,v,w,0}) (test : E.Tests p)
    {D : Type} [Fintype D] {B : Tests.{v,w}} {Y : D → DescentTerm B}
    {I : Type} [Group I] [TopologicalSpace I] [IsTopologicalGroup I]
    {ωI ωH : I →* ℂˣ} {N H : Subgroup I}
    {U : D → Type} [∀ d, Group (U d)] [∀ d, Fintype (U d)]
    (L : ∀ d, DescentAuxiliary (Y d) ωI ωH N H (U d))
    (input : Nonempty D → Inputs E Y ωI ωH N H)
    (hne : descentAverage (fun d => (L d).summand) ≠ 0) : ωI = ωH ∧ Nonempty (Classes M) := by
  have aux := red D U B Y I ωI ωH N H L
  rcases isEmpty_or_nonempty D with hD | hD
  · exact (hne (aux.1 hD)).elim
  -- Keep the same three maps in the character test and in the exact diagram.
  obtain ⟨hag, hop, D₀, gD, fD, e, G, gG, tG, K, T, gT, tT, iT,
    Q₁, Q₂, Q, g₁, g₂, g, t₁, t₂, t, i₁, i₂, i, sc, tq, bq, b, q₁, q₂, q₃,
    dual, d₁, d₂, ω₁, ω₂, hb, hs, h₁, h₂, he₁, he₂, he₃, hω₁, hω₂,
    Z, Y₀, cls, triple, r, W, base, hex, hopen, hr, hbase, hcmp⟩ := input hD
  have ht := ((test G K T Q₁ Q₂ Q b q₁ q₂ q₃ dual.toMonoidHom d₁ d₂ hb hs h₁ h₂ he₁ he₂ he₃).2
    ω₁ ω₂ hω₁ hω₂).1
  have applyRed := aux.2 D₀ e Q₁ Q₂ (∀ v, T v) Q Z q₁ q₂ q₃ Y₀ cls triple r ω₁ ω₂ W base
    hag hop hex hopen hr hbase hcmp R.Parameters (Classes M) dual p dual.surjective
    (fun z u v w => (ht z).mpr ⟨u, v, w⟩)
  obtain ⟨heq, _, j, _⟩ := applyRed.1 hne
  exact ⟨heq, ⟨j⟩⟩

end DescentPresented

theorem descentPresented : DescentPresentedStatement.{v,w} := by
  intro red eval germ rows limit inv spec F _ _ X V R _ A C _ _ _ P S _ π s₀ M σ E p hp test hf
  have htr := translates E p hp hf
  refine ⟨htr, ?_⟩
  intro D _ B Y I _ _ _ ωI ωH N H U _ _ L input a
  have hn (W) : descentAverage (a W) ≠ 0 → ωI = ωH ∧ Nonempty (Classes M) :=
    nonvanishing E p red test (L W) input
  have hz (he : IsEmpty (Classes M)) (W) : descentAverage (a W) = 0 := by
    by_contra ne
    exact he.false (Classical.choice (hn W ne).2)
  refine ⟨hn, hz, ?_⟩
  intro _ B₀ m T₀ f₀ ht hd G _ K ω h s δ δ' hD hc
  rcases isEmpty_or_nonempty (Classes M) with he | he
  · exact Eventually.of_forall fun W => by simp [hz he W]
  obtain ⟨e, _⟩ := htr (Classical.choice he)
  let := Fintype.ofEquiv (Classes M) e.symm
  exact (eval germ rows limit inv spec V K ω ωI ωH N H m T₀ f₀ ht hd
    (homogeneousGroup E) (Classes M) D δ Y h U L s δ' (fun _ => ⟨e⟩) hD
    (fun h₀ => Eventually.of_forall (hz h₀)) hc).mono fun _ hw => hw.2

end Langlands.Stabilization.Descent
