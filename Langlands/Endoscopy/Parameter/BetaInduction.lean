import Langlands.Endoscopy.Parameter.DiagonalTransition

/-! # Reduction of the beta product formula to comparison of the actions -/

noncomputable section
namespace Langlands.Endoscopy.Parameter.QuadraticWeilLift
open Filter _root_.Topology LocalKind Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Endoscopy.LocalFactor

universe u v
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {t : ℕ}
  {d : Fin t → ℕ} (s : QuadraticWeilLift F E)
  (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E)
  (R : (∀ i, weilSubgroup F E →* ComplexGL (d i)) → ℕ)
  (X : ∀ i, ARep nonarchimedean (weilSubgroup F E) (d i))

/-- The signed product before continuation, with a statistic on the infinitesimal parameters. -/
def betaProduct (z : ℂ) : ℂ :=
  (-1 : ℂ) ^ R (fun i => diagonalWeil (X i) (artinNorm F E)) * s.pairProduct.{u,v} X ψ μ z

theorem betaProduct_tempered (h : ∀ i, TemperedA (X i)) :
    ExtendsAtZero (s.betaProduct.{u,v} ψ μ R X)
      ((-1 : ℂ) ^ R (fun i => diagonalWeil (X i) (artinNorm F E))) := by
  refine ⟨fun _ => _, analyticAt_const, rfl, ?_⟩
  filter_upwards [s.pairProduct_tempered.{u,v} ψ μ X h 0] with z hz
  unfold betaProduct
  rw [hz, mul_one]

theorem betaProduct_diagonalAt (k : Fin t) :
    s.betaProduct.{u,v} ψ μ R (diagonalAt X k) =ᶠ[𝓝[≠] 0]
      fun w => s.betaProduct.{u,v} ψ μ R X w * s.transitionProduct.{u,v} X ψ μ k w := by
  filter_upwards [s.pairProduct_diagonalAt.{u,v} X ψ μ k 0] with w hw
  unfold betaProduct
  simp only [diagonalAt_diagonalWeil, hw, mul_assoc]

private theorem cancel_transition {a b : ℂ} {f g h : ℂ → ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) (ef : ExtendsAtZero f a) (eg : ExtendsAtZero g (a/b))
    (e : f =ᶠ[𝓝[≠] 0] fun w => h w * g w) : ExtendsAtZero h b := by
  obtain ⟨F,hF,vF,eF⟩ := ef
  obtain ⟨G,hG,vG,eG⟩ := eg
  have hn : G 0 ≠ 0 := by rw [vG]; exact div_ne_zero ha hb
  refine ⟨F/G,hF.div hG hn,?_,?_⟩
  · rw [Pi.div_apply, vF, vG, div_div_cancel₀ ha]
  filter_upwards [e, eF, eG, (hG.continuousAt.eventually_ne hn).filter_mono
    nhdsWithin_le_nhds] with w hw hf hg hgw
  rw [Pi.div_apply, ← hf, hw, hg, mul_div_cancel_right₀ _ hgw]

/-- The induction uses only a tempered base and a comparison at one non-tempered
summand of each remaining family. The predicate `P` controls the scope of these inputs. -/
theorem betaProduct_of_comparison
    (P : (∀ i, ARep nonarchimedean (weilSubgroup F E) (d i)) → Prop)
    (β : (∀ i, ARep nonarchimedean (weilSubgroup F E) (d i)) → ℂ)
    (hne : ∀ Y, P Y → β Y ≠ 0)
    (base : ∀ Y, P Y → (∀ i, TemperedA (Y i)) →
      β Y = (-1 : ℂ) ^ R (fun i => diagonalWeil (Y i) (artinNorm F E)))
    (step : ∀ Y, P Y → ¬(∀ i, TemperedA (Y i)) →
      ∃ k, ¬TemperedA (Y k) ∧ P (diagonalAt Y k) ∧
        ExtendsAtZero (s.transitionProduct.{u,v} Y ψ μ k) (β (diagonalAt Y k) / β Y))
    (hX : P X) : ExtendsAtZero (s.betaProduct.{u,v} ψ μ R X) (β X) := by
  suffices aux : ∀ I : Finset (Fin t), (∀ i, i ∉ I → TemperedA (X i)) →
      ExtendsAtZero (s.betaProduct.{u,v} ψ μ R X) (β X) from
    aux Finset.univ (by simp)
  intro I
  induction I using Finset.strongInductionOn generalizing X with | _ I ih
  intro hi
  by_cases ht : ∀ i, TemperedA (X i)
  · rw [base X hX ht]
    exact s.betaProduct_tempered ψ μ R X ht
  obtain ⟨k,hk,hp,he⟩ := step X hX ht
  have hm : k ∈ I := Classical.byContradiction fun h => hk (hi k h)
  refine cancel_transition (hne _ hp) (hne _ hX) ?_ he (s.betaProduct_diagonalAt ψ μ R X k)
  apply ih (I.erase k) (Finset.erase_ssubset hm) (diagonalAt X k) hp
  intro i h
  by_cases e : i = k
  · subst i
    exact diagonalAt_tempered X k
  · simpa [diagonalAt, e] using hi i (fun h' => h (Finset.mem_erase.mpr ⟨e,h'⟩))

end Langlands.Endoscopy.Parameter.QuadraticWeilLift
