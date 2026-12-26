import Langlands.Stabilization.Local.WeightedCharacters.GlobalCharacter
import Langlands.Stabilization.Local.WeightedCharacters.UnramifiedGrowthProof
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

/-! # Growth and convergence on the imaginary quotients -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open Endoscopy.SimultaneousTransfer TraceFormula.TwistedDiscrete.GlobalWeightedCharacter
open MeasureTheory GlobalWeights

universe u v w e x t r k b

private lemma project_weight {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (A : Submodule ℝ E) (f : E → ℂ)
    (hf : ∀ z : E, ∀ v : A, f (z + v) = f z) (z : E) :
    f z = f (Aᗮ.orthogonalProjectionOnto z) := by
  rw [Submodule.orthogonalProjectionOnto_orthogonal]
  simpa only [Submodule.coe_orthogonalProjectionOnto_apply, sub_add_cancel] using
    hf (z - A.starProjection z) (A.orthogonalProjectionOnto z)

private lemma quotient_bound {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (A : Submodule ℝ E)
    (f : E → ℂ) (g : A → ℂ) (h : ∀ z, f z = g (A.orthogonalProjectionOnto z))
    (μ : Measure A) [μ.IsAddHaarMeasure] {n : ℕ} (hb : WeightedL1 Measure.addHaar f n) :
    WeightedL1 μ g n := by
  have eq : f = g ∘ A.orthogonalProjectionOnto.toLinearMap := funext h
  rw [eq] at hb
  exact WeightedL1.of_surjective A.orthogonalProjectionOnto.toLinearMap
    (fun z => ⟨z.val, A.orthogonalProjectionOnto_mem_subspace_eq_self z⟩) hb μ

theorem globalCharacter : GlobalCharacterStatement.{u,v,w,e,x,t,r,k,b} := by
  intro Z _ T E _ _ _ _ _ Λ _ C S B μ _ hs
  have hg := unramifiedGrowth (Measure.addHaar (G := E)) S B.full B.nested
    (N := C.N) (fun v => NumberField.HeightOneSpectrum.one_lt_absNorm v.val) B.blocks hs B.tree
  have he (l : Λ) (z : E) : S.character B.blocks B.tree l (B.axis z) =
      B.weight l ((S.a l)ᗮ.orthogonalProjectionOnto z) :=
    project_weight (S.a l) (S.character B.blocks B.tree l ∘ B.axis) (hg l).2.1 z
  have hb (l : Λ) : ∃ n, WeightedL1 (μ l) (B.weight l) n := by
    obtain ⟨n, hn⟩ := (hg l).2.2.1
    exact ⟨n, quotient_bound (S.a l)ᗮ _ (B.weight l) (he l) (μ l) hn⟩
  refine ⟨fun l => ⟨he l, hb l⟩, ?_⟩
  intro A R hr
  let J := fun (f : A.Q) (l : Λ) (z : Relative S l) => (R l z).invariant f
  have hc (f : A.Q) : Converges μ B.weight (J f) := converges_of_rapidDecay hb (hr f)
  refine ⟨hc, ?_, ?_⟩
  · intro f g
    have ha : J (f + g) = J f + J g := by funext l z; exact map_add (R l z).invariant f g
    change value μ B.weight (J (f + g)) = _
    rw [ha]
    exact value_add μ B.weight (J f) (J g) (hc f) (hc g)
  · intro a f
    have ha : J (a • f) = a • J f := by funext l z; exact map_smul (R l z).invariant a f
    change value μ B.weight (J (a • f)) = _
    rw [ha]
    exact value_smul μ B.weight (J f) a

end Langlands.Stabilization.Local.WeightedCharacters
