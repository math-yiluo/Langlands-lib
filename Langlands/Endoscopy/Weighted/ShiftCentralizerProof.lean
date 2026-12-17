import Langlands.Endoscopy.Weighted.ShiftCentralizer

/-! # Equisingularity by avoidance of the spectrum -/

open Filter Topology Langlands.GroupScheme
open Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Endoscopy.Weighted

universe u v w

/-- Near one the inverse character values can hit a given finite set only at one.
Pulling the set back to the units avoids any topology on the extension field. -/
private theorem avoid_inverse_values {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {K : Type v} [Field K]
    (emb : F →+* K) {I : Type} [Fintype I] (S : Finset (I → ℤ))
    {B : Set K} (hB : B.Finite) :
    ∀ᶠ a in 𝓝 (1 : Torus F I), ∀ α ∈ S, eval α a ≠ 1 → (emb (eval α a : F))⁻¹ ∉ B := by
  let f : Fˣ → K := fun x => (emb (x : F))⁻¹
  have hf : Function.Injective f := fun _ _ h => Units.ext (emb.injective (inv_injective h))
  have hU : (f ⁻¹' B \ {1})ᶜ ∈ 𝓝 (1 : Fˣ) := by
    apply (hB.preimage hf.injOn).sdiff.isClosed.isOpen_compl.mem_nhds
    simp
  apply (eventually_all_finite S.finite_toSet).mpr
  intro α _
  have hc : Continuous (eval (F := F) α) := by
    unfold eval
    exact continuous_finsetProd _ fun i _ => (continuous_apply i).zpow (α i)
  have ht : Tendsto (eval (F := F) α) (𝓝 1) (𝓝 1) := by
    simpa [eval] using hc.tendsto 1
  filter_upwards [ht hU] with a ha
  exact fun hne hmem => ha ⟨hmem, hne⟩

/-- Every sufficiently close general-position translate has connected centralizer
contained in the Levi, for each fixed class. -/
theorem shiftCentralizer : ShiftCentralizerStatement.{u, v, w} := by
  intro F _ _ _ _ _ I _ K _ _ emb G _ _ M hM C S y z σ hw hr c
  obtain ⟨P, hker, hp⟩ := hw
  let T : Module.End K (Additive (lieKernel G K)) := Lie.targetMapLinear (y c).hom K
  have havoid := avoid_inverse_values emb S (Module.End.finite_spectrum T)
  filter_upwards [havoid, hr c] with a ha hrep
  intro hgen
  obtain ⟨e, he, hconj⟩ := hrep
  apply equisingular_of_fixed hM
  intro X hX
  apply (he X).mp
  apply hker
  intro α hα
  obtain ⟨hcomm, hweight⟩ := hp α hα
  have hfixed := hconj X
  rw [hX] at hfixed
  have hproj := congrArg (P α) hfixed.symm
  rw [hweight, hcomm] at hproj
  by_contra hne
  apply ha α hα (hgen α hα)
  have hn : emb (eval α a : F) ≠ 0 := (map_ne_zero emb).mpr (eval α a).ne_zero
  have hv : T.HasEigenvector (emb (eval α a : F))⁻¹ (P α (e X)) :=
    ⟨Module.End.mem_eigenspace_iff.mpr ((eq_inv_smul_iff₀ hn).mpr hproj), hne⟩
  exact (Module.End.hasEigenvalue_of_hasEigenvector hv).mem_spectrum

end Langlands.Endoscopy.Weighted
