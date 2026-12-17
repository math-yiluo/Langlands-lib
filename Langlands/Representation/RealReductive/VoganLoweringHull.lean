import Langlands.Representation.RealReductive.VoganAlignedSpan
import Langlands.Representation.RealReductive.VoganLieEigenbasis

/-! # Generating a Lie submodule by lowering operators -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganLieResolution
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v i
variable {L : Type u} [LieRing L] [LieAlgebra ℂ L] {V : Type v} [AddCommGroup V] [Module ℂ V]
  (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (U : Submodule ℂ V)

/-- The least subspace containing `U` and stable under the actions of the elements of `S`. -/
def actionHull (S : Set L) : Submodule ℂ V where
  carrier := {x | ∀ M : Submodule ℂ V, U ≤ M → (∀ Y ∈ S, ∀ v ∈ M, π Y v ∈ M) → x ∈ M}
  zero_mem' := fun M _ _ => M.zero_mem
  add_mem' := fun {_ _} hx hy M h hs => M.add_mem (hx M h hs) (hy M h hs)
  smul_mem' := fun a _ hx M h hs => M.smul_mem a (hx M h hs)

variable {π U} {S : Set L}

theorem le_actionHull : U ≤ actionHull π U S := fun _ hx _ h _ => h hx

theorem actionHull_action {Y : L} (hy : Y ∈ S) {v : V} (hv : v ∈ actionHull π U S) :
    π Y v ∈ actionHull π U S := fun M h hs => hs Y hy v (hv M h hs)

variable {I : Type i} {b : Module.Basis I ℂ L} {d f : I → ℝ} {D X : L}

/-- If the remaining basis elements preserve `U`, stability under the specified
operators suffices to generate the entire Lie submodule. -/
theorem actionHull_eq_univ (b : Module.Basis I ℂ L)
    (hu : ∀ i, b i ∉ S → ∀ v ∈ U, π (b i) v ∈ U) :
    actionHull π U S = actionHull π U Set.univ := by
  let W := actionHull π U S
  let N := W ⊓ ⨅ Y : L, W.comap (π Y)
  have hn (v : V) : v ∈ N ↔ v ∈ W ∧ ∀ Y, π Y v ∈ W := by
    simp only [N,Submodule.mem_inf,Submodule.mem_iInf,Submodule.mem_comap]
  have hU : U ≤ N := by
    intro v hv
    refine (hn v).mpr ⟨le_actionHull hv,fun Y => ?_⟩
    have hy := b.mem_span Y
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i,rfl⟩ := hy
      by_cases hi : b i ∈ S
      · exact actionHull_action hi (le_actionHull hv)
      · exact le_actionHull (hu i hi v hv)
    | zero => rw [map_zero,LinearMap.zero_apply]; exact W.zero_mem
    | add y z _ _ hy hz => rw [map_add,LinearMap.add_apply]; exact W.add_mem hy hz
    | smul a y _ hy => rw [map_smul,LinearMap.smul_apply]; exact W.smul_mem _ hy
  have hS (Y : L) (hy : Y ∈ S) (v : V) (hv : v ∈ N) : π Y v ∈ N := by
    obtain ⟨hw,hv'⟩ := (hn v).mp hv
    refine (hn _).mpr ⟨hv' Y,fun Z => ?_⟩
    have h := hv' ⁅Z,Y⁆
    rw [LieHom.map_lie,LieRing.of_associative_ring_bracket,LinearMap.sub_apply,
      Module.End.mul_apply,Module.End.mul_apply] at h
    exact (W.sub_mem_iff_left (actionHull_action hy (hv' Z))).mp h
  have hW : W ≤ N := fun _ hv => hv N hU hS
  refine le_antisymm (fun x hx => hx _ le_actionHull fun Y _ v hv => actionHull_action (Set.mem_univ Y) hv)
    (fun x hx => hx W le_actionHull fun Y _ v hv => ((hn v).mp (hW hv)).2 Y)

private theorem shift_eigen {a z : ℂ} {Y : L} {v : V} (ha : ⁅X,Y⁆ = a • Y)
    (hz : v ∈ (π X).eigenspace z) : π Y v ∈ (π X).eigenspace (a + z) := by
  have he := congrArg (fun F : Module.End ℂ V => F v) (congrArg π ha)
  rw [Module.End.mem_eigenspace_iff] at hz ⊢
  simp only [LieHom.map_lie,LieRing.of_associative_ring_bracket,LinearMap.sub_apply,
    Module.End.mul_apply,hz,map_smul,LinearMap.smul_apply] at he
  rw [add_smul]
  exact sub_eq_iff_eq_add.mp he

theorem lowerSpectrum_action {a : ℝ} {Y : L} (ha : ⁅X,Y⁆ = (a : ℂ) • Y) (hn : a ≤ 0)
    {t : ℝ} {v : V} (hv : v ∈ lowerSpectrum (π X) t) : π Y v ∈ lowerSpectrum (π X) t := by
  unfold lowerSpectrum at hv
  induction hv using Submodule.iSup_induction' with
  | mem c x hx =>
    have hlt : ((a : ℂ) + c.val).re < t := by
      rw [Complex.add_re,Complex.ofReal_re]; exact (add_le_of_nonpos_left hn).trans_lt c.property
    exact Submodule.mem_iSup_of_mem (⟨_,hlt⟩ : {z : ℂ // z.re < t}) (shift_eigen ha hx)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂

/-- The generated submodule lies in the original space plus strictly lower grades. -/
theorem IsRealAdBasis.hull_le (hd : IsRealAdBasis D b d) {z : ℂ}
    (ht : U ≤ (π D).eigenspace z) (hu : ∀ i, 0 ≤ d i → ∀ v ∈ U, π (b i) v ∈ U) :
    actionHull π U Set.univ ≤ U ⊔ lowerSpectrum (π D) z.re := by
  let S := b '' {i | d i < 0}
  have he : actionHull π U S = actionHull π U Set.univ :=
    actionHull_eq_univ b fun i hi => hu i (le_of_not_gt fun h => hi ⟨i,h,rfl⟩)
  rw [← he]
  intro x hx
  refine hx _ le_sup_left ?_
  rintro _ ⟨i,hi,rfl⟩ y hy
  change d i < 0 at hi
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hy
  rw [map_add]
  apply Submodule.mem_sup_right
  apply Submodule.add_mem _ _ (lowerSpectrum_action (hd i) hi.le hw)
  have hlt : ((d i : ℂ) + z).re < z.re := by
    rw [Complex.add_re,Complex.ofReal_re]; exact add_lt_of_neg_left _ hi
  exact Submodule.mem_iSup_of_mem (⟨_,hlt⟩ : {c : ℂ // c.re < z.re}) (shift_eigen (hd i) (ht hv))

/-- A strict spectral bound on `U` for an aligned direction persists on the
whole generated submodule. -/
theorem Aligned.hull_le (ha : Aligned D X) (hd : IsRealAdBasis D b d) (hf : IsRealAdBasis X b f)
    (hu : ∀ i, 0 ≤ d i → ∀ v ∈ U, π (b i) v ∈ U)
    {t : ℝ} (ht : U ≤ lowerSpectrum (π X) t) : actionHull π U Set.univ ≤ lowerSpectrum (π X) t := by
  let S := b '' {i | d i < 0}
  have he : actionHull π U S = actionHull π U Set.univ :=
    actionHull_eq_univ b fun i hi => hu i (le_of_not_gt fun h => hi ⟨i,h,rfl⟩)
  rw [← he]
  intro x hx
  refine hx _ ht ?_
  rintro _ ⟨i,hi,rfl⟩ y hy
  have hs := ha.signs _ _ _ (b.ne_zero i) (hf i) (hd i)
  have hn : f i ≤ 0 := le_of_not_gt fun h => (mul_neg_of_pos_of_neg h hi).not_ge hs
  exact lowerSpectrum_action (hf i) hn hy

end Langlands.RealReductive.VoganLieResolution
