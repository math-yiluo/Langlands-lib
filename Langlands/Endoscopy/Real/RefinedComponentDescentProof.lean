import Langlands.Endoscopy.Real.RefinedComponentDescentStatement

/-! # Descent and inflation of component characters -/

namespace Langlands.Endoscopy.Real

universe u v w

/-- A character killing the kernel of a surjection factors uniquely through it. -/
private theorem descendCharacter {D : Type u} [Group D] {C : Type v} [Group C]
    (p : D →* C) (hp : Function.Surjective p) (ξ : D →* ℂˣ) (hξ : p.ker ≤ ξ.ker) :
    ∃! η : C →* ℂˣ, η.comp p = ξ := by
  let e := p.liftOfSurjective (G₃ := ℂˣ) hp
  have h : (e ⟨ξ, hξ⟩).comp p = ξ := congrArg Subtype.val (e.symm_apply_apply ⟨ξ, hξ⟩)
  exact ⟨_, h, fun _ h' => (MonoidHom.cancel_right hp).mp (h'.trans h.symm)⟩

/-- Descend labels trivial on the refinement kernel and identify their extension
fibres by inflation, compatibly with twisting by quotient characters. -/
theorem refinedComponentDescent : RefinedComponentDescentStatement.{u, v, w} := by
  intro D _ C _ A _ p hp q
  have hp₀ : Function.Surjective (componentKernelMap p q) := by
    intro c
    obtain ⟨d, hd⟩ := hp c.val
    have hd₀ : q (p d) = 1 := (congrArg q hd).trans c.property
    exact ⟨⟨d, hd₀⟩, Subtype.ext hd⟩
  constructor
  · intro ξ
    constructor
    · intro hξ
      apply descendCharacter _ hp₀
      intro x hx
      exact hξ x (congrArg Subtype.val (MonoidHom.mem_ker.mp hx))
    · rintro ⟨η, rfl, _⟩ x hx
      change η (componentKernelMap p q x) = 1
      rw [show componentKernelMap p q x = 1 from Subtype.ext hx, map_one]
  intro η
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro ρ σ h
    apply Subtype.ext
    exact (MonoidHom.cancel_right hp).mp (congrArg Subtype.val h)
  · intro τ
    have hker : p.ker ≤ τ.val.ker := by
      intro d hd
      have hpd : p d = 1 := hd
      let x : (q.comp p).ker := ⟨d, by change q (p d) = 1; rw [hpd, map_one]⟩
      change τ.val d = 1
      calc
        τ.val d = η (componentKernelMap p q x) := DFunLike.congr_fun τ.property x
        _ = 1 := by rw [show componentKernelMap p q x = 1 from Subtype.ext hpd, map_one]
    obtain ⟨ρ, hρ, _⟩ := descendCharacter p hp τ.val hker
    have hres : ρ.comp q.ker.subtype = η := by
      apply (MonoidHom.cancel_right hp₀).mp
      change (ρ.comp p).comp (q.comp p).ker.subtype = η.comp (componentKernelMap p q)
      rw [hρ]
      exact τ.property
    exact ⟨⟨ρ, hres⟩, Subtype.ext hρ⟩
  · intro ρ χ
    exact Subtype.ext (MonoidHom.ext fun _ => rfl)

end Langlands.Endoscopy.Real
