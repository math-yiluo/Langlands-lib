import Langlands.Endoscopy.TwistedTransferFactor.ZPairMap
import Mathlib.Tactic.Group

namespace Langlands.Endoscopy.TwistedTransferFactor

open Topology

/-- Split the source into kernel and Weil coordinates, then detect the image by
removing the Weil coordinate in the target. -/
theorem zPairMap : ZPairMapStatement := by
  intro W E B _ _ _ _ _ _ _ _ p q hp hq i hi hqi c hc hpc
  let r : E → p.ker := fun x ↦ ⟨x / c (p x), (p.div_mem_ker_iff).mpr (hpc _).symm⟩
  have hr : Continuous r := (continuous_id.div' (hc.comp hp)).subtype_mk _
  have rc (x : E) : (r x).val * c (p x) = x := div_mul_cancel _ _
  have factor (ξ : E →* B) (h : IsZPairMap p q i ξ) (x : E) :
      i (r x) * ξ (c (p x)) = ξ x := by
    rw [← h.restrict, ← map_mul, rc]
  constructor
  · intro d hd
    let ξ : E →* B := {
      toFun := fun x ↦ i (r x) * d (p x)
      map_one' := by
        have e : r 1 = 1 := Subtype.ext (by simp [r])
        simp [e]
      map_mul' := by
        intro x y
        have hk : c (p x) * (r y).val = ((r x)⁻¹ * r (x * y)).val * c (p x) := by
          change c (p x) * (y / c (p y)) = (x / c (p x))⁻¹ *
            (x * y / c (p (x * y))) * c (p x)
          rw [map_mul, map_mul]
          simp only [div_eq_mul_inv]
          group
        have he := hd.conj _ _ _ hk
        rw [map_mul, map_inv] at he
        rw [map_mul, map_mul, mul_assoc (i (r x)), ← mul_assoc (d (p x)), he]
        group }
    have hξ : IsZPairMap p q i ξ := by
      refine ⟨(hi.continuous.comp hr).mul (hd.continuous.comp hp), ?_, ?_⟩
      · intro x
        change q (i (r x) * d (p x)) = _
        rw [map_mul, hqi, hd.over, one_mul]
      · intro h
        have hh : p h = 1 := h.property
        have rh : r h = h := Subtype.ext (by simp [r, hh])
        change i (r h) * d (p h) = _
        rw [rh, hh, map_one, mul_one]
    refine ⟨ξ, ⟨hξ, ?_⟩, ?_⟩
    · ext t
      have rt : r (c t) = 1 := Subtype.ext (by simp [r, hpc])
      change i (r (c t)) * d (p (c t)) = d t
      rw [rt, map_one, one_mul, hpc]
    · rintro η ⟨hη, he⟩
      ext x
      rw [← factor η hη x]
      change i (r x) * η.comp c (p x) = i (r x) * d (p x)
      rw [he]
  · intro ξ h
    refine ⟨⟨h.continuous.comp hc, fun t ↦ (h.over _).trans (hpc t), ?_⟩, ?_, ?_⟩
    · intro t x y e
      simpa only [MonoidHom.comp_apply, map_mul, h.restrict] using congrArg ξ e
    · let s : B → B := fun b ↦ b / ξ (c (q b))
      have hs : Continuous s := continuous_id.div' (h.continuous.comp (hc.comp hq))
      have es (x : E) : s (ξ x) = i (r x) := by
        dsimp [s]
        rw [h.over, div_eq_iff_eq_mul]
        exact (factor ξ h x).symm
      constructor
      · let f : E → p.ker × W := fun x ↦ (r x, p x)
        have hl : Function.LeftInverse (fun a : p.ker × W ↦ a.1.val * c a.2) f := rc
        have hf := hl.isEmbedding ((continuous_subtype_val.comp continuous_fst).mul
          (hc.comp continuous_snd)) (hr.prodMk hp)
        apply IsEmbedding.of_comp h.continuous (hs.prodMk hq)
        have heq : (fun b ↦ (s b, q b)) ∘ ξ = Prod.map i id ∘ f := by
          funext x
          exact Prod.ext (es x) (h.over x)
        rw [heq]
        exact (hi.isEmbedding.prodMap .id).comp hf
      · have e : Set.range ξ = s ⁻¹' Set.range i := by
          ext b
          constructor
          · rintro ⟨x, rfl⟩
            exact ⟨r x, (es x).symm⟩
          · rintro ⟨x, hx⟩
            refine ⟨x.val * c (q b), ?_⟩
            rw [map_mul, h.restrict, hx]
            exact div_mul_cancel _ _
        rw [e]
        exact hi.isClosed_range.preimage hs
    · intro A _ _ π hπ hπi
      refine ⟨π.comp (ξ.comp c), ⟨hπ.comp (h.continuous.comp hc), ?_⟩, ?_⟩
      · intro x
        simpa only [MonoidHom.comp_apply, map_mul, hπi, one_mul] using
          congrArg π (factor ξ h x)
      · rintro ρ ⟨_, hρ⟩
        ext t
        simpa only [MonoidHom.comp_apply, hpc] using hρ (c t)

end Langlands.Endoscopy.TwistedTransferFactor
