import Langlands.Algebra.EulerCoinvariants
import Mathlib.Tactic.NoncommRing

/-! # Coinvariants for commuting endomorphisms of positive Euler weight -/

set_option autoImplicit false

namespace Langlands.Algebra

open scoped IsMulCommutative

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

local notation "E" => Module.End k V

/-- Commutation with an endomorphism as an endomorphism of its operator algebra. -/
def endomorphismCommutator (H : E) : Module.End k E :=
  LinearMap.mulLeft k H - LinearMap.mulRight k H

private theorem endomorphismCommutator_mul (H F G : E) :
    endomorphismCommutator H (F * G) =
      F * endomorphismCommutator H G + endomorphismCommutator H F * G := by
  change H * (F * G) - (F * G) * H = F * (H * G - G * H) + (H * F - F * H) * G
  noncomm_ring

/-- Over a field of characteristic zero, a nonzero module finite over the algebra generated
by commuting positive-weight endomorphisms has nonzero coinvariants for their images. -/
theorem iSup_range_ne_top_of_commuting_euler_generators [CharZero k] [Nontrivial V]
    (H : E) (s : Set E) (hcomm : s.Pairwise Commute)
    (hw : ∀ F ∈ s, ∃ d : ℕ, 0 < d ∧ H * F - F * H = (d : k) • F)
    (hfin : Module.Finite (Algebra.adjoin k s) V) :
    (⨆ F : s, LinearMap.range (F : E)) ≠ ⊤ := by
  let A := Algebra.adjoin k s
  let _ : IsMulCommutative A := Algebra.isMulCommutative_adjoin k hcomm
  let _ : Module.Finite A V := hfin
  have hl (c : k) (v : V) : algebraMap k A c • v = c • v := rfl
  let _ : IsScalarTower k A V := IsScalarTower.of_algebraMap_smul hl
  let Δ := endomorphismCommutator H
  have hΔ (F : E) (hF : F ∈ A) : Δ F ∈ A := by
    change F ∈ Algebra.adjoin k s at hF
    induction hF using Algebra.adjoin_induction with
    | mem F hF =>
      obtain ⟨d, _, hd⟩ := hw F hF
      change H * F - F * H ∈ A
      rw [hd]
      exact A.smul_mem (Algebra.subset_adjoin hF) _
    | algebraMap c =>
      change H * algebraMap k E c - algebraMap k E c * H ∈ A
      rw [← Algebra.commutes c H, sub_self]
      exact A.zero_mem
    | add F G hF hG hΔF hΔG =>
      rw [map_add]
      exact A.add_mem hΔF hΔG
    | mul F G hF hG hΔF hΔG =>
      change endomorphismCommutator H (F * G) ∈ A
      rw [endomorphismCommutator_mul]
      exact A.add_mem (A.mul_mem hF hΔG) (A.mul_mem hΔF hG)
  let δ : Derivation k A A :=
    { toLinearMap := (Δ.comp A.val.toLinearMap).codRestrict A.toSubmodule fun F => hΔ F F.2
      map_one_eq_zero' := by
        apply Subtype.ext
        change H * 1 - 1 * H = 0
        simp
      leibniz' := by
        intro F G
        apply Subtype.ext
        change endomorphismCommutator H ((F : E) * (G : E)) =
          (F : E) * endomorphismCommutator H (G : E) +
            (G : E) * endomorphismCommutator H (F : E)
        rw [endomorphismCommutator_mul]
        congr 1
        exact congrArg (fun a : A => (a : E))
          (mul_comm (⟨Δ F, hΔ F F.2⟩ : A) G) }
  let sA : Set A := Subtype.val ⁻¹' s
  have hgen : Algebra.adjoin k sA = ⊤ := Algebra.adjoin_adjoin_coe_preimage
  have hwA (F : A) (hF : F ∈ sA) : ∃ d : ℕ, 0 < d ∧ δ F = (d : k) • F := by
    obtain ⟨d, hd, he⟩ := hw F hF
    exact ⟨d, hd, Subtype.ext he⟩
  have hH (F : A) (v : V) : H (F • v) = δ F • v + F • H v := by
    change H ((F : E) v) = (H * (F : E) - (F : E) * H) v + (F : E) (H v)
    rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, sub_add_cancel]
  intro htop
  let J := Ideal.span sA • (⊤ : Submodule A V)
  let T : Submodule k V :=
    { carrier := J
      add_mem' := J.add_mem
      zero_mem' := J.zero_mem
      smul_mem' := fun c v hv => hl c v ▸ J.smul_mem (algebraMap k A c) hv }
  have hle : (⨆ F : s, LinearMap.range (F : E)) ≤ T := by
    apply iSup_le
    rintro F v ⟨w, rfl⟩
    let f : A := ⟨F, Algebra.subset_adjoin F.2⟩
    change f • w ∈ J
    exact Submodule.smul_mem_smul (R := A)
      (Ideal.subset_span (show f ∈ sA from F.2)) Submodule.mem_top
  have hJ : J = ⊤ := Submodule.eq_top_iff'.mpr fun v =>
    hle (htop.symm ▸ (Submodule.mem_top : v ∈ (⊤ : Submodule k V)))
  exact span_smul_top_ne_top_of_positive_euler_weights δ H hH hgen hwA hJ

end Langlands.Algebra
