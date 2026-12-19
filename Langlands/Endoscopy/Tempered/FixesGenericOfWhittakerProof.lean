import Langlands.Endoscopy.Tempered.FixesGenericOfWhittakerStatement
import Langlands.Representation.Whittaker.Transport

/-! # Fixing generic summands via Whittaker functionals

If a component of the difference from the identity were invertible, its
inverse would give a Whittaker functional detecting that difference.
-/

namespace Langlands.Endoscopy.Tempered
open Whittaker

universe g x v j i

/-- A preserved nonzero functional spanning the Whittaker space forces the
operator to fix every generic summand. -/
theorem fixesGenericOfWhittaker : FixesGenericOfWhittakerStatement.{g, x, v, j, i} := by
  intro G _ _ J X _ _ R T D U χ hdim hpres a ha y
  obtain ⟨b, i⟩ := a
  let S := D b
  have hi : Nontrivial (functionals U χ (S.rep i)) := ha
  obtain ⟨ℓ, hℓ⟩ := exists_ne (0 : functionals U χ (S.rep i))
  let E := (T b).comp (S.inc i) - S.inc i
  -- A left inverse of E would extend ℓ to the ambient representation along E.
  have noLeftInv (p : (R b).IntertwiningMap (S.rep i)) (hp : ∀ z, p (E z) = z) : False := by
    let φ := functionalsComap p ℓ
    have hφ (z) : φ.val (E z) = ℓ.val z := by
      simp only [φ, functionalsComap_apply, hp]
    have hne : φ ≠ 0 := by
      intro h
      apply hℓ
      refine Subtype.ext (LinearMap.ext fun z => ?_)
      rw [← hφ, h]
      rfl
    have hb := nontrivial_of_ne φ 0 hne
    obtain ⟨Ω, hΩ, hT⟩ := hpres b hb
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' Ω hΩ).mp (hdim b hb) φ
    apply hℓ
    refine Subtype.ext (LinearMap.ext fun z => ?_)
    rw [← hφ, ← hc]
    change c * Ω.val (T b (S.inc i z) - S.inc i z) = 0
    rw [map_sub]
    exact mul_eq_zero_of_right c (sub_eq_zero.mpr (LinearMap.congr_fun hT (S.inc i z)))
  -- By irreducibility, any nonzero component would give such a left inverse.
  have hE : E y = 0 := by
    rw [← S.total (E y)]
    refine Finset.sum_eq_zero fun j _ => ?_
    have := S.irr i
    have := S.irr j
    let F := (S.proj j).comp E
    rcases Representation.IsIrreducible.bijective_or_eq_zero F with hbij | hzero
    · let e := F.ofBijective hbij
      exact (noLeftInv (e.symm.toIntertwiningMap.comp (S.proj j))
        (fun z => e.toLinearEquiv.symm_apply_apply z)).elim
    · have hz : S.proj j (E y) = 0 := congrArg (fun f => f y) hzero
      rw [hz, map_zero]
  exact sub_eq_zero.mp hE

end Langlands.Endoscopy.Tempered
