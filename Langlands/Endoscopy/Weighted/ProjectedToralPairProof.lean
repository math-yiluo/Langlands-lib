import Langlands.Endoscopy.Weighted.ProjectedToralPair
import Langlands.Endoscopy.Weighted.PairedToralLabelProof

/-! # Transport of the two projected toral arguments -/

noncomputable section

namespace Langlands.Endoscopy.Weighted

open Nonstandard CentralProjection Module Langlands.Ngo.Nonstandard

universe u

variable {L H G A B : BasedDatum.{0,0,0}} {K : Type u} [Field K]

/-- At the cover character of the second group attached to a character `χ` of the
first group with zero central restriction, the transported first point and the
second point take the same value. -/
theorem ProjectionSquare.transport_eq_of_central_zero {ψ : Isogeny A B}
    (h : ToralUnits ψ K) {x : CoverProjection L A K} {y : CoverProjection H B K}
    {φ : L.X →+ H.X × Dual ℤ (centralLattice G)} {z : CenterTangent G K}
    (hsq : ProjectionSquare G ψ x.characters y.characters φ)
    (hval : x.value = (y.value.coprod z).comp φ) {χ : L.X}
    (hχ : (centralPull L χ).1 = 0) :
    toralTransport ψ K h x.point (coverRestriction H B y.characters (φ χ).1) =
      y.point (coverRestriction H B y.characters (φ χ).1) := by
  obtain ⟨hH, hG⟩ := hsq.centers χ hχ
  rw [toralTransport_eval h x.point (hsq.restriction χ)]
  have hx : x.value χ = x.center (centralPull L χ).1 + x.derived (centralPull L χ).2 :=
    x.splits χ
  have hy : y.value (φ χ).1 =
      y.center (centralPull H (φ χ).1).1 + y.derived (centralPull H (φ χ).1).2 :=
    y.splits (φ χ).1
  rw [hχ, map_zero, zero_add] at hx
  rw [hH, map_zero, zero_add] at hy
  have hv : x.value χ = y.value (φ χ).1 + z (φ χ).2 := by
    rw [hval, AddMonoidHom.comp_apply, AddMonoidHom.coprod_apply]
  rw [hG, map_zero, add_zero] at hv
  change x.derived (x.characters (x.characters.symm (centralPull L χ).2)) =
    y.derived (y.characters (y.characters.symm (centralPull H (φ χ).1).2))
  rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, ← hx, ← hy, hv]

/-- `ProjectedToralPairStatement`: the projected points correspond under
`toralTransport`. -/
theorem projectedToralPair : ProjectedToralPairStatement.{u} := by
  rintro L H G A B K _ _ ψ h x y φ z hsq ⟨n, hn, hlift⟩ hval
  apply LinearMap.ext
  intro b
  -- The multiple `secondIndex ψ • b` has the integral pullback `a`.
  have hb : ψ.pull (ratMap B.X b) ∈ secondLattice ψ := ⟨b, rfl⟩
  obtain ⟨a, ha⟩ := (firstLattice A).nsmul_relIndex_mem hb
  have ha' : ratMap A.X a = secondIndex ψ • ψ.pull (ratMap B.X b) := ha
  -- Lift `n • (0, characters a)` to a character `χ` of `L`.
  obtain ⟨χ, hχ⟩ := AddMonoidHom.mem_range.mp (hlift (0, x.characters a))
  have hχ1 : (centralPull L χ).1 = 0 := by
    rw [hχ]
    simp
  have hχ2 : coverRestriction L A x.characters χ = n • a := by
    unfold coverRestriction
    rw [hχ, Prod.smul_snd, map_nsmul, AddEquiv.symm_apply_apply]
  -- The character of `B` attached to `χ` is `(n * secondIndex ψ) • b`.
  have hc : coverRestriction H B y.characters (φ χ).1 = (n * secondIndex ψ) • b := by
    apply characterRatMap_injective B
    apply ψ.pull.injective
    rw [hsq.restriction χ, hχ2]
    simp only [map_nsmul]
    rw [ha', smul_smul]
  have key := ProjectionSquare.transport_eq_of_central_zero h hsq hval hχ1
  rw [hc, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul] at key
  have hu : ((n * secondIndex ψ : ℕ) : K) ≠ 0 := by
    rw [Nat.cast_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hn) h.2.1.ne_zero
  exact mul_left_cancel₀ hu key

end Langlands.Endoscopy.Weighted
