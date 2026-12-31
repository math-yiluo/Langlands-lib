import Langlands.Representation.CuspidalInduction.SingleShift
/-! The two radical factors preserve the label when the end modules are
pure. In the intermediate module only one fixed vector is needed. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Langlands.Compact Langlands.Parahoric.Coefficients Langlands.SmoothRep CategoryTheory
universe u v
variable {G : Type u} [Group G] {K : Subgroup G} {W : Type v} [AddCommGroup W]
    [Module κ W] {ρ : Representation κ G W}

theorem translate_ne {v : W} (h : v ≠ 0) (g : G) : ρ g v ≠ 0 := by
  intro hz
  exact h (by simpa [← Module.End.mul_apply,← map_mul] using congrArg (ρ g⁻¹) hz)

theorem shift_twice (S : Submodule κ W) (u q : G) :
    (S.map (ρ q)).map (ρ u) = S.map (ρ (u*q)) := by
  rw [map_mul]
  ext v
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x,hx,rfl⟩
  rintro ⟨x,hx,rfl⟩
  exact ⟨ρ q x,⟨x,hx,rfl⟩,rfl⟩

theorem inverse_shift (S T : Submodule κ W) {m : G} (h : T = S.map (ρ m)) :
    S = T.map (ρ m⁻¹) := by
  rw [h,shift_twice,inv_mul_cancel,map_one]
  exact (Submodule.map_id _).symm

theorem shift_inverse {m : G} (norm : ∀ k, k ∈ K ↔ m*k*m⁻¹ ∈ K) (k : G) :
    k ∈ K ↔ m⁻¹*k*(m⁻¹)⁻¹ ∈ K := by
  simpa [mul_assoc] using (norm (m⁻¹*k*m)).symm

namespace AtPoint
variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    {V : Type (max u uk)} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    {L U Q : Subgroup G} [CompactSpace K] [CompactSpace L]
    (hK : InvertibleProOrder κ K)
    (D : AtPoint K L U Q) (smooth : IsSmooth π)
    {M M₀ : Subrepresentation (π.comp K.subtype)} {u q : G} {N : S κ L}

theorem two_shifts (sn : N.IsIrreducible) (sm : IsAtom M) (s₀ : IsAtom M₀)
    (start : M₀.toSubmodule ≤ D.part hK smooth N)
    (hu : u ∈ U) (hq : q ∈ Q)
    (nu : ∀ k, k ∈ K ↔ u*k*u⁻¹ ∈ K) (nq : ∀ k, k ∈ K ↔ q*k*q⁻¹ ∈ K)
    (lu : ∀ l ∈ L, ∀ r, r ∈ U ↔ l*r*l⁻¹ ∈ U)
    (lq : ∀ l ∈ L, ∀ r, r ∈ Q ↔ l*r*l⁻¹ ∈ Q)
    (tr : M.toSubmodule = M₀.toSubmodule.map (π (u*q)))
    (fu : ∃ w ∈ M, w ∈ fixedVectors π (U ⊓ K) ∧ w ≠ 0)
    (fq : ∃ w ∈ M, w ∈ fixedVectors π (Q ⊓ K) ∧ w ≠ 0) :
    M.toSubmodule ≤ D.part hK smooth N := by
  let c := conjugate_action (π := π) q nq
  let R := c.shift M₀
  have sr : IsAtom R := c.atom s₀
  have e : M.toSubmodule = R.toSubmodule.map (π u) :=
    tr.trans (shift_twice M₀.toSubmodule u q).symm
  apply D.shift_forward hK smooth sn sr sm _ hu nu lu e fq
  apply D.shift_along hK smooth sn s₀ sr start hq nq lq rfl
  obtain ⟨w,hw,inv,nz⟩ := fu
  have hit : π u⁻¹ w ∈ R.toSubmodule := by
    rw [inverse_shift _ _ e]
    exact ⟨w,hw,rfl⟩
  exact ⟨π u⁻¹ w,hit,shift_fixed (shift_inverse (shift_normal hu nu)) inv,translate_ne nz _⟩

theorem same_type (sn : N.IsIrreducible) (sm : IsAtom M) (s₀ : IsAtom M₀)
    (h : M.toSubmodule ≤ D.part hK smooth N) (k : M₀.toSubmodule ≤ D.part hK smooth N) :
    Nonempty ((Factors.restricted K smooth).subrepresentation M₀ ≅
      (Factors.restricted K smooth).subrepresentation M) := by
  have hi := ind_irreducible D.D hK (D.levi_units hK) D.product N sn
  obtain ⟨a⟩ := (Blocks.atom_iff hK (X := Factors.restricted K smooth) hi M₀ s₀).mp k
  obtain ⟨b⟩ := (Blocks.atom_iff hK (X := Factors.restricted K smooth) hi M sm).mp h
  exact ⟨a.symm ≪≫ b⟩

end AtPoint
end CuspidalInduction
