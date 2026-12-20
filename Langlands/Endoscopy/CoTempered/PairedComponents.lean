import Langlands.Endoscopy.CoTempered.PairedExtension
import Langlands.Endoscopy.ECR.SupportedBranching

/-! # Weighted packet characters on the full even orthogonal group -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.PairedExtension
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet
open scoped Classical

universe u v w i g r o

/-- A weighted packet sum that agrees with the packet distribution at `s` on
the tests allowed by the support clause agrees with it on all tests. In the
full even orthogonal case the weights must change by the determinant sign of
`s` under the determinant twist. Both sides then vanish on tests supported on
the other component. -/
theorem full_character {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} (s : A (B.P x).I)
    (z : (B.packet x).Support → ℂ)
    (cov : B.C.kind (B.P x).group = .evenO → B.S.ComponentTests (B.P x).group ∧
      ∃ (t : B.S.DetTwist (B.P x).group) (a : t.PacketAction (B.packet x)),
        ∀ j, z ((B.packet x).toSupport (a.perm j)) =
          parityCharacter ((B.P x).family.det s) * z ((B.packet x).toSupport j))
    (hs : ∀ h, B.S.Support (B.P x) s h →
      (↑(B.C.kind (B.P x).group).index : ℂ)⁻¹ * ∑ j, B.sign x j (B.P x).sArthur *
          (z ((B.packet x).toSupport j) * (B.group x).theta ((B.packet x).label j) h) =
        B.S.distribution (B.P x) (B.packet x) s h) :
    ∀ h, (↑(B.C.kind (B.P x).group).index : ℂ)⁻¹ * ∑ j, B.sign x j (B.P x).sArthur *
          (z ((B.packet x).toSupport j) * (B.group x).theta ((B.packet x).label j) h) =
        B.S.distribution (B.P x) (B.packet x) s h := by
  intro h
  by_cases he : B.C.kind (B.P x).group = .evenO
  swap
  · exact hs h (fun e => (he e).elim)
  obtain ⟨T, t, a, hz⟩ := cov he
  obtain ⟨h₁, h₂, h₁c, h₂c, hsplit⟩ := T.split ((B.P x).family.det s) h
  have hθ : ∀ c, (B.group x).theta c h = (B.group x).theta c h₁ + (B.group x).theta c h₂ :=
    hsplit
  have htr : ∀ c, (B.group x).theta (t.twist c) h₂ =
      parityCharacter ((B.P x).family.det s + 1) * (B.group x).theta c h₂ :=
    fun c => t.trace c _ h₂ h₂c
  have hdet : (B.P x).family.det (s + (B.P x).sArthur) = (B.P x).family.det s := by
    rw [map_add, (B.P x).det_sArthur, add_zero]
  have hsign : ∀ j, B.sign x (a.perm j) (B.P x).sArthur = B.sign x j (B.P x).sArthur := by
    intro j
    unfold PacketTable.sign
    rw [a.weight, (B.P x).det_sArthur, AddChar.map_zero_eq_one, one_mul]
  have hpm : parityCharacter ((B.P x).family.det s) *
      parityCharacter ((B.P x).family.det s + 1) = -1 := by
    rw [← AddChar.map_add_eq_mul, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    simp [parityCharacter]
  -- The weighted sum vanishes on the other component.
  set F : (B.packet x).Occ → ℂ := fun j => B.sign x j (B.P x).sArthur *
    (z ((B.packet x).toSupport j) * (B.group x).theta ((B.packet x).label j) h₂) with hF
  have hperm : ∀ j, F (a.perm j) = -F j := by
    intro j
    simp only [hF]
    rw [hsign, hz, a.label, htr]
    linear_combination (B.sign x j (B.P x).sArthur * z ((B.packet x).toSupport j) *
      (B.group x).theta ((B.packet x).label j) h₂) * hpm
  have hF0 : ∑ j, F j = 0 := by
    have e : ∑ j, F j = -∑ j, F j := by
      calc ∑ j, F j = ∑ j, F (a.perm j) := (Equiv.sum_comp a.perm F).symm
        _ = -∑ j, F j := by simp only [hperm, Finset.sum_neg_distrib]
    linear_combination e / 2
  -- The packet distribution vanishes on the other component.
  have hR₂ := a.vanish t.commutes_single (s + (B.P x).sArthur) (f := h₂) (by rw [hdet]; exact h₂c)
  have eR : ∀ f, B.S.distribution (B.P x) (B.packet x) s f =
      (↑(B.C.kind (B.P x).group).index : ℂ)⁻¹ * B.S.weightedValue (B.packet x)
        (fun π => Finsupp.single π 1)
        ((B.P x).family.centralRelations.mkQ (s + (B.P x).sArthur)) f := by
    intro f
    rw [ECR.Spectrum.weightedValue_single]
    rfl
  have eL : ∑ j, B.sign x j (B.P x).sArthur *
      (z ((B.packet x).toSupport j) * (B.group x).theta ((B.packet x).label j) h) =
      ∑ j, B.sign x j (B.P x).sArthur *
        (z ((B.packet x).toSupport j) * (B.group x).theta ((B.packet x).label j) h₁) +
      ∑ j, F j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hθ, hF]
    ring
  have h1 := hs h₁ (ECR.Spectrum.support_of_component _ h₁c)
  rw [eL, hF0, add_zero, h1, eR, eR, B.S.weightedValue_add_test (B.packet x) _ _ hsplit, hR₂,
    add_zero]

end Langlands.Endoscopy.CoTempered.PairedExtension
