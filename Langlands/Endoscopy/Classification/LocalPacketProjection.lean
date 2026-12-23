import Langlands.Endoscopy.Classification.LocalPacketRecovery

/-! # Recovering a paired packet from a reference determinant action -/

noncomputable section
namespace Langlands.Endoscopy.ECR.Spectrum
open Packet
open scoped Classical
universe u v w i g r
variable {C : Catalog.{u,v,w}} (S : Spectrum.{u,v,w,g,r} C) {P : Parameter.{u,v,w,i} C}
    (L : S.PacketAt P) (M : S.PacketAt P)

/-- In the disconnected case only the reference packet is required
to carry the determinant action. -/
def ReferenceComponents : Prop :=
  C.kind P.group = .evenO → S.ComponentTests P.group ∧
    ∃ t : S.DetTwist P.group, Nonempty (t.PacketAction M)

private theorem coeff_absent (π : S.Irr P.group) (h : ¬ ∃ j, L.label j = π)
    (b : P.family.Full) : L.packetVector b π = 0 := by
  rw [PairedPacket.packetVector, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hj : L.label j ≠ π := fun e => h ⟨j,e⟩
  simp [hj]

private theorem coeff_at_zero (hl : L.MultiplicityFree) (π : S.Irr P.group) :
    L.packetVector 0 π = 0 ∨ L.packetVector 0 π = 1 := by
  by_cases h : ∃ j, L.label j = π
  · obtain ⟨j, rfl⟩ := h
    right
    rw [L.packetVector_label hl, AddChar.map_zero_eq_one]
  exact .inl (S.coeff_absent L π h 0)

private theorem coeff_at_label (hl : L.MultiplicityFree) (x : A P.I) (j : L.Occ) :
    L.packetVector (P.family.centralRelations.mkQ x) (L.label j) = 1 ∨
      L.packetVector (P.family.centralRelations.mkQ x) (L.label j) = -1 := by
  rw [L.packetVector_label hl, ← mul_self_eq_one_iff, ← AddChar.map_add_eq_mul, ← map_add,
    show x + x = 0 by exact funext fun k => CharTwo.add_self_eq_zero (x k), map_zero,
    AddChar.map_zero_eq_one]

private theorem coeff_bound (hl : L.MultiplicityFree) (x : A P.I) (π : S.Irr P.group) :
    let z := L.packetVector (P.family.centralRelations.mkQ x) π
    z = 0 ∨ z = 1 ∨ z = -1 := by
  by_cases h : ∃ j, L.label j = π
  · obtain ⟨j, rfl⟩ := h
    exact .inr (S.coeff_at_label L hl x j)
  exact .inl (S.coeff_absent L π h _)

private theorem extremal {a b c : ℂ} (d : ZMod 2)
    (ha : a = 0 ∨ a = 1 ∨ a = -1) (hb : b = 0 ∨ b = 1 ∨ b = -1)
    (hc : c = 1 ∨ c = -1) (h : a + parityCharacter d * b = c + c) : a = c := by
  have hsign : parityCharacter d = 1 ∨ parityCharacter d = -1 := by
    by_cases e : d = 0 <;> simp [parityCharacter, e]
  have hb' : parityCharacter d * b = 0 ∨ parityCharacter d * b = 1 ∨
      parityCharacter d * b = -1 := by
    rcases hb with rfl | rfl | rfl <;> rcases hsign with e | e <;> norm_num [e]
  rcases ha with rfl | rfl | rfl <;> rcases hc with rfl | rfl <;>
    rcases hb' with e | e | e <;> first | rfl | norm_num [e] at h

/-- On the selected component form the sum with the signed determinant
twist. On the complementary component that sum vanishes. -/
theorem projected_packet (hi : LinearIndependent ℂ (S.theta P.group))
    (split : S.ComponentTests P.group) {t : S.DetTwist P.group} (act : t.PacketAction M)
    (h : ∀ s f, S.Support P s f → S.distribution P L s f = S.distribution P M s f)
    (x : A P.I) :
    let b := P.family.centralRelations.mkQ x
    L.packetVector b + parityCharacter (P.family.det x) • (L.packetVector b).mapDomain t.twist =
      M.packetVector b + M.packetVector b := by
  let b := P.family.centralRelations.mkQ x
  let d := P.family.det x
  change L.packetVector b + parityCharacter d • (L.packetVector b).mapDomain t.twist =
    M.packetVector b + M.packetVector b
  have sq : parityCharacter d * parityCharacter d = 1 := by
    rw [← AddChar.map_add_eq_mul, CharTwo.add_self_eq_zero, AddChar.map_zero_eq_one]
  have opp : parityCharacter d * parityCharacter (d + 1) = -1 := by
    rw [← AddChar.map_add_eq_mul, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    simp [parityCharacter]
  apply S.realize_injective hi
  funext f
  obtain ⟨f₁,f₂,h₁,h₂,ha⟩ := split.split d f
  have eq : S.realize P.group (L.packetVector b) f₁ = S.realize P.group (M.packetVector b) f₁ := by
    have hf := (S.support_shift P x f₁).mpr (S.support_of_component h₁)
    unfold b
    rw [PairedPacket.packetVector, PairedPacket.packetVector,
      ← S.weightedValue_eq L (fun π => Finsupp.single π 1),
      ← S.weightedValue_eq M (fun π => Finsupp.single π 1),
      S.weightedValue_single, S.weightedValue_single, ← S.distribution_shift,
      ← S.distribution_shift, h _ _ hf]
  have hz : S.realize P.group (M.packetVector b) f₂ = 0 := by
    rw [PairedPacket.packetVector, ← S.weightedValue_eq M (fun π => Finsupp.single π 1)]
    exact act.vanish t.commutes_single x h₂
  rw [S.realize_add_test ha, S.realize_add_test ha]
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    t.realize_twist _ h₁, t.realize_twist _ h₂, ← mul_assoc, sq, opp, eq, hz,
    one_mul, neg_one_mul, add_neg_cancel, add_zero]

theorem packetVector_eq_of_reference (hl : L.MultiplicityFree) (hm : M.MultiplicityFree)
    (hi : LinearIndependent ℂ (S.theta P.group)) (hc : S.ReferenceComponents M)
    (h : ∀ s f, S.Support P s f → S.distribution P L s f = S.distribution P M s f)
    (b : P.family.Full) : L.packetVector b = M.packetVector b := by
  by_cases he : C.kind P.group = .evenO
  · obtain ⟨split,t,⟨act⟩⟩ := hc he
    have hp (x : A P.I) (π : S.Irr P.group) :
        let b := P.family.centralRelations.mkQ x
        L.packetVector b π + parityCharacter (P.family.det x) * L.packetVector b (t.twist π) =
          M.packetVector b π + M.packetVector b π := by
      have e := congrArg (fun v : S.Irr P.group →₀ ℂ => v π)
        (S.projected_packet L M hi split act h x)
      have et := Finsupp.mapDomain_apply_of_injective t.twist.injective
        (L.packetVector (P.family.centralRelations.mkQ x)) (t.twist π)
      rw [t.involutive] at et
      simpa only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, et] using e
    obtain ⟨x,rfl⟩ := P.family.centralRelations.mkQ_surjective b
    ext π
    by_cases hmπ : ∃ j, M.label j = π
    · obtain ⟨j, rfl⟩ := hmπ
      exact extremal _ (S.coeff_bound L hl x _) (S.coeff_bound L hl x _)
        (S.coeff_at_label M hm x j) (hp x _)
    have hlπ : ¬ ∃ j, L.label j = π := by
      rintro ⟨j,rfl⟩
      have e := hp 0 (L.label j)
      simp only [map_zero, AddChar.map_zero_eq_one, one_mul, S.coeff_absent M _ hmπ,
        L.packetVector_label hl] at e
      rcases S.coeff_at_zero L hl (t.twist (L.label j)) with h0 | h0 <;> norm_num [h0] at e
    rw [S.coeff_absent L π hlπ, S.coeff_absent M π hmπ]
  exact S.packetVector_eq_of_supported L M hi (fun e => (he e).elim) h b

private def evalForm (s : A P.I) : (S.Irr P.group → ℂ) →ₗ[ℂ] ℂ :=
  (↑(C.kind P.group).index : ℂ)⁻¹ •
    ∑ j, L.pairing j (P.family.centralRelations.mkQ (s + P.sArthur)) • LinearMap.proj (L.label j)

private theorem evalForm_apply (s : A P.I) (f : S.Test P.group) :
    S.evalForm L s (fun π => S.theta P.group π f) = S.distribution P L s f := by
  simp [evalForm, distribution, LinearMap.sum_apply]

theorem matches_of_reference {T : A P.I → S.Test P.group → Prop}
    (hl : L.MultiplicityFree) (hm : M.MultiplicityFree)
    (hi : LinearIndependent ℂ (S.theta P.group)) (hc : S.ReferenceComponents M)
    (span : S.SpansSupport P T)
    (eq : ∀ s f, T s f → S.distribution P L s f = S.distribution P M s f) :
    L.Matches M (Equiv.refl _) (AddEquiv.refl _) := by
  apply L.matches_of_packetVector M hl hm
  apply S.packetVector_eq_of_reference L M hl hm hi hc
  intro s f hf
  rw [← S.evalForm_apply, ← S.evalForm_apply]
  apply LinearMap.eqOn_span _ (span s f hf)
  rintro _ ⟨t, ht, rfl⟩
  rw [S.evalForm_apply, S.evalForm_apply, eq _ _ ht]

end Langlands.Endoscopy.ECR.Spectrum
