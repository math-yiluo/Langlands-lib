import Langlands.Endoscopy.CoTempered.MixedPairing

/-! # Coefficients in the Aubert comparison of packets -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet ECR
open scoped Classical

universe u v w i g r o a
namespace MixedPairing

section Fibers
variable {I J H : Type*} [AddCommGroup H] (L : PairedPacket I H)

/-- The signed operation is constant on labels, even when the weights vary
among occurrences of one label. -/
private theorem image_coeff (e : I ≃ J) (ε : I → ℂ) (b : H) (π : I) :
    (∑ j, L.pairing j b • image e ε (L.label j)) (e π) = L.fiberSum π b * ε π := by
  rw [Finsupp.finsetSum_apply, PairedPacket.fiberSum,
    ← Finset.sum_subtype (Finset.univ.filter (fun j => L.label j = π))
      (p := fun j => L.label j = π) (by simp) (fun j => L.pairing j b),
    Finset.sum_mul, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : L.label j = π <;> simp [image, h]

private theorem norm_fiberSum_le (π : I) (b : H)
    (h : ∀ j, L.pairing j b = 1 ∨ L.pairing j b = -1) :
    ‖L.fiberSum π b‖ ≤ (L.multiplicity π : ℝ) := by
  have hn (j : L.Fiber π) : ‖L.pairing j.val b‖ = 1 := by
    rcases h j.val with h' | h' <;> simp [h']
  unfold PairedPacket.fiberSum
  refine (norm_sum_le _ _).trans_eq ?_
  simp [hn, PairedPacket.multiplicity]

private theorem norm_fiberSum_zero (π : I) :
    ‖L.fiberSum π 0‖ = (L.multiplicity π : ℝ) := by
  simp [PairedPacket.fiberSum, AddChar.map_zero_eq_one, PairedPacket.multiplicity]

private theorem fiberSum_one {π : I} (j : L.Occ) (hj : L.label j = π)
    (h : L.multiplicity π = 1) (b : H) : L.fiberSum π b = L.pairing j b := by
  obtain ⟨k, hk⟩ := Fintype.card_eq_one_iff.mp (show Fintype.card (L.Fiber π) = 1 from h)
  unfold PairedPacket.fiberSum
  refine Fintype.sum_eq_single (⟨j, hj⟩ : L.Fiber π) ?_
  exact fun l hl => (hl ((hk l).trans (hk _).symm)).elim
end Fibers

section Characters
variable {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C}
  {P Q : ECR.Parameter.{u,v,w,i} C}
  {L : Spectrum.PacketAt.{u,v,w,i,g,r,o} S P} {M : Spectrum.PacketAt.{u,v,w,i,g,r,o} S Q}

private theorem distribution_sum (M : S.PacketAt Q) (t : A Q.I)
    {n : ℕ} {f : S.Test Q.group} {g : Fin n → S.Test Q.group}
    (h : ∀ π, S.theta Q.group π f = ∑ j, S.theta Q.group π (g j)) :
    S.distribution Q M t f = ∑ j, S.distribution Q M t (g j) := by
  simp only [Spectrum.distribution, h, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Extend the identity at a fixed pair of representatives, then read off the
coefficient of the dual label using independence of full characters. -/
private theorem supported_coeff (e : S.Irr P.group ≃ S.Irr Q.group) (ε : S.Irr P.group → ℂ)
    (s : A P.I) (t : A Q.I) (β : ℂ)
    (ht : C.kind Q.group = .evenO → S.TwistComparison L M (image e ε))
    (hd : Q.family.det t = P.family.det s) (hi : LinearIndependent ℂ (S.theta Q.group))
    (hs : ∀ f, S.Support Q t f →
      S.weightedValue L (image e ε) (P.family.centralRelations.mkQ (s + P.sArthur)) f =
      β * S.weightedValue M (fun π => Finsupp.single π 1)
        (Q.family.centralRelations.mkQ (t + Q.sArthur)) f) (π : S.Irr P.group) :
    L.fiberSum π (P.family.centralRelations.mkQ (s + P.sArthur)) * ε π =
      β * M.fiberSum (e π) (Q.family.centralRelations.mkQ (t + Q.sArthur)) := by
  let b := P.family.centralRelations.mkQ (s + P.sArthur)
  let c := Q.family.centralRelations.mkQ (t + Q.sArthur)
  have hv : (∑ j, L.pairing j b • image e ε (L.label j)) =
      β • ∑ k, M.pairing k c • Finsupp.single (M.label k) (1 : ℂ) := by
    apply S.realize_injective hi
    funext f
    rw [map_smul, Pi.smul_apply, smul_eq_mul, ← S.weightedValue_eq L (image e ε),
      ← S.weightedValue_eq M (fun π => Finsupp.single π 1)]
    by_cases he : C.kind Q.group = .evenO
    · let T := ht he
      obtain ⟨f₁, f₂, h₁, h₂, ha⟩ := T.tests.split (Q.family.det t) f
      have hl := T.left.vanish T.commutes (s + P.sArthur) (f := f₂) (by
        rw [map_add, P.det_sArthur, add_zero, ← hd]
        exact h₂)
      have hr := T.right.vanish T.target.commutes_single (t + Q.sArthur) (f := f₂) (by
        rw [map_add, Q.det_sArthur, add_zero]
        exact h₂)
      unfold b c
      rw [S.weightedValue_add_test L _ _ ha, S.weightedValue_add_test M _ _ ha,
        hl, hr, add_zero, add_zero]
      exact hs f₁ (S.support_of_component h₁)
    · exact hs f (fun h => (he h).elim)
  have hm := image_coeff M (Equiv.refl _) (fun _ => 1) c (e π)
  rw [mul_one] at hm
  rw [← image_coeff L e ε _ π, hv, Finsupp.smul_apply, smul_eq_mul]
  exact congrArg (β * ·) hm
end Characters

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
  {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
  {x y : Key K} (T : Comparison D x y)

private theorem beta_sq (s : A (B.P x).I) : T.beta s ^ 2 = 1 := by
  rw [Comparison.beta, mul_pow, (T.pos s).beta_sq, (T.neg s).beta_sq, one_mul]

/-- Compare the two normalized distributions on matching tests and cancel
their common index. The two factor signs are taken at the same `s`. -/
private theorem coefficients (hi : B.Independent y) (he : D.ECR2 y)
    (π : B.S.Irr (B.P x).group) (s : A (B.P x).I) :
    (B.packet x).fiberSum π ((B.P x).family.centralRelations.mkQ (s + (B.P x).sArthur)) *
      T.sign π = T.beta s * (B.packet y).fiberSum (T.dual π)
        ((B.P y).family.centralRelations.mkQ (T.move s + (B.P y).sArthur)) := by
  refine supported_coeff T.dual T.sign s (T.move s) (T.beta s) T.twists (T.det s) hi ?_ π
  intro f hf
  obtain ⟨n, t, h, hθ, hm, hc⟩ := T.commute s f hf
  have hs : (↑(B.C.kind (B.P x).group).index : ℂ)⁻¹ * B.S.weightedValue (B.packet x)
      (image T.dual T.sign) ((B.P x).family.centralRelations.mkQ (s + (B.P x).sArthur)) f =
      T.beta s * B.S.distribution (B.P y) (B.packet y) (T.move s) f := by
    rw [hc, distribution_sum (B.packet y) (T.move s) hθ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(T.pos s).compare, (T.neg s).compare,
      ← he (T.move s) (t j) (hm j).1 (h j) (hm j).2, mul_mul_mul_comm]
    rfl
  have hn : (↑(B.C.kind (B.P y).group).index : ℂ) ≠ 0 := by
    cases B.C.kind (B.P y).group <;> norm_num [Kind.index]
  rw [T.kind, Spectrum.distribution, mul_left_comm (T.beta s)] at hs
  rw [Spectrum.weightedValue_single]
  exact mul_left_cancel₀ (inv_ne_zero hn) hs

private theorem norm_sign {z : ℂ} (hz : z ^ 2 = 1) : ‖z‖ = 1 := by
  rcases sq_eq_one_iff.mp hz with h | h <;> simp [h]

private theorem double_zero {ι : Type*} (s : A ι) : s + s = 0 := by
  funext j
  exact CharTwo.add_self_eq_zero (s j)

private theorem multiplicities (hx : B.Paired x) (hy : B.Paired y)
    (hi : B.Independent y) (he : D.ECR2 y) (π : B.S.Irr (B.P x).group) :
    (B.packet y).multiplicity (T.dual π) = (B.packet x).multiplicity π := by
  have eq (s : A (B.P x).I) :
      ‖(B.packet x).fiberSum π ((B.P x).family.centralRelations.mkQ (s + (B.P x).sArthur))‖ =
      ‖(B.packet y).fiberSum (T.dual π)
        ((B.P y).family.centralRelations.mkQ (T.move s + (B.P y).sArthur))‖ := by
    have h := congrArg (fun z : ℂ => ‖z‖) (coefficients T hi he π s)
    simpa only [norm_mul, norm_sign (T.sign_sq π), norm_sign (beta_sq T s), mul_one, one_mul] using h
  apply Nat.cast_injective (R := ℝ)
  apply le_antisymm
  · have h := eq (T.move.symm (B.P y).sArthur)
    rw [T.move.apply_symm_apply, double_zero, map_zero, norm_fiberSum_zero] at h
    rw [← h]
    exact norm_fiberSum_le _ _ _ (fun j => hx.2 j _)
  · have h := eq (B.P x).sArthur
    rw [double_zero, map_zero, norm_fiberSum_zero] at h
    rw [h]
    exact norm_fiberSum_le _ _ _ (fun k => hy.2 k _)

private theorem sign_add (j : (B.packet x).Occ) (s t : A (B.P x).I) :
    B.sign x j (s + t) = B.sign x j s * B.sign x j t := by
  rw [PacketTable.sign, map_add, AddChar.map_add_eq_mul]
  rfl

private theorem sign_ne_zero (j : (B.packet x).Occ) (s : A (B.P x).I) : B.sign x j s ≠ 0 :=
  (AddChar.val_isUnit _ _).ne_zero

end MixedPairing

open MixedPairing in
/-- Aubert comparison retaining all multiplicities, with individual pairing
identities at labels of multiplicity one. -/
theorem mixedPairing : MixedPairingStatement.{u,v,w,i,g,r,o,a} := by
  intro W _ _ K B D x y T hx hy hi he
  have hm := multiplicities T hx hy hi he
  refine ⟨hm, ?_⟩
  intro j k hj hk
  have h (s : A (B.P x).I) :
      B.sign x j (s + (B.P x).sArthur) * T.sign ((B.packet x).label j) =
        T.beta s * B.sign y k (T.move s + (B.P y).sArthur) := by
    have hc := coefficients T hi he ((B.packet x).label j) s
    rw [fiberSum_one _ j rfl hj, fiberSum_one _ k hk ((hm _).trans hj)] at hc
    exact hc
  have h₀ := h 0
  rw [map_zero, zero_add, zero_add] at h₀
  refine ⟨h₀.symm, ?_⟩
  intro s
  have hb : T.beta s ≠ 0 := by
    intro hz
    have hs := beta_sq T s
    simp [hz] at hs
  apply (div_eq_div_iff (sign_ne_zero j s) hb).mpr
  apply mul_right_cancel₀ (sign_ne_zero k (B.P y).sArthur)
  have hs := h s
  rw [sign_add, sign_add, mul_assoc, h₀] at hs
  calc
    _ = T.beta s * (B.sign y k (T.move s) * B.sign y k (B.P y).sArthur) := by ac_rfl
    _ = _ := hs.symm.trans (by ac_rfl)

end Langlands.Endoscopy.CoTempered
