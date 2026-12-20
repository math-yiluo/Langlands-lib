import Langlands.Endoscopy.ECR.JordanShortening
import Langlands.Endoscopy.ECR.DerivativeRank
import Langlands.Endoscopy.ECR.ScalarRecursion

/-! # The top derivative at repeated Jordan blocks -/

noncomputable section
namespace Langlands.Endoscopy.ECR
open Packet Packet.BlockProjection DerivativeRank
open scoped Classical
universe u v w g r o l
variable {W ι κ I J U : Type*} [Fintype ι] [Fintype κ]
    {P : GoodFamily ι} {Q : GoodFamily κ} {b : W × ℕ}

/-- Packet hypotheses after removing the two transfer scalars. The order `k`
is the full multiplicity, possibly larger than the number of good occurrences. -/
structure TopPacketDerivative (A : JordanShortening P Q b) (L : PairedPacket I P.Full)
    (M : PairedPacket J Q.Full) (F : Module.End ℕ (U →₀ ℕ)) (k : ℕ) (s : I ↪ U) (t : J ↪ U) : Prop where
  source : Function.Injective L.pairing
  target : Function.Bijective M.pairing
  simple : M.MultiplicityFree
  weighted : L.Branching M A.respects.quotient.toAddMonoidHom (coeff F k s t)

namespace TopPacketDerivative
variable {A : JordanShortening P Q b} {L : PairedPacket I P.Full} {M : PairedPacket J Q.Full}
    {F : Module.End ℕ (U →₀ ℕ)} {k : ℕ} {s : I ↪ U} {t : J ↪ U}
    (H : TopPacketDerivative A L M F k s t)

include H in
theorem zero_iff (i : L.Occ) : coeff F k s t (L.label i) = 0 ↔ A.Exceptional (L.pairing i) := by
  apply not_iff_not.mp
  rw [← A.descends_iff]
  exact PairedPacket.WeightedIdentity.nonzero_iff H.weighted H.source H.target
    A.respects.surjective (fun _ => Finsupp.single_ne_zero.mpr one_ne_zero) i

include H in
theorem eq_single_iff (i : L.Occ) (j : M.Occ) :
    coeff F k s t (L.label i) = Finsupp.single (M.label j) 1 ↔
    ∀ x, L.pairing i x = M.pairing j (A.respects.quotient x) := by
  constructor
  · intro h x
    have hn : coeff F k s t (L.label i) (M.label j) ≠ 0 := by simp [h]
    exact ((H.weighted.occurs_iff H.source H.simple i j).mp hn x).symm
  · intro h
    exact PairedPacket.WeightedIdentity.matching H.weighted H.source H.target.1
      A.respects.surjective (i := i) (j := j) h

include H in
theorem existsUnique_member (i : L.Occ) (hn : coeff F k s t (L.label i) ≠ 0) :
    ∃! j : M.Occ, coeff F k s t (L.label i) = Finsupp.single (M.label j) 1 := by
  obtain ⟨χ,hχ⟩ := (A.descends_iff (L.pairing i)).mpr (mt (H.zero_iff i).mpr hn)
  obtain ⟨j,rfl⟩ := H.target.2 χ
  refine ⟨j,(H.eq_single_iff i j).mpr hχ,fun z hz => H.target.1 ?_⟩
  ext y
  obtain ⟨x,rfl⟩ := A.respects.surjective y
  exact ((H.eq_single_iff i z).mp hz x).symm.trans (hχ x)

include H in
theorem power_zero_iff (hr : DerivativeRank F k s t) (i : L.Occ) :
    (F ^ k) (Finsupp.single (s (L.label i)) 1) = 0 ↔ A.Exceptional (L.pairing i) := by
  rw [← H.zero_iff]
  exact ⟨fun h => by simp [coeff,h,toComplex],hr.power_zero⟩

include H in
theorem power_single (hr : DerivativeRank F k s t) (i : L.Occ) (j : M.Occ)
    (h : ∀ x, L.pairing i x = M.pairing j (A.respects.quotient x)) :
    (F ^ k) (Finsupp.single (s (L.label i)) 1) = Finsupp.single (t (M.label j)) k.factorial := by
  have he := (H.eq_single_iff i j).mpr h
  ext a
  by_cases ha : ∃ y, t y = a
  · obtain ⟨y,rfl⟩ := ha
    have hc := coeff_apply F k s t (L.label i) y
    rw [he] at hc
    have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    apply Nat.cast_injective (R := ℂ)
    rw [← mul_inv_cancel_left₀ hfac (((F ^ k) (Finsupp.single (s (L.label i)) 1) (t y) : ℕ) : ℂ), ← hc]
    by_cases hm : M.label j = y
    · subst y; simp
    · simp [Finsupp.single_eq_of_ne (Ne.symm hm), Finsupp.single_eq_of_ne (t.injective.ne (Ne.symm hm))]
  · have hne : a ≠ t (M.label j) := fun e => ha ⟨_,e.symm⟩
    rw [Finsupp.single_eq_of_ne hne]
    exact Classical.byContradiction (fun hn => ha (hr.supported _ _ hn))

section Supported
variable {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C} {X Y : Parameter C}
    {A : JordanShortening X.family Y.family b} {L : S.PacketAt X} {M : S.PacketAt Y}
    {s : S.Irr X.group ↪ U} {t : S.Irr Y.group ↪ U}

theorem of_supported (hl : Function.Injective L.pairing) (hm : Function.Bijective M.pairing)
    (hs : M.MultiplicityFree) (hi : LinearIndependent ℂ (S.theta Y.group))
    (ht : C.kind Y.group = .evenO → S.TwistComparison L M (coeff F k s t))
    (hd : S.SupportedIdentity L M (project A.f) (coeff F k s t)) :
    TopPacketDerivative A L M F k s t :=
  ⟨hl,hm,hs,hd.branching ht A.det hi _ A.respects.quotient_mkQ⟩

/-- In the good-parity case count every selected copy and split it according
 to the negative and positive summands for each occurrence vector. -/
theorem of_splits (hl : Function.Injective L.pairing) (hm : Function.Bijective M.pairing)
    (hs : M.MultiplicityFree) (hi : LinearIndependent ℂ (S.theta Y.group))
    (ht : C.kind Y.group = .evenO → S.TwistComparison L M (coeff F k s t))
    {Z : Set (Spectrum.ScalarDatum.{u,v,w,l,g,r,o} S)} (R : Spectrum.ScalarDatum.Recursion Z)

    (hc : ∀ x, ∃ n ∈ Z, ∃ m ∈ Z, S.SplitComparison L M (coeff F k s t)
      (Finset.univ.filter fun i => A.label i = b) x (project A.f x) n m) :
    TopPacketDerivative A L M F k s t :=
  of_supported hl hm hs hi ht (R.supported hc)

end Supported
end TopPacketDerivative
end Langlands.Endoscopy.ECR
