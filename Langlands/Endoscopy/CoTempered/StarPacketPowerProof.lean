import Langlands.Endoscopy.CoTempered.StarPacketPower

/-! # The packet supplies its own divisibility through character descent -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet ECR ECR.DerivativeRank
open scoped Classical
universe t v k i g r o w u

#check StarPacketPowerStatement

namespace StarPacketPower

private def image {I : Type*} {A : Type*} [AddCommGroup A] (L : PairedPacket I A) :
    PairedPacket (Set.range L.label) A where
  Occ := L.Occ
  label j := ⟨L.label j,j,rfl⟩
  pairing := L.pairing

private theorem integral {U I J : Type*} {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P : GoodFamily ι} {Q : GoodFamily κ} {W : Type*} {b : W × ℕ}
    {A : JordanShortening P Q b} {L : PairedPacket I P.Full} {M : PairedPacket J Q.Full}
    {F : Module.End ℕ (U →₀ ℕ)} {n : ℕ} {s : I ↪ U} {t : J ↪ U}
    (H : TopPacketDerivative A L M F n s t)
    (support : ∀ j q, (F ^ n) (Finsupp.single (s (L.label j)) 1) q ≠ 0 → ∃ z, t z = q)
    (j : L.Occ) (q : U) : n.factorial ∣ (F ^ n) (Finsupp.single (s (L.label j)) 1) q := by
  by_cases h : (F ^ n) (Finsupp.single (s (L.label j)) 1) q = 0
  · rw [h]; exact dvd_zero _
  obtain ⟨z,rfl⟩ := support j q h
  have he := coeff_apply F n s t (L.label j) z
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have nz : coeff F n s t (L.label j) z ≠ 0 := he.symm ▸
    mul_ne_zero (inv_ne_zero hn) (Nat.cast_ne_zero.mpr h)
  obtain ⟨k,hk,_⟩ := H.existsUnique_member j (fun eq => nz (by rw [eq]; rfl))
  have hz : M.label k = z := by
    by_contra hne
    exact nz (by rw [hk,Finsupp.single_eq_of_ne (Ne.symm hne)])
  rw [hk,hz,Finsupp.single_eq_same] at he
  have eq := congrArg ((n.factorial : ℂ) * ·) he
  rw [mul_one,← mul_assoc,mul_inv_cancel₀ hn,one_mul] at eq
  exact dvd_of_eq (Nat.cast_injective (R := ℂ) eq)

end StarPacketPower

open StarPacketPower

theorem starPacketPower : StarPacketPowerStatement.{t,v,k,i,g,r,o,w,u} := by
  intro V _ _ K B E _ _ W _ L σ ρ d C code D jac actual n route hl hm hi ht hd
  let s := tableFiber B (B.P σ.key).group
  let t := tableFiber B (B.P C.key).group
  let P := B.packet σ.key
  let Q := B.packet C.key
  let s' := (Function.Embedding.subtype (· ∈ Set.range P.label)).trans s
  have support (j : P.Occ) (q : TableIrr B)
      (hne : (jac ρ d ^ n) (Finsupp.single (s (P.label j)) 1) q ≠ 0) : ∃ z, t z = q := by
    obtain ⟨M,τ⟩ := q
    have eq : M = (B.P C.key).group := route _ (actual.reaches ρ d _ n _ hne)
    subst M
    exact ⟨τ,rfl⟩
  have top : TopPacketDerivative C.row P Q (jac ρ d) n s t :=
    TopPacketDerivative.of_supported hl hm (C.simple code) hi ht hd
  have div := integral top support
  have rank : DerivativeRank (jac ρ d) n s' t := by
    constructor
    · rintro ⟨_,j,rfl⟩
      exact support j
    · rintro ⟨_,j,rfl⟩
      exact div j
  have packet : TopPacketDerivative C.row (image P) Q (jac ρ d) n s' t :=
    ⟨hl,hm,C.simple code,top.weighted⟩
  refine ⟨div,⟨?_⟩⟩
  exact {
    ι := (B.P σ.key).I
    κ := (B.P C.key).I
    P := (B.P σ.key).family
    Q := (B.P C.key).family
    A := C.row
    I := Set.range P.label
    J := B.S.Irr (B.P C.key).group
    L := image P
    M := Q
    s := s'
    t := t
    occ := σ.occ
    target := C.smaller
    sourceCode := rfl
    targetCode := fun _ => rfl
    sourceParam := congrArg (fun f => Finset.univ.val.map f) (funext C.source)
    targetParam := fun _ => congrArg (fun f => Finset.univ.val.map f) (funext C.target)
    sourceGen := C.source_gen
    targetGen := C.target_gen
    rank := rank
    packet := packet }

end Langlands.Endoscopy.CoTempered
