import Langlands.Endoscopy.CoTempered.MixedAssembly

/-! # Proof of the assembly of the operators of the mixed comparison on `GL_N(E)` -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne Filter _root_.Topology
open Langlands.Endoscopy.LocalFactor NonabelianSystem.DeligneHenniart

universe u t l

namespace MixedOperators

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}

/-- Swapping the two `SL₂(ℂ)` factors keeps the parity for the conjugation data of `lift`. -/
theorem swap_parity (lift : Option (QuadraticWeilLift F E)) {N : ℕ}
    (A : ARep nonarchimedean (weilSubgroup F E) N) {η : ℂ}
    (h : HasParity (match lift with
      | none => ConjugationData.untwisted _
      | some q => q.aData) A.val η) :
    HasParity (match lift with
      | none => ConjugationData.untwisted _
      | some q => q.aData) (swapRep A).val η := by
  cases lift with
  | none =>
    obtain ⟨hη, B, ⟨hB, hi⟩, ht⟩ := h
    exact ⟨hη, B, ⟨hB, fun ⟨⟨w, b⟩, a⟩ x y => hi ((w, a), b) x y⟩, ht⟩
  | some q => exact q.swap_hasParity A h

/-- The diagonal restriction keeps the parity for the conjugation data of `lift`. -/
theorem diagonalA_parity (lift : Option (QuadraticWeilLift F E)) {N : ℕ}
    (A : ARep nonarchimedean (weilSubgroup F E) N) {η : ℂ}
    (h : HasParity (match lift with
      | none => ConjugationData.untwisted _
      | some q => q.aData) A.val η) :
    HasParity (match lift with
      | none => ConjugationData.untwisted _
      | some q => q.aData) (diagonalA A).val η := by
  cases lift with
  | none =>
    obtain ⟨hη, B, ⟨hB, hi⟩, ht⟩ := h
    exact ⟨hη, B, ⟨hB, fun ⟨⟨w, _⟩, r⟩ x y => hi ((w, r), r) x y⟩, ht⟩
  | some q => exact q.diagonalA_hasParity A h

/-- A block of shape `φ₀ ⊠ S₂` has twice the degree of `φ₀`. -/
theorem Shape.degree_eq {N : ℕ} {A : ARep nonarchimedean (weilSubgroup F E) N}
    (hA : Shape A) : N = hA.e + hA.e := by
  have h := hA.trace 1 1 1
  rw [Prod.mk_one_one, Prod.mk_one_one, map_one, map_one, map_one, Units.val_one,
    Units.val_one, Units.val_one, Matrix.trace_one, Matrix.trace_one, Matrix.trace_one,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at h
  have h' : N = hA.e * 2 := by exact_mod_cast h
  omega

end MixedOperators

/-- AGIKMS Proposition 4.5.2, inductive step, and Corollary 4.5.3 on `GL_N(E)` follow from
the representations with Arthur's action, the signed extensions and the normalized families:
the signed and normalized sides of one extension assemble to the comparison. -/
theorem mixedOperatorsAssembly : MixedOperatorsAssemblyStatement.{u,t,l} := by
  intro hS hN hN₁ hR hP p _ F E lift hbase ψ μ hsd n d X k ε hpar htemp hX hd σ hσ hc hσl ψW
    hψW c hcf src tgt β hβ
  have hpos : ∀ {m : ℕ} {d' : Fin m → ℕ}, Nonempty (Fin m) → (∀ j, 0 < d' j) →
      0 < ∑ j, d' j := fun ⟨j⟩ h => Finset.sum_pos (fun j _ => h j) ⟨j, Finset.mem_univ j⟩
  have hsub : Nonempty (MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c
      (Function.update (fun j => swapRep (X j)) k (diagonalA (X k)))) := by
    refine hR lift hbase _ (fun j => ⟨ε, ?_⟩) (hpos ⟨k⟩ hd) σ hσ hc hσl ψW hψW c hcf
    rcases eq_or_ne j k with rfl | hj
    · simp only [Function.update_self]
      exact MixedOperators.diagonalA_parity lift _ (hpar j)
    · simp only [Function.update_of_ne hj]
      exact MixedOperators.swap_parity lift _ (hpar j)
  have hbaseRow : Nonempty (MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c
      (fun _ : Fin 1 => swapRep hX.base)) :=
    hR lift hbase _ (fun _ => ⟨-ε, hP lift (X k) (hpar k) hX⟩) (hpos ⟨0⟩ fun _ => hX.pos)
      σ hσ hc hσl ψW hψW c hcf
  obtain ⟨sub⟩ := hsub
  obtain ⟨base⟩ := hbaseRow
  have h₃ : 0 < ∑ _ : Fin 1, hX.e := hpos ⟨0⟩ fun _ => hX.pos
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := k.pos; omega⟩
  rcases m with _ | m
  · -- the single mixed block
    have h₀ : (∑ _ : Fin 1, hX.e) + ∑ _ : Fin 1, hX.e = ∑ j, d j := by
      have hk : k = 0 := Fin.ext (Nat.lt_one_iff.mp k.isLt)
      have e₁ : ∑ j, d j = d k := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, hk]
      rw [e₁]
      simp only [Fin.sum_univ_one]
      exact hX.degree_eq.symm
    obtain ⟨ext, ⟨s⟩⟩ := hS.1 lift hbase ψ μ hsd X k hpar hX hd σ hσ hc hσl ψW hψW c hcf
      tgt sub base h₃ h₀ src β hβ
    obtain ⟨nn⟩ := hN₁ lift hbase ψ μ hsd X k hpar hX hd σ hσ hc hσl ψW hψW c hcf
      tgt sub base h₃ h₀ ext
    refine ⟨
      { σ := σ
        sq := hσ
        base := hσl
        sub := sub.rep
        middle := _
        quot := tgt.rep
        seq := ext
        compare := MixedOperators.assemble s nn
        regular := MixedSign.normalizer_eventually_ne_zero lift ψ μ X k _ },
      rfl, LinearEquiv.refl ℂ _, fun _ _ => rfl, fun _ => rfl⟩
  · -- the mixed block with the other blocks
    have hhat : Nonempty (MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c
        (fun j : Fin (m + 1) => swapRep (X (k.succAbove j)))) :=
      hR lift hbase _ (fun j => ⟨ε, MixedOperators.swap_parity lift _ (hpar _)⟩)
        (hpos ⟨0⟩ fun _ => hd _) σ hσ hc hσl ψW hψW c hcf
    have hlow : Nonempty (MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c
        (fun _ : Fin 1 => diagonalA (X k))) :=
      hR lift hbase _ (fun _ => ⟨ε, MixedOperators.diagonalA_parity lift _ (hpar k)⟩)
        (hpos ⟨0⟩ fun _ => hd k) σ hσ hc hσl ψW hψW c hcf
    obtain ⟨hat⟩ := hhat
    obtain ⟨low⟩ := hlow
    have h₁ : 0 < ∑ j : Fin (m + 1), d (k.succAbove j) := hpos ⟨0⟩ fun _ => hd _
    have h₂ : 0 < ∑ _ : Fin 1, d k := hpos ⟨0⟩ fun _ => hd k
    have h : (∑ j : Fin (m + 1), d (k.succAbove j)) + ∑ _ : Fin 1, d k = ∑ j, d j := by
      rw [Fin.sum_univ_succAbove d k, Fin.sum_univ_one, add_comm]
    have h₀ : (∑ _ : Fin 1, hX.e) + ∑ _ : Fin 1, hX.e = ∑ _ : Fin 1, d k := by
      simp only [Fin.sum_univ_one]
      exact hX.degree_eq.symm
    obtain ⟨j₀, ι, ext, hj, ⟨s⟩⟩ := hS.2 lift hbase ψ μ hsd X k hpar htemp hX hd σ hσ hc hσl
      ψW hψW c hcf tgt sub hat low base h₁ h₂ h h₃ h₀ src β hβ
    obtain ⟨nn⟩ := hN lift hbase ψ μ hsd X k hpar htemp hX hd σ hσ hc hσl ψW hψW c hcf
      tgt sub hat low base h₁ h₂ h h₃ h₀ j₀ ι ext hj
    refine ⟨
      { σ := σ
        sq := hσ
        base := hσl
        sub := sub.rep
        middle := _
        quot := tgt.rep
        seq := ext
        compare := MixedOperators.assemble s nn
        regular := MixedSign.normalizer_eventually_ne_zero lift ψ μ X k _ },
      rfl, LinearEquiv.refl ℂ _, fun _ _ => rfl, fun _ => rfl⟩

end Langlands.Endoscopy.CoTempered
