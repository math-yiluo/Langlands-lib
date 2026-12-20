import Langlands.Endoscopy.Weighted.DescentStableClass
import Langlands.Endoscopy.Weighted.DescentParametrizationProof
import Mathlib.GroupTheory.GroupAction.Basic

/-! # Proof of the descent family on the rational points of a geometric class

Proof of `DescentStableClassStatement`. The description of the locus is the
geometric half of the lemma of Waldspurger, *L'endoscopie tordue n'est pas si
tordue*, §3.8. The remaining conclusions are those of
`DescentParametrizationStatement`, whose hypotheses on the orbit are checked
here. -/

namespace Langlands.Endoscopy.Weighted

open TwistedConjugacy
open scoped Pointwise

universe u v w r i l

theorem descentStableClassStatement_holds :
    DescentStableClassStatement.{u, v, w, r, i, l} := by
  intro G X Γ R Y 𝔤 _ _ _ _ _ _ _ B j M I N C η t exp V Z₀ S hj hleft hright hη hM
    hNI hIM hnormal hIη hIC hC ht hγ hV hexp hexpΓ hinj hZ₀ hZ₀Γ hreg O hS hcover hsep locus ϕ
  have hIη' : ∀ a ∈ I, B.conj a η = η := fun a ha => hIη ha
  have hNη : ∀ n ∈ N, B.conj n η = η := fun n hn => hIη' n (hNI hn)
  have hconjΓ : ∀ (γ : Γ) (g : G) (p : X), γ • B.conj g p = B.conj (γ • g) (γ • p) := by
    intro γ g p
    unfold TwistedSpace.conj
    rw [hright, hleft, smul_inv']
  have hOV : O ⊆ V := by
    rintro Z ⟨n, -, rfl⟩
    exact hV n Z₀ hZ₀
  -- `exp(n · Z₀) η` is the conjugate of `exp(Z₀) η` by `n⁻¹`, for `n ∈ N`.
  have hshift : ∀ n ∈ N, B.left (exp (n • Z₀)) η = B.conj n⁻¹ (B.left (exp Z₀) η) := by
    intro n hn
    rw [descent_conj_exp B hexp hZ₀, inv_inv, hNη n⁻¹ (N.inv_mem hn)]
  -- An element of `I` fixing `exp(Z₀) η` fixes `Z₀`.
  have hfix : ∀ c ∈ I, B.conj c (B.left (exp Z₀) η) = B.left (exp Z₀) η → c⁻¹ • Z₀ = Z₀ := by
    intro c hcI hc
    rw [descent_conj_exp B hexp hZ₀, hIη' c hcI] at hc
    exact hinj (hV _ _ hZ₀) hZ₀ ((B.left_bijective η).1 hc)
  -- The geometric description of the locus in [9] §3.8.
  have hlocus : ∀ δ, δ ∈ locus ↔
      ∃ y ∈ twistLocus Γ M I, ∃ Z ∈ transportedClass Γ O y, δ = descentPoint B exp η y Z := by
    intro δ
    constructor
    · rintro ⟨hrat, g, hg, rfl⟩
      -- For each `γ`, the defect `n⁻¹ (γ • g) g⁻¹` fixes `exp(Z₀) η`, hence lies in `I`.
      have hdesc : ∀ γ : Γ, (γ • g⁻¹)⁻¹ * g⁻¹ ∈ I ∧ γ • (g⁻¹ • Z₀) = g⁻¹ • Z₀ := by
        intro γ
        obtain ⟨n, hn, hnZ⟩ := hZ₀Γ γ
        have hδ := hrat γ
        rw [hconjΓ, hleft, hexpΓ γ Z₀ hZ₀, hη, hnZ, hshift n hn, ← B.conj_mul] at hδ
        have hc : B.conj (n⁻¹ * (γ • g) * g⁻¹) (B.left (exp Z₀) η) = B.left (exp Z₀) η := by
          rw [B.conj_mul, hδ, descent_conj_inv_conj]
        have hcM : n⁻¹ * (γ • g) * g⁻¹ ∈ M :=
          M.mul_mem (M.mul_mem (M.inv_mem (hIM (hNI hn))) (hM γ g hg)) (M.inv_mem hg)
        have hcI : n⁻¹ * (γ • g) * g⁻¹ ∈ I := hreg ⟨hc, hcM⟩
        constructor
        · rw [smul_inv', inv_inv]
          rwa [mul_assoc, I.mul_mem_cancel_left (I.inv_mem (hNI hn))] at hcI
        · rw [hγ, hnZ, smul_inv', smul_smul]
          have h : (γ • g)⁻¹ * n = g⁻¹ * (n⁻¹ * (γ • g) * g⁻¹)⁻¹ := by group
          rw [h, mul_smul, hfix _ hcI hc]
      refine ⟨g⁻¹, ⟨M.inv_mem hg, fun γ => (hdesc γ).1⟩, g⁻¹ • Z₀,
        ⟨fun γ => (hdesc γ).2, ?_⟩, ?_⟩
      · rw [inv_inv, smul_inv_smul]
        exact ⟨1, N.one_mem, one_smul G Z₀⟩
      · rw [descent_conj_exp B hexp hZ₀]
        unfold descentPoint
        rw [inv_inv]
    · rintro ⟨y, ⟨hyM, hyI⟩, Z, ⟨hZrat, n, hn, hnZ⟩, rfl⟩
      have hZ : Z = (y * n) • Z₀ := by rw [mul_smul, hnZ, smul_inv_smul]
      have hZV : Z ∈ V := hZ ▸ hV _ _ hZ₀
      refine ⟨fun γ => ?_, (y * n)⁻¹, M.inv_mem (M.mul_mem hyM (hIM (hNI hn))), ?_⟩
      · unfold descentPoint
        rw [hleft, hexpΓ γ Z hZV, hZrat γ, hconjΓ, hη, smul_inv']
        congr 1
        have h : (γ • y)⁻¹ = ((γ • y)⁻¹ * y) * y⁻¹ := by group
        rw [h, B.conj_mul, hIη' _ (hyI γ)]
      · rw [descent_conj_exp B hexp hZ₀, inv_inv, ← hZ, mul_inv_rev, B.conj_mul,
          hNη n⁻¹ (N.inv_mem hn)]
        rfl
  -- `O` is a single `N`-orbit.
  have horbit : ∀ Z ∈ O, ∀ Z' ∈ O, ∃ n ∈ N, n • Z = Z' := by
    rintro Z ⟨m, hm, rfl⟩ Z' ⟨m', hm', rfl⟩
    exact ⟨m' * m⁻¹, N.mul_mem hm' (N.inv_mem hm), by rw [smul_smul, inv_mul_cancel_right]⟩
  -- `I` preserves `O`.
  have hIO : ∀ a ∈ I, ∀ Z ∈ O, a • Z ∈ O := by
    have hstab : I ≤ MulAction.stabilizer G O := by
      refine hIC.trans (sup_le ?_ ?_) <;> rw [MulAction.le_stabilizer_iff_smul_le]
      · rintro c hc _ ⟨Z, hZ, rfl⟩
        change c • Z ∈ O
        rwa [hC c hc]
      · rintro n hn _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
        exact ⟨n * m, N.mul_mem hn hm, mul_smul n m Z₀⟩
    intro a ha Z hZ
    exact (MulAction.le_stabilizer_iff_smul_le O I).mp hstab a ha ⟨Z, hZ, rfl⟩
  -- Strong regularity along the orbit.
  have hregO : ∀ Z ∈ O, B.centralizer (B.left (exp Z) η) ⊓ M ≤ I := by
    rintro Z ⟨n, hn, rfl⟩ c ⟨hc, hcM⟩
    change B.conj c (B.left (exp (n • Z₀)) η) = B.left (exp (n • Z₀)) η at hc
    rw [hshift n hn] at hc
    have hc' : B.conj (n⁻¹ * c * n) (B.left (exp Z₀) η) = B.left (exp Z₀) η := by
      rw [B.conj_mul, B.conj_mul, hc, descent_conj_conj_inv]
    have hnM : n ∈ M := hIM (hNI hn)
    have hc'I : n⁻¹ * c * n ∈ I :=
      hreg ⟨hc', M.mul_mem (M.mul_mem (M.inv_mem hnM) hcM) hnM⟩
    rwa [I.mul_mem_cancel_right (hNI hn), I.mul_mem_cancel_left (I.inv_mem (hNI hn))] at hc'I
  exact ⟨hlocus, descentParametrizationStatement_holds.{u, v, w, r, i, l} B j M I N η t exp V O
    S locus hj hNI hIM hnormal hIη ht hγ hV hexp hinj hOV horbit hIO hregO hS hcover hsep
    hlocus⟩

end Langlands.Endoscopy.Weighted
