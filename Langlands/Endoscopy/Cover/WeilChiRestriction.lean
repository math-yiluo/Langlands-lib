import Langlands.Endoscopy.TransferFactor.DeltaIIITwo

/-! # Dependence of an LS embedding on the restrictions of Weil characters -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.TransferFactor

open Multiplicative Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter

universe u v w x y z

variable {W : Type u} [Group W] {Γ : Type z} [Group Γ] {q : W →* Γ}
  {X : Type w} [AddCommGroup X] {Y : Type x} [AddCommGroup Y]
  {ρX : Representation ℤ Γ X} {ρY : Representation ℤ Γ Y}
  {χ ψ : X → W → ℂˣ}

private lemma transversal_mem {H : Subgroup W} {A S : Set W}
    (h : IsRightTransversalIn H A S) {t w : W} (hw : t * w ∈ A) :
    cosetCocycle H S t w ∈ H := by
  classical
  have he := (h.2 _ hw).exists
  unfold cosetCocycle cosetRep
  rw [dite_eq_left he]
  exact he.choose_spec.2

/-- In LS (2.5), the two successive coset cocycles put each evaluation in `W_{+α}`. -/
lemma IsChiChoice.chiCochain_eqOn {R Λ : Finset X} {S : X → Finset W} {v₀ v₁ : X → W}
    (h : IsChiChoice q ρX R Λ S v₀ v₁)
    (hc : ∀ α ∈ R, ∀ v ∈ plusStabilizer q ρX α, χ α v = ψ α v)
    (pair : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ) (p : X → Prop) (w : W) :
    chiCochain q ρX pair R χ p Λ S v₀ v₁ w = chiCochain q ρX pair R ψ p Λ S v₀ v₁ w := by
  unfold chiCochain
  apply congrArg (_ * ·)
  refine Finset.prod_congr rfl fun α hα => ?_
  unfold orbitCochain
  refine Finset.prod_congr rfl fun t _ => ?_
  have hu : cosetCocycle (pmStabilizer q ρX α) (S α) t w ∈ pmStabilizer q ρX α :=
    transversal_mem (h.transversal α hα) (Set.mem_univ _)
  have hv := (h.pm_transversal α hα).1 (show v₀ α ∈ ({v₀ α, v₁ α} : Set W) by simp)
  unfold chiSection
  rw [hc α (h.subset hα) _ (transversal_mem (h.pm_transversal α hα)
    ((pmStabilizer q ρX α).mul_mem hv hu))]

variable {ι : Type v} [Fintype ι] {P : RootPairing ι ℤ X Y} {b : P.Base}

/-- The defining identities of Weil χ-data involve only their restrictions to root stabilizers. -/
lemma IsWeilChiDatum.congr_on_stabilizers (h : IsWeilChiDatum q ρX (pairingRootFinset P) χ)
    (hP : IsGaloisRootPairing ρX ρY P)
    (hc : ∀ α ∈ pairingRootFinset P, ∀ v ∈ plusStabilizer q ρX α, χ α v = ψ α v) :
    IsWeilChiDatum q ρX (pairingRootFinset P) ψ := by
  constructor
  · intro α hα v hv u hu
    rw [← hc α hα _ ((plusStabilizer q ρX α).mul_mem hv hu), ← hc α hα v hv,
      ← hc α hα u hu, h.map_mul α hα v hv u hu]
  · intro α hα v hv
    have hn : -α ∈ pairingRootFinset P := by
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hα
      exact Finset.mem_map.mpr ⟨P.reflectionPerm i i, Finset.mem_univ _, by
        rw [P.root_reflectionPerm, P.reflection_apply_self]⟩
    have hv' : v ∈ plusStabilizer q ρX (-α) := by
      change ρX (q v) (-α) = -α
      rw [map_neg, show ρX (q v) α = α from hv]
    rw [← hc (-α) hn v hv', ← hc α hα v hv, h.neg α hα v hv]
  · intro α hα w v hv
    have hw : ρX (q w) α ∈ pairingRootFinset P := by
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hα
      obtain ⟨j, hj, _⟩ := hP.root (q w) i
      exact Finset.mem_map.mpr ⟨j, Finset.mem_univ _, hj.symm⟩
    have hv' : w * v * w⁻¹ ∈ plusStabilizer q ρX (ρX (q w) α) := by
      change ρX (q (w * v * w⁻¹)) (ρX (q w) α) = ρX (q w) α
      rw [← Module.End.mul_apply, ← _root_.map_mul ρX, ← _root_.map_mul q, inv_mul_cancel_right,
        _root_.map_mul q, _root_.map_mul ρX, Module.End.mul_apply, show ρX (q v) α = α from hv]
    rw [← hc _ hw _ hv', ← hc α hα v hv, h.galois α hα w v hv]
  · intro α hα v hv
    have hv' : v * v ∈ plusStabilizer q ρX α := by
      change ρX (q (v * v)) α = α
      rw [_root_.map_mul q, _root_.map_mul ρX, Module.End.mul_apply, hv, map_neg, hv, neg_neg]
    rw [← hc α hα _ hv', h.symmetric α hα v hv]

/-- Transport an individual embedding witness with unchanged matrix and representatives. -/
lemma IsChiEmbedding.congr_on_stabilizers {n : ℕ} {grp : Subgroup (ComplexGL n × W)}
    {j : (Multiplicative Y →* ℂˣ) →* ComplexGL n} {x : ι → Multiplicative ℂ →* ComplexGL n}
    {s c : W → ComplexGL n} (h : IsChiEmbedding grp P b ρX ρY q χ j x s c)
    (hP : IsGaloisRootPairing ρX ρY P)
    (hc : ∀ α ∈ pairingRootFinset P, ∀ v ∈ plusStabilizer q ρX α, χ α v = ψ α v) :
    IsChiEmbedding grp P b ρX ρY q ψ j x s c := by
  obtain ⟨hχ, Λ, S, v₀, v₁, hA, hw⟩ := h
  refine ⟨hχ.congr_on_stabilizers hP hc, Λ, S, v₀, v₁, hA, fun w => ?_⟩
  obtain ⟨ω, m, hm, he⟩ := hw w
  exact ⟨ω, m, hm, by rw [← hA.chiCochain_eqOn hc, he]⟩

variable {ιH : Type y} [Fintype ιH] {PH : RootPairing ιH ℤ X Y} {bH : PH.Base}

lemma IsRootSubpairing.pairingRootFinset_subset (h : IsRootSubpairing P PH) :
    pairingRootFinset PH ⊆ pairingRootFinset P := by
  intro α hα
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hα
  obtain ⟨j, hj, _⟩ := h.root i
  exact Finset.mem_map.mpr ⟨j, Finset.mem_univ _, hj.symm⟩

variable [TopologicalSpace W] {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
  {D : EndoscopicDatum L a} {j : (Multiplicative Y →* ℂˣ) →* ComplexGL L.n}
  {x : ι → Multiplicative ℂ →* ComplexGL L.n} {xH : ιH → Multiplicative ℂ →* ComplexGL L.n}
  {s sH : W → ComplexGL L.n}

/-- Use the same change of extensions on both sides of LS §3.5, preserving the ratio. -/
lemma IsDeltaIIITwoCocycle.congr_on_stabilizers {c : W → Multiplicative Y →* ℂˣ}
    (h : IsDeltaIIITwoCocycle D P b PH bH ρX ρY q χ j x xH s sH c)
    (hP : IsGaloisRootPairing ρX ρY P) (hH : IsGaloisRootPairing ρX ρY PH)
    (hsub : IsRootSubpairing P PH)
    (hc : ∀ α ∈ pairingRootFinset P, ∀ v ∈ plusStabilizer q ρX α, χ α v = ψ α v) :
    IsDeltaIIITwoCocycle D P b PH bH ρX ρY q ψ j x xH s sH c := by
  obtain ⟨hG, hD, cG, cH, eG, eH, he⟩ := h
  exact ⟨hG, hD, cG, cH, eG.congr_on_stabilizers hP hc, eH.congr_on_stabilizers hH
    (fun α hα => hc α (hsub.pairingRootFinset_subset hα)), he⟩

/-- Pointwise transport of any admitted value with the same pairing and the same torus point. -/
lemma IsDeltaIIITwoValue.congr_on_stabilizers {T : Type*} [CommGroup T]
    {pair : (W → Multiplicative Y →* ℂˣ) → T →* ℂˣ} {γ : T} {z : ℂˣ}
    (h : IsDeltaIIITwoValue D P b PH bH ρX ρY q pair γ χ j x xH s sH z)
    (hc : ∀ α ∈ pairingRootFinset P, ∀ v ∈ plusStabilizer q ρX α, χ α v = ψ α v) :
    IsDeltaIIITwoValue D P b PH bH ρX ρY q pair γ ψ j x xH s sH z := by
  obtain ⟨hP, hH, hsub, hp, c, hC, he⟩ := h
  exact ⟨hP, hH, hsub, hp, c, hC.congr_on_stabilizers hP hH hsub hc, he⟩

end Langlands.Endoscopy.TransferFactor
