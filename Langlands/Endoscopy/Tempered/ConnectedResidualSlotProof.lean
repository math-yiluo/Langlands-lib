import Langlands.Endoscopy.Tempered.ConnectedResidualSlotStatement
import Langlands.Endoscopy.Tempered.ResidualTransferProof

/-! # Residual transfer at the identity on all connected models -/

noncomputable section
namespace Langlands.Endoscopy.Tempered

open Langlands.Endoscopy.Classification Packet Whittaker MeasureTheory HarmonicAnalysis BaseChange

universe u v w i g r o a j t m y

/-- A nonzero functional remains nonzero after transport to the residual model.
Only the inclusion of the specified axis and compatibility of characters are needed. -/
private theorem generic_of_axis {H : Type m} [Group H] {L : Type g} [Group L]
    {N : Subgroup H} {U : Subgroup L} {ψ : N →* ℂˣ} {χ : U →* ℂˣ}
    {β : H →* L} (axis : U →* N) (haxis : ∀ u, β (axis u) = (u : L))
    (hψ : ∀ u, ψ (axis u) = χ u)
    {X : Type y} [AddCommGroup X] [Module ℂ X] {V : Type r} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ H X} {ρ : Representation ℂ L V} (e : π.Equiv (ρ.comp β))
    (ℓ : functionals N ψ π) (hℓ : ℓ.val ≠ 0) : Nontrivial (functionals U χ ρ) := by
  let ℓ' : functionals U χ ρ :=
    ⟨ℓ.val ∘ₗ e.toLinearEquiv.symm.toLinearMap, by
      intro u v
      have he : e.toLinearEquiv.symm (ρ (β (axis u)) v) =
          π (axis u) (e.toLinearEquiv.symm v) :=
        Representation.IntertwiningMap.isIntertwining _ _ e.symm.toIntertwiningMap (axis u : H) v
      change ℓ.val (e.toLinearEquiv.symm (ρ (u : L) v)) = (χ u : ℂ) * ℓ.val (e.toLinearEquiv.symm v)
      rw [← haxis u, he, ℓ.property (axis u), hψ u]⟩
  refine ⟨⟨ℓ', 0, fun h => hℓ ?_⟩⟩
  ext x
  have hx := LinearMap.congr_fun (congrArg Subtype.val h) (e.toLinearEquiv x)
  change ℓ.val (e.toLinearEquiv.symm (e.toLinearEquiv x)) = 0 at hx
  rw [LinearEquiv.symm_apply_apply] at hx
  exact hx

/-- The connected residual identity with the given labels and identity extensions,
retaining every tagged summand and allowing several generic models. -/
theorem connectedResidualSlot : ConnectedResidualSlotStatement.{u,v,w,i,g,r,o,a,j,t,m,y} := by
  intro W _ _ K B D G M allowed hECR hTensor x hxG _ htemp hpaired hA s hmatch
    _ _ _ ν _ hν U χ hadm S J _ _ V _ _ ρ tag label hρ hsurj hequiv hlabel hgen
    H _ _ _ _ _ _ _ _ μ _ η N ψ β axis hμ hβη haxis hψ X _ _ π ha hπ c Match
  subst hμ
  -- The full pairing supplies a sign at each realized tag.
  have hsq : ∀ d, label d * label d = 1 := by
    intro d
    obtain ⟨b, k, rfl⟩ := hsurj d
    rw [hlabel]
    rcases hpaired.2 b s.val with h | h <;> rw [h] <;> norm_num
  let p : J → ℂˣ := fun d => ⟨label d, label d, hsq d, hsq d⟩
  let T : ∀ d, Extension η (π d) := fun d =>
    Representation.Equiv.mk (LinearEquiv.refl ℂ (X d)) (by
      intro h
      ext v
      change π d h v = π d (η h) v
      rw [β.injective (hβη h)])
  let e : ∀ d, (π d).Equiv ((ρ d).comp β.toMonoidHom) := fun d => (hπ d).some
  refine ⟨?_, ?_, p, T, fun d => ⟨rfl, rfl⟩, ?_, ?_⟩
  · -- The zero extension is supported on the identity component.
    intro f
    let f' := Hecke.TestFunction.pullback β.symm.toHomeomorph f
    let φ := cosetTest (residualGroup B x) (B.group x).identity.isOpen 1 f'
    have hsupp : B.S.Support (B.P x) s.val φ := by
      intro hkind
      refine ⟨fun _ z hz => ?_, fun hs => (hs (s.property hkind)).elim⟩
      change SchwartzBruhat.extendZero (B.group x).identity.isOpen f'
        ((1 : (B.group x).X)⁻¹ * z) = 0
      rw [inv_one, one_mul]
      exact SchwartzBruhat.extendZero_apply_of_not_mem _ f' hz
    obtain ⟨n, y, hn, hy⟩ := hmatch φ hsupp
    exact ⟨∑ l, (D.E x s.val).value (y l), 1, fun _ => 1, fun _ => φ, fun _ => n, fun _ => y,
      fun _ => ⟨hn, hsupp, hy⟩, by simp only [Fin.sum_univ_one, one_smul, φ, f'],
      by simp only [Fin.sum_univ_one, one_mul]⟩
  · -- Count in the naturals so that one occurrence rules out cancellation.
    intro d
    obtain ⟨b, k, htag⟩ := hsurj d
    refine mul_ne_zero (inv_ne_zero ?_) ?_
    · rw [Nat.cast_ne_zero]
      cases B.C.kind (B.P x).group <;> simp [ECR.Kind.index]
    · have hcast : (∑ b, ∑ k : (S b).I, if tag b k = d then (1 : ℂ) else 0) =
          ((∑ b, ∑ k : (S b).I, if tag b k = d then 1 else 0 : ℕ) : ℂ) := by
        push_cast
        rfl
      rw [hcast, Nat.cast_ne_zero]
      intro h0
      have hb := Finset.sum_eq_zero_iff.mp h0 b (Finset.mem_univ _)
      have hk := Finset.sum_eq_zero_iff.mp hb k (Finset.mem_univ _)
      simp [htag] at hk
  · -- Every diagonal block of the identity is the identity on its summand.
    let T₀ : ∀ d, Extension (MulEquiv.refl (residualGroup B x)) (ρ d) := fun d =>
      Representation.Equiv.mk (LinearEquiv.refl ℂ (V d)) (by intro h; rfl)
    let R : ResidualRestriction.{u,v,w,i,g,r,o,j,t} B x s.val 1 ρ p T₀ :=
      { acts := fun h => by simp
        adm := hadm
        I := fun b => (S b).I
        Y := fun b => (S b).V
        σ := fun b => (S b).rep
        admissible := fun b => (S b).adm
        inc := fun b => (S b).inc
        proj := fun b => (S b).proj
        resolve := fun b => by
          ext v
          rw [LinearMap.sum_apply]
          exact (S b).total v
        tag := fun b k => some (tag b k)
        exchanged := fun b k h => (Option.some_ne_none _ h).elim
        fixed := fun b k d h => by
          cases Option.some.inj h
          obtain ⟨E⟩ := hequiv b k
          refine ⟨E, 1, ?_, ?_⟩
          · rw [Units.val_one, mul_one]
            exact (hlabel b k).symm
          · have hid : ((S b).proj k).toLinearMap ∘ₗ packetRep B x b 1 ∘ₗ
                ((S b).inc k).toLinearMap = LinearMap.id := by
              ext v
              simp [(S b).retract]
            rw [hid, LinearEquiv.conj_id, Units.val_one, one_smul]
            rfl }
    intro f z hz
    have hsum := residualTransfer B D G M allowed hECR hTensor x hxG htemp hA s.val 1
      (μ.map β) hν ρ hρ p T₀ R (Hecke.TestFunction.pullback β.symm.toHomeomorph f) z hz
    refine Eq.trans (Finset.sum_congr rfl fun d _ => ?_) hsum
    have hc : c d = (↑(B.C.kind (B.P x).group).index : ℂ)⁻¹ *
        ∑ b, ∑ k : R.I b, if R.tag b k = some d then (1 : ℂ) else 0 := by
      simp only [R, Option.some.injEq, c]
    refine congrArg₂ (· * ·) (congrArg (· * (p d : ℂ)) hc) ?_
    have heρ := isAdmissible_comp_continuousMulEquiv (ρ d) β (hρ d)
    have he := twistedDistribution_eq_of_equivalent μ heρ (ha d) (e d).symm LinearMap.id
    rw [LinearEquiv.conj_id] at he
    exact (DFunLike.congr_fun he f).trans (twistedDistribution_comp_equiv β μ (ρ d) (hρ d)
      heρ LinearMap.id f)
  · intro d ℓ
    by_cases hℓ : ℓ.val = 0
    · rw [hℓ]
      exact LinearMap.zero_comp _
    have hnt := generic_of_axis (β := β.toMonoidHom) axis haxis hψ (e d) ℓ hℓ
    change ℓ.val.comp (label d • LinearMap.id) = ℓ.val
    rw [hgen d hnt, one_smul, LinearMap.comp_id]

end Langlands.Endoscopy.Tempered
