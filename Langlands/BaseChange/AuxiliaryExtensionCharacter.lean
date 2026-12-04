import Langlands.BaseChange.AuxiliaryExtensionTestPrep

/-!
# The inducing character on `GL_m(E)`

Let `E/F` be an unramified extension of nonarchimedean local fields with an integral basis,
`ζ ∈ M_m(O_E)`, `a ≥ 1`, and let `χ'`, `λ` be characters of `Fˣ` such that, on `GL_{md}(F)`,
`χ'(c)⁻¹ = ψ_β(c) λ(c^{md})` for the scalars `c ∈ K_a(F)` (the compatibility satisfied by the
inducing character on `GL_{md}(F)`). Then there is a character `Λ_H` of the inducing group
`J_H = Eˣ O_E[ζ]^× K_a(E)` of `GL_m(E)` with open kernel such that
`Λ_H(c) = χ'(c)⁻¹ κ(c)^K` for the scalars `c ∈ Fˣ` and `Λ_H(k) = ψ_{E,β}(k) λ(N_{E/F} det k)`
on `K_a(E)`, where `ψ_E = ψ ∘ Tr_{E/F}`. This is the inducing character of the auxiliary test
on `GL_m(E)` in Henniart–Herb, *Automorphic induction for GL(n)*, Appendix A.1 (printed
pp. 185–186), normalized so that the test is compatible with the transfer factor.
-/

noncomputable section

open ValuativeRel Langlands.BushnellKutzko

namespace Langlands.BaseChange.ResidueRigidity

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [FiniteDimensional F E] {d : ℕ} {b : Module.Basis (Fin d) F E}
  (hb : IsIntegralBasis b) {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) {ϖ' : 𝒪[E]} (hϖ' : Irreducible ϖ')
  (hϖϖ : (ϖ' : E) = algebraMap F E ϖ)

include hb hϖ hϖ' hϖϖ in
/-- **The inducing character on `GL_m(E)`.** -/
theorem exists_extensionCharacter {m : ℕ} (hm : 0 < m) (hd : 0 < d)
    (ζ : Matrix (Fin m) (Fin m) 𝒪[E]) {a : ℕ} (ha : 1 ≤ a) (ψ : AddChar F Circle)
    (hψ : ∀ t ∈ maximalIdealInField 𝒪[F] F, ψ t = 1) (χ' l κ : Fˣ →* Circle) (K : ℕ)
    (hκu : ∀ v : Fˣ, valuation F (v : F) = 1 → κ v = 1)
    (hlH : IsOpen (((l.comp (LocalClassField.normUnits F E)).ker : Subgroup Eˣ) : Set Eˣ))
    (hcompG : ∀ (c : Fˣ) (hc : Matrix.GeneralLinearGroup.scalar (Fin (m * d)) c ∈
        principalCongruence (n := Fin (m * d)) hϖ a),
      (χ' c)⁻¹ = betaChar hϖ a ψ hψ _
        (smul_mem_powerLattice_neg (hb.restrictionIntegral m ζ) ϖ ((1 : ℤ) - 2 * a)) ⟨_, hc⟩ *
          l (c ^ (m * d))) :
    ∃ ΛH : inducingGroup ζ hϖ' a →* Circle,
      IsOpen ((ΛH.ker : Subgroup (inducingGroup ζ hϖ' a)) : Set (inducingGroup ζ hϖ' a)) ∧
      (∀ c : Fˣ, ΛH ⟨_, scalar_mem_inducingGroup ζ hϖ' a (Units.map (algebraMap F E).toMonoidHom c)⟩ =
        (χ' c)⁻¹ * κ c ^ K) ∧
      ∀ (k : GeneralLinear m E) (hk : k ∈ principalCongruence (n := Fin m) hϖ' a),
        ΛH ⟨k, inducingCore_le_inducingGroup ζ hϖ' a
            (principalCongruence_le_inducingCore ζ hϖ' a hk)⟩ =
          betaChar hϖ' a (traceAddChar ψ) (hb.traceAddChar_eq_one hϖ hϖ' hϖϖ ψ hψ) _
            (smul_mem_powerLattice_neg ζ ϖ' ((1 : ℤ) - 2 * a)) ⟨k, hk⟩ *
            l (LocalClassField.normUnits F E (Matrix.GeneralLinearGroup.det k)) := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hψE := hb.traceAddChar_eq_one hϖ hϖ' hϖϖ ψ hψ
  set ψβE := betaChar hϖ' a (traceAddChar ψ) hψE _
    (smul_mem_powerLattice_neg ζ ϖ' ((1 : ℤ) - 2 * a)) with hψβE
  set lH : Eˣ →* Circle := l.comp (LocalClassField.normUnits F E)
  -- the subgroups
  set ι₀ : Fˣ →* Eˣ := Units.map (algebraMap F E).toMonoidHom
  have hι₀ : Function.Injective ι₀ := fun x y h =>
    Units.ext ((algebraMap F E).injective (congrArg Units.val h))
  set B : Subgroup Eˣ := ι₀.range
  let eB : Fˣ ≃* B := MonoidHom.ofInjective hι₀
  set Ka : Subgroup (GeneralLinear m E) := (principalCongruence (n := Fin m) hϖ' a).toSubgroup
  set N : Subgroup Eˣ := Ka.comap (Matrix.GeneralLinearGroup.scalar (Fin m))
  let sc : N →* Ka := ((Matrix.GeneralLinearGroup.scalar (Fin m)).comp N.subtype).codRestrict Ka
    (fun z => z.2)
  let θB : B →* Circle := (χ' * (κ ^ K)⁻¹).comp eB.symm.toMonoidHom
  let χN : N →* Circle := (ψβE.comp sc * lH.comp ((powMonoidHom m).comp N.subtype))⁻¹
  have hθB : ∀ c : Fˣ, θB (eB c) = χ' c * (κ c ^ K)⁻¹ := by
    intro c
    change (χ' * (κ ^ K)⁻¹) (eB.symm (eB c)) = _
    rw [MulEquiv.symm_apply_apply]
    rfl
  have hfin : Module.finrank F E = d := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  -- agreement on the intersection
  have hagree : ∀ (x : Eˣ) (hxB : x ∈ B) (hxN : x ∈ N), θB ⟨x, hxB⟩ = χN ⟨x, hxN⟩ := by
    rintro x ⟨c, rfl⟩ hxN
    have hxK : Matrix.GeneralLinearGroup.scalar (Fin m) (ι₀ c) ∈
        principalCongruence (n := Fin m) hϖ' a := hxN
    have hcK : Matrix.GeneralLinearGroup.scalar (Fin (m * d)) c ∈
        principalCongruence (n := Fin (m * d)) hϖ a := by
      have := (restrictionEmbedding_mem_principalCongruence_iff hb hϖ hϖ' hϖϖ a _).2 hxK
      rwa [show Matrix.GeneralLinearGroup.scalar (Fin m) (ι₀ c) = fieldScalar m c from rfl,
        restrictionEmbedding_fieldScalar] at this
    -- `c` is a unit, so `κ c = 1`
    have hcv : valuation F (c : F) = 1 := by
      have hr : Matrix.GeneralLinearGroup.scalar (Fin (m * d)) c ∈
          (integralMap (K := F) (n := Fin (m * d))).range := by
        obtain ⟨g, -, hg⟩ := Subgroup.mem_map.1 hcK
        exact ⟨g, hg⟩
      rw [mem_range_integralMap_iff] at hr
      have i₀ : Fin (m * d) := ⟨0, Nat.mul_pos hm hd⟩
      have hz1 : (c : F) ∈ 𝒪[F] := by
        have := hr.1 i₀ i₀
        simpa [Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply] using this
      have hz2 : ((c⁻¹ : Fˣ) : F) ∈ 𝒪[F] := by
        have := hr.2 i₀ i₀
        rw [← map_inv] at this
        simpa [Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply] using this
      rw [Valuation.mem_integer_iff] at hz1 hz2
      have h3 : valuation F (c : F) * valuation F ((c⁻¹ : Fˣ) : F) = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      apply le_antisymm hz1
      by_contra hlt
      push Not at hlt
      have := mul_lt_one_of_lt_of_le hlt hz2
      rw [h3] at this
      exact lt_irrefl _ this
    have hκc : κ c = 1 := hκu c hcv
    have e1 : θB ⟨ι₀ c, ⟨c, rfl⟩⟩ = χ' c := by
      have : (⟨ι₀ c, ⟨c, rfl⟩⟩ : B) = eB c := rfl
      rw [this, hθB, hκc, one_pow, inv_one, mul_one]
    rw [e1]
    have hβ := betaChar_restriction hb hϖ hϖ' hϖϖ ζ a ψ hψ hxK
    have hsc : (⟨restrictionEmbedding b m (Matrix.GeneralLinearGroup.scalar (Fin m) (ι₀ c)),
        (restrictionEmbedding_mem_principalCongruence_iff hb hϖ hϖ' hϖϖ a _).2 hxK⟩ :
          principalCongruence (n := Fin (m * d)) hϖ a) = ⟨_, hcK⟩ := by
      apply Subtype.ext
      exact restrictionEmbedding_fieldScalar b m c
    rw [hsc] at hβ
    have hnorm : LocalClassField.normUnits F E (ι₀ c ^ m) = c ^ (m * d) := by
      apply Units.ext
      rw [map_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
      change Algebra.norm F (algebraMap F E (c : F)) ^ m = _
      rw [Algebra.norm_algebraMap, hfin, ← pow_mul, mul_comm]
    change χ' c = (ψβE (sc ⟨ι₀ c, hxN⟩) * l (LocalClassField.normUnits F E (ι₀ c ^ m)))⁻¹
    rw [hnorm, show sc ⟨ι₀ c, hxN⟩ = ⟨_, hxK⟩ from rfl, hψβE, ← hβ, ← hcompG c hcK, inv_inv]
  obtain ⟨χ'', hχB, hχN⟩ := CharacterGluing.exists_extension_of_agree B N θB χN hagree
  obtain ⟨ΛH, hopen, hscal, hK⟩ := exists_inducingCharacter_of_twist ζ hϖ' ha (traceAddChar ψ)
    hψE χ'' lH hlH (fun z hz => by
      have h1 := hχN ⟨z, hz⟩
      change χ'' z = (ψβE (sc ⟨z, hz⟩) * lH (z ^ m))⁻¹ at h1
      rw [h1, inv_inv, Fintype.card_fin]
      rfl)
  refine ⟨ΛH, hopen, fun c => ?_, fun k hk => ?_⟩
  · rw [hscal]
    have h1 := hχB (eB c)
    change χ'' (ι₀ c) = θB (eB c) at h1
    rw [h1, hθB, mul_inv, inv_inv]
  · rw [hK]
    rfl

end Langlands.BaseChange.ResidueRigidity
