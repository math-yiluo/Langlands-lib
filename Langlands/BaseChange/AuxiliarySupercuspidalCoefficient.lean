import Langlands.BaseChange.AuxiliaryInducingCharacter
import Langlands.BaseChange.AuxiliaryCompactInduction
import Langlands.AllField.LocalField.SmoothCharacterNormProof

/-!
# Supercuspidality of the induced representations

Let `K` be a nonarchimedean local field with uniformizer `ϖ`, let `N > 0` and `a ≥ 1`, let
`ζ ∈ M_N(O)` have reduction modulo `ϖ` satisfying `IsRigidResidue`, and let
`J = Kˣ O[ζ]^× K_a` be the inducing group of `GL_N(K)`. Let `ψ` be an additive character of
`K` trivial on `ϖ O` and nontrivial on `O`, put `β = ϖ^{1-2a} ζ`, and let `Λ'` be a character
of `J` with open kernel whose restriction to `K_a` is `ψ_β · (λ ∘ det)` for a character `λ` of
`Kˣ`. Under these hypotheses the compact induction of `Λ'` is irreducible and supercuspidal:
this module verifies the hypotheses of `AuxiliaryInduction.isIrreducible_charInduced` (the
intertwining input comes from `mem_inducingGroup_of_intertwines`) and of
`AuxiliaryInduction.isSupercuspidal_charInduced` (`J ∩ {|det| = 1}` is compact).

It then shows that `J ⧸ M'` is finite and commutative for every subgroup `M'` of `J`
containing `K_a` and the scalar `ϖ`. For a function `f` on this finite quotient, the function
`g ↦ Λ'(g) f(g M')` on `J`, extended by zero, is expanded by Fourier analysis on `J ⧸ M'` into
the characters `Λ' χ` with `χ` trivial on `M'`. Each `Λ' χ` again satisfies the hypotheses
above, so the function is a finite linear combination of supercuspidal matrix coefficients.

Henniart–Herb, Appendix A.1 (printed p. 185), cite Gérardin for the supercuspidal
representation attached to their inducing character; the arguments here are the ones just
described.
-/

noncomputable section

open Polynomial ValuativeRel Topology Langlands.BushnellKutzko

namespace Langlands.BaseChange.CharacterGluing

open Classical in
/-- **Fourier expansion over a finite abelian quotient.** Let `M` be a normal subgroup of a
subgroup `J` of `G` with `J ⧸ M` finite and commutative, and let `Λ` be a character of `J`. For
every function `f` on `J ⧸ M`, the function `g ↦ Λ(g) f(gM)` on `J`, extended by zero to `G`,
is a linear combination of the characters `Λ χ` of `J`, with `χ` trivial on `M`, extended by
zero to `G`. -/
theorem mem_span_mul_characters {G : Type*} [Group G] (J : Subgroup G) (M : Subgroup J)
    [M.Normal] [Finite (J ⧸ M)] (hcomm : ∀ q q' : J ⧸ M, q * q' = q' * q) (Λ : J →* ℂˣ)
    (f : J ⧸ M → ℂ) :
    (fun g : G => if hg : g ∈ J then
        ((Λ ⟨g, hg⟩ : ℂˣ) : ℂ) * f (QuotientGroup.mk (⟨g, hg⟩ : J)) else 0) ∈
      Submodule.span ℂ {F | ∃ χ : J →* ℂˣ, M ≤ χ.ker ∧
        F = fun g => if hg : g ∈ J then (((Λ * χ) ⟨g, hg⟩ : ℂˣ) : ℂ) else 0} := by
  let : CommGroup (J ⧸ M) := { (inferInstance : Group (J ⧸ M)) with mul_comm := hcomm }
  let T : (Additive (J ⧸ M) → ℂ) →ₗ[ℂ] (G → ℂ) :=
    { toFun := fun f g => if hg : g ∈ J then
        ((Λ ⟨g, hg⟩ : ℂˣ) : ℂ) * f (Additive.ofMul (QuotientGroup.mk (⟨g, hg⟩ : J))) else 0
      map_add' := by
        intro f₁ f₂
        funext g
        simp only [Pi.add_apply]
        split_ifs <;> ring
      map_smul' := by
        intro c f
        funext g
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }
  have h1 : (f ∘ Additive.toMul) ∈
      Submodule.span ℂ (Set.range (AddChar.complexBasis (Additive (J ⧸ M)))) :=
    Module.Basis.mem_span _ _
  have h2 := Submodule.mem_map_of_mem (f := T) h1
  rw [Submodule.map_span] at h2
  refine Submodule.span_mono ?_ h2
  rintro _ ⟨_, ⟨ψ, rfl⟩, rfl⟩
  refine ⟨(toUnitsHom ψ).comp (QuotientGroup.mk' M), ?_, ?_⟩
  · intro x hx
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      (QuotientGroup.eq_one_iff x).2 hx, map_one]
  · funext g
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, AddChar.complexBasis_apply]
    split_ifs with hg
    · rw [MonoidHom.mul_apply, Units.val_mul, MonoidHom.comp_apply, toUnitsHom_apply]
      rfl
    · rfl

end Langlands.BaseChange.CharacterGluing

namespace Langlands.BaseChange.ResidueRigidity

universe u

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {N : ℕ}

theorem determinantNorm_eq_one_of_mem_range {g : GeneralLinear N K}
    (hg : g ∈ (integralMap (K := K) (n := Fin N)).range) :
    (LocalFieldData.ofInstances K).determinantNorm N g = 1 := by
  obtain ⟨g', rfl⟩ := hg
  apply Units.ext
  apply NNReal.coe_injective
  rw [LocalFieldData.determinantNorm_coe, Units.val_one, NNReal.coe_one,
    LocalFieldData.normalizedAbs_eq_one_iff_valuation_eq_one]
  have hint := Valuation.integer.integers (valuation K)
  have hdet : IsUnit (g' : Matrix (Fin N) (Fin N) 𝒪[K]).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 g'.isUnit
  have h1 := hint.isUnit_iff_valuation_eq_one.1 hdet
  change valuation K ((GeneralLinear.determinant (integralMap g') : Kˣ) : K) = 1
  rw [show ((GeneralLinear.determinant (integralMap g') : Kˣ) : K) =
    𝒪[K].subtype (g' : Matrix (Fin N) (Fin N) 𝒪[K]).det from (RingHom.map_det _ _).symm]
  exact h1

theorem mem_inducingCore_of_mem_ker_determinantNorm (hN : 0 < N)
    (ζ : Matrix (Fin N) (Fin N) 𝒪[K]) {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) (a : ℕ)
    {g : GeneralLinear N K} (hg : g ∈ inducingGroup ζ hϖ a)
    (hdet : (LocalFieldData.ofInstances K).determinantNorm N g = 1) :
    g ∈ inducingCore ζ hϖ a := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨z, k, hk, rfl⟩ := hg
  have hk1 : (LocalFieldData.ofInstances K).determinantNorm N k = 1 := by
    obtain ⟨k', -, rfl⟩ := Subgroup.mem_map.1 hk
    exact determinantNorm_eq_one_of_mem_range ⟨k', rfl⟩
  rw [map_mul, hk1, mul_one] at hdet
  change (LocalFieldData.ofInstances K).determinantNorm N (GeneralLinear.scalar z) = 1 at hdet
  rw [LocalFieldData.determinantNorm_scalar] at hdet
  have hz1 : (LocalFieldData.ofInstances K).normalizedAbsUnits z = 1 := by
    have h1 := congrArg (fun x : NNRealˣ => ((x : NNReal) : ℝ)) hdet
    simp only [Units.val_pow_eq_pow_val, NNReal.coe_pow, Units.val_one, NNReal.coe_one] at h1
    have h2 := (pow_eq_one_iff_of_nonneg (NNReal.coe_nonneg _) hN.ne').1 h1
    apply Units.ext
    exact NNReal.coe_injective (by simpa using h2)
  have hvz : valuation K (z : K) = 1 := by
    have h1 := congrArg (fun x : NNRealˣ => ((x : NNReal) : ℝ)) hz1
    simp only [Units.val_one, NNReal.coe_one] at h1
    have h2 : (LocalFieldData.ofInstances K).normalizedAbs (z : K) = 1 := h1
    exact (LocalFieldData.normalizedAbs_eq_one_iff_valuation_eq_one _ _).1 h2
  have hzr : Matrix.GeneralLinearGroup.scalar (Fin N) z ∈
      (integralMap (K := K) (n := Fin N)).range := by
    rw [mem_range_integralMap_iff]
    have hz : (z : K) ∈ 𝒪[K] := (Valuation.mem_integer_iff _ _).2 hvz.le
    have hzi : ((z⁻¹ : Kˣ) : K) ∈ 𝒪[K] := by
      rw [Valuation.mem_integer_iff, Units.val_inv_eq_inv_val, map_inv₀, hvz, inv_one]
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · change (Matrix.scalar (Fin N) (z : K)) i j ∈ 𝒪[K]
      rw [Matrix.scalar_apply, Matrix.diagonal_apply]
      split_ifs
      · exact hz
      · exact Subring.zero_mem _
    · rw [← map_inv]
      change (Matrix.scalar (Fin N) ((z⁻¹ : Kˣ) : K)) i j ∈ 𝒪[K]
      rw [Matrix.scalar_apply, Matrix.diagonal_apply]
      split_ifs
      · exact hzi
      · exact Subring.zero_mem _
  exact (inducingCore ζ hϖ a).mul_mem
    (polyUnits_le_inducingCore ζ hϖ a (scalar_mem_polyUnits_of_mem_range ζ hzr)) hk

theorem isCompact_inducingGroup_inter (hN : 0 < N) (ζ : Matrix (Fin N) (Fin N) 𝒪[K])
    {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) (a : ℕ) :
    IsCompact ((inducingGroup ζ hϖ a : Set (GeneralLinear N K)) ∩
      {g | (LocalFieldData.ofInstances K).determinantNorm N g = 1}) := by
  have hker : IsClosed ({g | (LocalFieldData.ofInstances K).determinantNorm N g = 1} :
      Set (GeneralLinear N K)) := by
    have ho := (LocalFieldData.ofInstances K).isOpen_ker_determinantNorm N
    exact ((LocalFieldData.ofInstances K).determinantNorm N).ker.isClosed_of_isOpen ho
  have heq : (inducingGroup ζ hϖ a : Set (GeneralLinear N K)) ∩
      {g | (LocalFieldData.ofInstances K).determinantNorm N g = 1} =
      (inducingCore ζ hϖ a : Set (GeneralLinear N K)) ∩
        {g | (LocalFieldData.ofInstances K).determinantNorm N g = 1} := by
    ext g
    constructor
    · rintro ⟨hg, hd⟩
      exact ⟨mem_inducingCore_of_mem_ker_determinantNorm hN ζ hϖ a hg hd, hd⟩
    · rintro ⟨hg, hd⟩
      exact ⟨inducingCore_le_inducingGroup ζ hϖ a hg, hd⟩
  rw [heq]
  exact (isCompact_inducingCore ζ hϖ a).inter_right hker

theorem principalCongruence_le_inducingGroup (ζ : Matrix (Fin N) (Fin N) 𝒪[K]) {ϖ : 𝒪[K]}
    (hϖ : Irreducible ϖ) (a : ℕ) :
    (principalCongruence (n := Fin N) hϖ a : Subgroup (GeneralLinear N K)) ≤
      inducingGroup ζ hϖ a :=
  (principalCongruence_le_inducingCore ζ hϖ a).trans (inducingCore_le_inducingGroup ζ hϖ a)

/-- Let `N > 0`, `a ≥ 1`, let the reduction of `ζ` satisfy `IsRigidResidue`, and let `ψ` be
trivial on `ϖ O` and nontrivial on `O`. If a character `Λ'` of `J` restricts on `K_a` to
`ψ_β · (λ ∘ det)` with `β = ϖ^{1-2a} ζ`, then every element of `GL_N(K)` intertwining
`Λ'|_{K_a}` lies in `J`. -/
theorem mem_inducingGroup_of_intertwines_char (hN : 0 < N)
    {ζ : Matrix (Fin N) (Fin N) 𝒪[K]} {e M : ℕ}
    (hζ : IsRigidResidue (ζ.map (IsLocalRing.residue 𝒪[K])) e M) {ϖ : 𝒪[K]}
    (hϖ : Irreducible ϖ) {a : ℕ} (ha : 1 ≤ a) (ψ : AddChar K Circle)
    (hψ : ∀ t ∈ maximalIdealInField 𝒪[K] K, ψ t = 1) (hψO : ∃ c : 𝒪[K], ψ c ≠ 1)
    (l : Kˣ →* Circle) (Λ' : inducingGroup ζ hϖ a →* ℂˣ)
    (hΛ' : ∀ k (hk : k ∈ principalCongruence (n := Fin N) hϖ a),
      ((Λ' ⟨k, principalCongruence_le_inducingGroup ζ hϖ a hk⟩ : ℂˣ) : ℂ) =
        (betaChar hϖ a ψ hψ _ (smul_mem_powerLattice_neg ζ ϖ ((1 : ℤ) - 2 * a)) ⟨k, hk⟩ : ℂ) *
          (l (Matrix.GeneralLinearGroup.det k) : ℂ))
    (x : GeneralLinear N K)
    (hx : ∀ (h : (principalCongruence (n := Fin N) hϖ a : Subgroup (GeneralLinear N K)))
      (hh : x * (h : GeneralLinear N K) * x⁻¹ ∈
        (principalCongruence (n := Fin N) hϖ a : Subgroup (GeneralLinear N K))),
      Λ' (Subgroup.inclusion (principalCongruence_le_inducingGroup ζ hϖ a) ⟨_, hh⟩) =
        Λ' (Subgroup.inclusion (principalCongruence_le_inducingGroup ζ hϖ a) h)) :
    x ∈ inducingGroup ζ hϖ a := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  refine mem_inducingGroup_of_intertwines hζ hϖ ha ψ hψ hψO x (fun h hh => ?_)
  have h1 : ((Λ' ⟨x * h * x⁻¹, principalCongruence_le_inducingGroup ζ hϖ a hh⟩ : ℂˣ) : ℂ) =
      ((Λ' ⟨h, principalCongruence_le_inducingGroup ζ hϖ a h.2⟩ : ℂˣ) : ℂ) :=
    congrArg (fun u : ℂˣ => (u : ℂ)) (hx h hh)
  rw [hΛ' _ hh, hΛ' _ h.2] at h1
  have hdet : Matrix.GeneralLinearGroup.det (x * (h : GeneralLinear N K) * x⁻¹) =
      Matrix.GeneralLinearGroup.det (h : GeneralLinear N K) := by
    rw [map_mul, map_mul, map_inv, mul_comm (Matrix.GeneralLinearGroup.det x), mul_assoc,
      mul_inv_cancel, mul_one]
  rw [hdet] at h1
  exact Subtype.ext (mul_right_cancel₀ (Circle.coe_ne_zero _) h1)

/-- **Irreducibility.** Let `N > 0`, `a ≥ 1`, let the reduction of `ζ` satisfy
`IsRigidResidue`, and let `ψ` be trivial on `ϖ O` and nontrivial on `O`. If a character `Λ'`
of `J` has open kernel and restricts on `K_a` to `ψ_β · (λ ∘ det)` with `β = ϖ^{1-2a} ζ`, then
its compact induction from `J` to `GL_N(K)` is irreducible. -/
theorem isIrreducible_charInduced_inducingGroup (hN : 0 < N)
    {ζ : Matrix (Fin N) (Fin N) 𝒪[K]} {e M : ℕ}
    (hζ : IsRigidResidue (ζ.map (IsLocalRing.residue 𝒪[K])) e M) {ϖ : 𝒪[K]}
    (hϖ : Irreducible ϖ) {a : ℕ} (ha : 1 ≤ a) (ψ : AddChar K Circle)
    (hψ : ∀ t ∈ maximalIdealInField 𝒪[K] K, ψ t = 1) (hψO : ∃ c : 𝒪[K], ψ c ≠ 1)
    (l : Kˣ →* Circle) (Λ' : inducingGroup ζ hϖ a →* ℂˣ)
    (hΛopen : IsOpen ((Λ'.ker : Subgroup (inducingGroup ζ hϖ a)) : Set (inducingGroup ζ hϖ a)))
    (hΛ' : ∀ k (hk : k ∈ principalCongruence (n := Fin N) hϖ a),
      ((Λ' ⟨k, principalCongruence_le_inducingGroup ζ hϖ a hk⟩ : ℂˣ) : ℂ) =
        (betaChar hϖ a ψ hψ _ (smul_mem_powerLattice_neg ζ ϖ ((1 : ℤ) - 2 * a)) ⟨k, hk⟩ : ℂ) *
          (l (Matrix.GeneralLinearGroup.det k) : ℂ)) :
    (AuxiliaryInduction.charInduced (inducingGroup ζ hϖ a) Λ').IsIrreducible :=
  AuxiliaryInduction.isIrreducible_charInduced (principalCongruence_le_inducingGroup ζ hϖ a)
    (isOpen_inducingGroup ζ hϖ a) (principalCongruence (n := Fin N) hϖ a).isOpen
    (isCompact_principalCongruence hϖ a) Λ' hΛopen
    (fun x hx => mem_inducingGroup_of_intertwines_char hN hζ hϖ ha ψ hψ hψO l Λ' hΛ' x hx)

/-- **Supercuspidality.** For `N > 0`, if the compact induction of a character `Λ'` of `J`
to `GL_N(K)` is irreducible, it is supercuspidal; the compactness input is
`isCompact_inducingGroup_inter`. -/
theorem isSupercuspidal_charInduced_inducingGroup (hN : 0 < N)
    (ζ : Matrix (Fin N) (Fin N) 𝒪[K]) {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) (a : ℕ)
    (Λ' : inducingGroup ζ hϖ a →* ℂˣ)
    (hirr : (AuxiliaryInduction.charInduced (inducingGroup ζ hϖ a) Λ').IsIrreducible) :
    GeneralLinear.IsSupercuspidal (AuxiliaryInduction.charInduced (inducingGroup ζ hϖ a) Λ') :=
  AuxiliaryInduction.isSupercuspidal_charInduced hN (isOpen_inducingGroup ζ hϖ a)
    (isCompact_inducingGroup_inter hN ζ hϖ a) Λ' hirr

theorem conj_mem_principalCongruence {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) (a : ℕ)
    {c k : GeneralLinear N K} (hc : c ∈ (integralMap (K := K) (n := Fin N)).range)
    (hk : k ∈ principalCongruence (n := Fin N) hϖ a) :
    c * k * c⁻¹ ∈ principalCongruence (n := Fin N) hϖ a := by
  obtain ⟨c₀, rfl⟩ := hc
  obtain ⟨k₀, hk₀, rfl⟩ := Subgroup.mem_map.1 hk
  refine Subgroup.mem_map.2 ⟨c₀ * k₀ * c₀⁻¹, ?_, by rw [map_mul, map_mul, map_inv]⟩
  exact (MonoidHom.normal_ker _).conj_mem k₀ hk₀ c₀

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- The commutator of `u k` and `u' k'` lies in `N` when `u` and `u'` commute, `k, k' ∈ N`, and
`N` is stable under conjugation by `u` and `u'`. -/
theorem commutator_mul_mem {G : Type*} [Group G] (H : Subgroup G) {u u' k k' : G}
    (huu' : u * u' = u' * u) (hk : k ∈ H) (hk' : k' ∈ H) (hu : ∀ h ∈ H, u * h * u⁻¹ ∈ H)
    (hu' : ∀ h ∈ H, u' * h * u'⁻¹ ∈ H) :
    (u * k) * (u' * k') * (u * k)⁻¹ * (u' * k')⁻¹ ∈ H := by
  have ht : k * (u' * (k' * k⁻¹) * u'⁻¹) ∈ H :=
    H.mul_mem hk (hu' _ (H.mul_mem hk' (H.inv_mem hk)))
  have h3 : u'⁻¹ * u⁻¹ = u⁻¹ * u'⁻¹ := by rw [← mul_inv_rev, huu', mul_inv_rev]
  have e : (u * k) * (u' * k') * (u * k)⁻¹ * (u' * k')⁻¹ =
      (u * (k * (u' * (k' * k⁻¹) * u'⁻¹)) * u⁻¹) * (u' * k'⁻¹ * u'⁻¹) := by
    calc (u * k) * (u' * k') * (u * k)⁻¹ * (u' * k')⁻¹ =
        u * k * u' * k' * k⁻¹ * (u⁻¹ * u'⁻¹ * u') * k'⁻¹ * u'⁻¹ := by group
      _ = u * k * u' * k' * k⁻¹ * (u'⁻¹ * u⁻¹ * u') * k'⁻¹ * u'⁻¹ := by rw [h3]
      _ = _ := by group
  rw [e]
  exact H.mul_mem (hu _ ht) (hu' _ (H.inv_mem hk'))

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- Central factors do not change a commutator. -/
theorem commutator_central_mul {G : Type*} [Group G] {s s' X Y : G}
    (hs : ∀ g, s * g = g * s) (hs' : ∀ g, s' * g = g * s') :
    (s * X) * (s' * Y) * (s * X)⁻¹ * (s' * Y)⁻¹ = X * Y * X⁻¹ * Y⁻¹ := by
  have hconj : (s * X) * (s' * Y) * (s * X)⁻¹ = X * (s' * Y) * X⁻¹ := by
    rw [mul_inv_rev]
    calc s * X * (s' * Y) * (X⁻¹ * s⁻¹) = s * (X * (s' * Y) * X⁻¹) * s⁻¹ := by group
      _ = X * (s' * Y) * X⁻¹ := by rw [hs, mul_inv_cancel_right]
  rw [hconj]
  calc X * (s' * Y) * X⁻¹ * (s' * Y)⁻¹ = (X * s') * Y * X⁻¹ * Y⁻¹ * s'⁻¹ := by group
    _ = s' * (X * Y * X⁻¹ * Y⁻¹) * s'⁻¹ := by rw [← hs' X]; group
    _ = X * Y * X⁻¹ * Y⁻¹ := by rw [hs', mul_inv_cancel_right]

/-- For `a ≥ 1`, commutators of elements of `J` lie in `K_a`. -/
theorem commutator_mem_principalCongruence (ζ : Matrix (Fin N) (Fin N) 𝒪[K]) {ϖ : 𝒪[K]}
    (hϖ : Irreducible ϖ) {a : ℕ} (ha : 1 ≤ a) {x y : GeneralLinear N K}
    (hx : x ∈ inducingGroup ζ hϖ a) (hy : y ∈ inducingGroup ζ hϖ a) :
    x * y * x⁻¹ * y⁻¹ ∈ principalCongruence (n := Fin N) hϖ a := by
  obtain ⟨z, c, hc, rfl⟩ := hx
  obtain ⟨z', c', hc', rfl⟩ := hy
  obtain ⟨u, hu, k, hk, rfl⟩ := exists_polyUnits_mul_of_mem_inducingCore ζ hϖ ha hc
  obtain ⟨u', hu', k', hk', rfl⟩ := exists_polyUnits_mul_of_mem_inducingCore ζ hϖ ha hc'
  have hur : ∀ {v : GeneralLinear N K}, v ∈ polyUnits ζ →
      v ∈ (integralMap (K := K) (n := Fin N)).range := by
    intro v hv
    obtain ⟨v₀, -, rfl⟩ := Subgroup.mem_map.1 hv
    exact ⟨v₀, rfl⟩
  have hc := commutator_mul_mem (principalCongruence (n := Fin N) hϖ a : Subgroup _)
    (polyUnits_comm ζ hu hu') hk hk' (fun h hh => conj_mem_principalCongruence hϖ a (hur hu) hh)
    (fun h hh => conj_mem_principalCongruence hϖ a (hur hu') hh)
  rw [commutator_central_mul (fun g => Matrix.GeneralLinearGroup.scalar_commute z g)
    (fun g => Matrix.GeneralLinearGroup.scalar_commute z' g)]
  exact hc

section Quotient

variable (ζ : Matrix (Fin N) (Fin N) 𝒪[K]) {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) {a : ℕ}

/-- For `a ≥ 1`, a subgroup of `J` containing `K_a` is normal. -/
theorem normal_of_principalCongruence_le (ha : 1 ≤ a) (M' : Subgroup (inducingGroup ζ hϖ a))
    (hKM : ∀ k (hk : k ∈ principalCongruence (n := Fin N) hϖ a),
      (⟨k, principalCongruence_le_inducingGroup ζ hϖ a hk⟩ : inducingGroup ζ hϖ a) ∈ M') :
    M'.Normal := by
  constructor
  intro m hm g
  have hc := commutator_mem_principalCongruence ζ hϖ ha g.2 m.2
  have e : g * m * g⁻¹ = ⟨_, principalCongruence_le_inducingGroup ζ hϖ a hc⟩ * m :=
    Subtype.ext (by
      change (g : GeneralLinear N K) * m * (g : GeneralLinear N K)⁻¹ =
        (g : GeneralLinear N K) * m * (g : GeneralLinear N K)⁻¹ * (m : GeneralLinear N K)⁻¹ * m
      group)
  rw [e]
  exact M'.mul_mem (hKM _ hc) hm

/-- For `a ≥ 1`, the quotient of `J` by a normal subgroup containing `K_a` is commutative. -/
theorem quotient_comm_of_principalCongruence_le (ha : 1 ≤ a)
    (M' : Subgroup (inducingGroup ζ hϖ a)) [M'.Normal]
    (hKM : ∀ k (hk : k ∈ principalCongruence (n := Fin N) hϖ a),
      (⟨k, principalCongruence_le_inducingGroup ζ hϖ a hk⟩ : inducingGroup ζ hϖ a) ∈ M') :
    ∀ q q' : inducingGroup ζ hϖ a ⧸ M', q * q' = q' * q := by
  intro q q'
  induction q using QuotientGroup.induction_on with | H x => ?_
  induction q' using QuotientGroup.induction_on with | H y => ?_
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
  have hc := commutator_mem_principalCongruence ζ hϖ ha (Subgroup.inv_mem _ y.2)
    (Subgroup.inv_mem _ x.2)
  convert hKM _ hc using 1
  apply Subtype.ext
  change ((x : GeneralLinear N K) * y)⁻¹ * ((y : GeneralLinear N K) * x) =
    (y : GeneralLinear N K)⁻¹ * (x : GeneralLinear N K)⁻¹ * (y : GeneralLinear N K)⁻¹⁻¹ *
      (x : GeneralLinear N K)⁻¹⁻¹
  group

/-- For `N > 0`, the quotient of `J` by an open subgroup containing the scalar `ϖ` is
finite. -/
theorem quotient_finite_of_scalar_mem (hN : 0 < N) (M' : Subgroup (inducingGroup ζ hϖ a))
    (hMo : IsOpen (M' : Set (inducingGroup ζ hϖ a)))
    (hϖM : ∀ (z : Kˣ), (z : K) = (ϖ : K) →
      (⟨_, scalar_mem_inducingGroup ζ hϖ a z⟩ : inducingGroup ζ hϖ a) ∈ M') :
    Finite (inducingGroup ζ hϖ a ⧸ M') := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have : DiscreteTopology (inducingGroup ζ hϖ a ⧸ M') := QuotientGroup.discreteTopology hMo
  have hϖ0 : (ϖ : K) ≠ 0 := fun h => hϖ.ne_zero (Subtype.ext h)
  set ϖu : Kˣ := Units.mk0 (ϖ : K) hϖ0
  have hϖu := hϖM ϖu rfl
  set C : Set (inducingGroup ζ hϖ a) :=
    Subtype.val ⁻¹' (inducingCore ζ hϖ a : Set (GeneralLinear N K))
  have hC : IsCompact C := by
    rw [Subtype.isCompact_iff, Set.image_preimage_eq_inter_range, Subtype.range_coe]
    convert isCompact_inducingCore ζ hϖ a using 1
    exact Set.inter_eq_left.2 (fun x hx => inducingCore_le_inducingGroup ζ hϖ a hx)
  have hCi : IsCompact ((QuotientGroup.mk : inducingGroup ζ hϖ a →
      inducingGroup ζ hϖ a ⧸ M') '' C) :=
    hC.image QuotientGroup.continuous_mk
  have hall : (Set.univ : Set (inducingGroup ζ hϖ a ⧸ M')) ⊆
      (QuotientGroup.mk : inducingGroup ζ hϖ a → inducingGroup ζ hϖ a ⧸ M') '' C := by
    intro q _
    induction q using QuotientGroup.induction_on with | H x => ?_
    obtain ⟨x, z, c, hc, hxc⟩ := x
    obtain ⟨n, u, hzu⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible
      (K := K) hϖ (Units.ne_zero z)
    set uK : Kˣ := Units.map (algebraMap 𝒪[K] K).toMonoidHom u
    have hz : z = uK * ϖu ^ n := by
      apply Units.ext
      rw [hzu, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.smul_def]
      rfl
    have hur : Matrix.GeneralLinearGroup.scalar (Fin N) uK ∈
        (integralMap (K := K) (n := Fin N)).range := by
      refine ⟨Matrix.GeneralLinearGroup.scalar (Fin N) u, ?_⟩
      apply Units.ext
      rw [integralMap_val]
      ext i j
      change (((Matrix.scalar (Fin N) (u : 𝒪[K])) i j : 𝒪[K]) : K) =
        (Matrix.scalar (Fin N) (uK : K)) i j
      rw [Matrix.scalar_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
        Matrix.diagonal_apply]
      split_ifs <;> rfl
    have hcore : Matrix.GeneralLinearGroup.scalar (Fin N) uK * c ∈ inducingCore ζ hϖ a :=
      (inducingCore ζ hϖ a).mul_mem
        (polyUnits_le_inducingCore ζ hϖ a (scalar_mem_polyUnits_of_mem_range ζ hur)) hc
    refine ⟨⟨_, inducingCore_le_inducingGroup ζ hϖ a hcore⟩, hcore, ?_⟩
    rw [QuotientGroup.eq]
    have hpow : ((⟨_, scalar_mem_inducingGroup ζ hϖ a ϖu⟩ : inducingGroup ζ hϖ a) ^ n) ∈ M' :=
      M'.zpow_mem hϖu n
    convert hpow using 1
    apply Subtype.ext
    change (Matrix.GeneralLinearGroup.scalar (Fin N) uK * c)⁻¹ * x =
      (Matrix.GeneralLinearGroup.scalar (Fin N) ϖu) ^ n
    rw [hxc, hz, map_mul, map_zpow]
    have h1 := Matrix.GeneralLinearGroup.scalar_commute (ϖu ^ n) c
    rw [map_zpow] at h1
    calc (Matrix.GeneralLinearGroup.scalar (Fin N) uK * c)⁻¹ *
          (Matrix.GeneralLinearGroup.scalar (Fin N) uK *
            Matrix.GeneralLinearGroup.scalar (Fin N) ϖu ^ n * c) =
        c⁻¹ * (Matrix.GeneralLinearGroup.scalar (Fin N) ϖu ^ n * c) := by group
      _ = _ := by rw [h1]; group
  exact Set.finite_univ_iff.1 ((hCi.finite_of_discrete).subset hall)

end Quotient

/-- A matrix coefficient, with a smooth functional, of an irreducible smooth supercuspidal
representation of `GL_N(K)` on a complex vector space in the universe of `K`. -/
def IsSupercuspidalCoefficient (f : GeneralLinear N K → ℂ) : Prop :=
  ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module ℂ V)
    (ρ : Representation ℂ (GeneralLinear N K) V),
    IsSmooth ρ ∧ ρ.IsIrreducible ∧ GeneralLinear.IsSupercuspidal ρ ∧
      ∃ (ℓ : Module.Dual ℂ V) (w : V), IsSmoothVector ρ.dual ℓ ∧ f = matrixCoefficient ρ ℓ w

open Classical in
/-- **Supercuspidal coefficient expansion.** Let `N > 0`, `a ≥ 1`, let the reduction of `ζ`
satisfy `IsRigidResidue`, and let `ψ` be trivial on `ϖ O` and nontrivial on `O`. Let `Λ'` be a
character of `J` with open kernel whose restriction to `K_a` is `ψ_β · (λ ∘ det)` with
`β = ϖ^{1-2a} ζ`, and let `M'` be a subgroup of `J` containing `K_a` and the scalar `ϖ`, so
that `J ⧸ M'` is finite and commutative. For any function `f` on `J ⧸ M'`, the function
`g ↦ Λ'(g) f(g M')` on `J`, extended by zero, is a finite linear combination of supercuspidal
matrix coefficients, namely of the characters `Λ' χ` (`χ` trivial on `M'`) extended by
zero. -/
theorem mem_span_isSupercuspidalCoefficient (hN : 0 < N)
    {ζ : Matrix (Fin N) (Fin N) 𝒪[K]} {e M : ℕ}
    (hζ : IsRigidResidue (ζ.map (IsLocalRing.residue 𝒪[K])) e M) {ϖ : 𝒪[K]}
    (hϖ : Irreducible ϖ) {a : ℕ} (ha : 1 ≤ a) (ψ : AddChar K Circle)
    (hψ : ∀ t ∈ maximalIdealInField 𝒪[K] K, ψ t = 1) (hψO : ∃ c : 𝒪[K], ψ c ≠ 1)
    (l : Kˣ →* Circle) (Λ' : inducingGroup ζ hϖ a →* ℂˣ)
    (hΛopen : IsOpen ((Λ'.ker : Subgroup (inducingGroup ζ hϖ a)) : Set (inducingGroup ζ hϖ a)))
    (hΛ' : ∀ k (hk : k ∈ principalCongruence (n := Fin N) hϖ a),
      ((Λ' ⟨k, principalCongruence_le_inducingGroup ζ hϖ a hk⟩ : ℂˣ) : ℂ) =
        (betaChar hϖ a ψ hψ _ (smul_mem_powerLattice_neg ζ ϖ ((1 : ℤ) - 2 * a)) ⟨k, hk⟩ : ℂ) *
          (l (Matrix.GeneralLinearGroup.det k) : ℂ))
    (M' : Subgroup (inducingGroup ζ hϖ a))
    (hKM : ∀ k (hk : k ∈ principalCongruence (n := Fin N) hϖ a),
      (⟨k, principalCongruence_le_inducingGroup ζ hϖ a hk⟩ : inducingGroup ζ hϖ a) ∈ M')
    (hϖM : ∀ (z : Kˣ), (z : K) = (ϖ : K) →
      (⟨_, scalar_mem_inducingGroup ζ hϖ a z⟩ : inducingGroup ζ hϖ a) ∈ M')
    (f : inducingGroup ζ hϖ a ⧸ M' → ℂ) :
    (fun g : GeneralLinear N K => if hg : g ∈ inducingGroup ζ hϖ a then
        ((Λ' ⟨g, hg⟩ : ℂˣ) : ℂ) * f (QuotientGroup.mk (⟨g, hg⟩ : inducingGroup ζ hϖ a))
        else 0) ∈
      Submodule.span ℂ {F | IsSupercuspidalCoefficient F} := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hMo : IsOpen (M' : Set (inducingGroup ζ hϖ a)) := by
    refine Subgroup.isOpen_mono (H₁ := (principalCongruence (n := Fin N) hϖ a :
      Subgroup (GeneralLinear N K)).subgroupOf (inducingGroup ζ hϖ a)) ?_
      (Subgroup.subgroupOf_isOpen _ _ (principalCongruence (n := Fin N) hϖ a).isOpen)
    intro x hx
    exact hKM _ hx
  let := normal_of_principalCongruence_le ζ hϖ ha M' hKM
  have := quotient_finite_of_scalar_mem ζ hϖ hN M' hMo hϖM
  refine Submodule.span_mono ?_ (CharacterGluing.mem_span_mul_characters _ _
    (quotient_comm_of_principalCongruence_le ζ hϖ ha M' hKM) Λ' f)
  rintro _ ⟨χ, hχ, rfl⟩
  have hχo : IsOpen ((χ.ker : Subgroup (inducingGroup ζ hϖ a)) : Set (inducingGroup ζ hϖ a)) :=
    Subgroup.isOpen_mono hχ hMo
  have hopen : IsOpen (((Λ' * χ).ker : Subgroup (inducingGroup ζ hϖ a)) :
      Set (inducingGroup ζ hϖ a)) := by
    refine Subgroup.isOpen_mono (H₁ := Λ'.ker ⊓ χ.ker) ?_ (hΛopen.inter hχo)
    intro x hx
    rw [MonoidHom.mem_ker, MonoidHom.mul_apply, MonoidHom.mem_ker.1 hx.1,
      MonoidHom.mem_ker.1 hx.2, one_mul]
  have hβ : ∀ k (hk : k ∈ principalCongruence (n := Fin N) hϖ a),
      (((Λ' * χ) ⟨k, principalCongruence_le_inducingGroup ζ hϖ a hk⟩ : ℂˣ) : ℂ) =
        (betaChar hϖ a ψ hψ _ (smul_mem_powerLattice_neg ζ ϖ ((1 : ℤ) - 2 * a)) ⟨k, hk⟩ : ℂ) *
          (l (Matrix.GeneralLinearGroup.det k) : ℂ) := by
    intro k hk
    have h1 : χ ⟨k, principalCongruence_le_inducingGroup ζ hϖ a hk⟩ = 1 := hχ (hKM k hk)
    rw [MonoidHom.mul_apply, h1, mul_one]
    exact hΛ' k hk
  have hirr := isIrreducible_charInduced_inducingGroup hN hζ hϖ ha ψ hψ hψO l (Λ' * χ) hopen hβ
  obtain ⟨w, ℓ, hℓ, hcoef⟩ :=
    AuxiliaryInduction.exists_coefficient_charInduced (isOpen_inducingGroup ζ hϖ a) (Λ' * χ) hopen
  exact ⟨_, _, _, AuxiliaryInduction.charInduced (inducingGroup ζ hϖ a) (Λ' * χ),
    Induction.compactInduced_smooth _ _, hirr,
    isSupercuspidal_charInduced_inducingGroup hN ζ hϖ a _ hirr, ℓ, w, hℓ, (funext hcoef).symm⟩

end Langlands.BaseChange.ResidueRigidity
