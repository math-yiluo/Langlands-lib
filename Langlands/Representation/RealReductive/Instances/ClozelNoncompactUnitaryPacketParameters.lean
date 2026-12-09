import Langlands.Representation.RealReductive.Instances.ClozelNoncompactUnitaryInfinitesimalCharacter

/-! # The parameters of a discrete-series packet of `U(n - 1, 1)`

See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}

/-! ## The regular Harish-Chandra parameters `wt + ρ_std` -/

/-- For antitone `wt` the real parts of the coordinates of `wt + ρ_std` (with the fixed vector
`ρ_std = ((n - 1)/2, …, -(n - 1)/2)`) are pairwise distinct. -/
theorem weightParameter_re_injective {wt : Fin n → ℤ} (hwt : Antitone wt) :
    Function.Injective fun j => (weightParameter wt j).re :=
  (weightParameter_re_strictAnti hwt).injective

/-- For antitone `wt`, every reordering of `wt + ρ_std` is a regular Harish-Chandra parameter. -/
theorem isHarishChandraParameter_weightParameter {wt : Fin n → ℤ} (hwt : Antitone wt)
    (π : Equiv.Perm (Fin n)) :
    (clozelNoncompactZero n).IsHarishChandraParameter (clozelCartan n)
        (cartanForm (weightParameter wt ∘ π)) ∧
      (clozelNoncompactZero n).IsRegularParameter (clozelCartan n)
        (cartanForm (weightParameter wt ∘ π)) :=
  (isHarishChandraParameter_cartanForm_comp_iff (weightParameter_re_injective hwt) π).mpr
    fun j => ⟨wt j, weightParameter_sub_rhoCoeff hwt j⟩

/-- The coordinates of a regular form `cartanForm ν` have pairwise distinct real parts. -/
theorem re_injective_of_isRegularParameter {ν : Fin n → ℂ}
    (h : (clozelNoncompactZero n).IsRegularParameter (clozelCartan n) (cartanForm ν)) :
    Function.Injective fun j => (ν j).re := fun p q hpq => by
  by_contra hne
  exact (isRegularParameter_cartanForm_iff ν).mp h p q hne hpq

/-- **The parameters of the packet of `wt`**: the forms `cartanForm ((wt + ρ_std) ∘ π)` on `𝔱`, for
the permutations `π`. -/
def IsPacketParameter (wt : Fin n → ℤ) (lam : clozelCartan n →ₗ[ℝ] ℂ) : Prop :=
  ∃ π : Equiv.Perm (Fin n), lam = cartanForm (weightParameter wt ∘ π)

/-- A packet parameter is a regular Harish-Chandra parameter. -/
theorem IsPacketParameter.isHarishChandraParameter {wt : Fin n → ℤ} (hwt : Antitone wt)
    {lam : clozelCartan n →ₗ[ℝ] ℂ} (h : IsPacketParameter wt lam) :
    (clozelNoncompactZero n).IsHarishChandraParameter (clozelCartan n) lam ∧
      (clozelNoncompactZero n).IsRegularParameter (clozelCartan n) lam := by
  obtain ⟨π, rfl⟩ := h
  exact isHarishChandraParameter_weightParameter hwt π

/-- **The Weyl classes of the packet parameters** are in bijection with the right cosets
`HarrisWeylQuotient () hn` of the stabilizer of the last coordinate (`weylClassesEquiv`). -/
def packetParameterClassesEquiv (hn : 0 < n) {wt : Fin n → ℤ} (hwt : Antitone wt) :
    Quot (fun a b : {lam // IsPacketParameter wt lam} =>
        (clozelNoncompactZero n).IsWeylConjugate (clozelCartan n) a b) ≃
      Shimura.KottwitzReal.HarrisWeylQuotient () hn :=
  weylClassesEquiv hn (Function.Injective.of_comp (f := Complex.re)
    (weightParameter_re_injective hwt)) (IsPacketParameter wt) fun _ => Iff.rfl

/-! ## The infinitesimal character -/

/-- **The infinitesimal character of the packet.** Let `wt` be antitone, let the coordinates of
`ν` have pairwise distinct real parts, and let `χ` be the infinitesimal character of the parameter
`cartanForm ν` for the roots pairing positively with it. Then `χ`, read on `Z(𝔤𝔩_n(ℂ))` through
`clozelCenterEquiv`, is the lower Verma character of the reversed weight `wt ∘ rev` if and only if
`ν` is a reordering of `wt + ρ_std`. -/
theorem infinitesimalCharacter_eq_weight_iff {wt : Fin n → ℤ} (hwt : Antitone wt)
    {ν : Fin n → ℂ} (hν : Function.Injective fun j => (ν j).re)
    {χ : (clozelNoncompactZero n).envelopingCenter → ℂ}
    (h : (clozelNoncompactZero n).IsInfinitesimalCharacterOfParameter (clozelCartan n)
      ((· ∘ₗ (clozelNoncompactZero n).compactPartInclusion (clozelCartan n)) ''
        (clozelNoncompactZero n).positiveRootsOfForm (clozelCartan n) (cartanForm ν))
      (cartanForm ν ∘ₗ (clozelNoncompactZero n).compactPartInclusion (clozelCartan n)) 0 χ) :
    (∀ z : VermaGL.center n,
        χ (clozelCenterEquiv z) = VermaShifted.character n (fun p => (wt p.rev : ℂ)) z) ↔
      ∃ π : Equiv.Perm (Fin n), ν = weightParameter wt ∘ π := by
  obtain ⟨τ, hτ⟩ := exists_strictMono_re hν
  rw [← character_eq_weight_iff hwt hτ]
  constructor
  · intro hz
    refine AlgHom.ext fun z => ?_
    rw [← infinitesimalCharacter_cartanForm hτ h z, hz z]
  · intro he z
    rw [infinitesimalCharacter_cartanForm hτ h z]
    exact DFunLike.congr_fun he z

/-- **The infinitesimal character of the packet, for an arbitrary regular form** `lam` on `𝔱`:
its infinitesimal character, read on `Z(𝔤𝔩_n(ℂ))`, is the lower Verma character of the reversed
weight `wt ∘ rev` if and only if `lam` is a packet parameter, `lam = cartanForm ((wt + ρ_std) ∘ π)`
for a permutation `π`. -/
theorem infinitesimalCharacter_eq_weight_iff_of_isRegular {wt : Fin n → ℤ} (hwt : Antitone wt)
    {lam : clozelCartan n →ₗ[ℝ] ℂ}
    (hreg : (clozelNoncompactZero n).IsRegularParameter (clozelCartan n) lam)
    {χ : (clozelNoncompactZero n).envelopingCenter → ℂ}
    (h : (clozelNoncompactZero n).IsInfinitesimalCharacterOfParameter (clozelCartan n)
      ((· ∘ₗ (clozelNoncompactZero n).compactPartInclusion (clozelCartan n)) ''
        (clozelNoncompactZero n).positiveRootsOfForm (clozelCartan n) lam)
      (lam ∘ₗ (clozelNoncompactZero n).compactPartInclusion (clozelCartan n)) 0 χ) :
    (∀ z : VermaGL.center n,
        χ (clozelCenterEquiv z) = VermaShifted.character n (fun p => (wt p.rev : ℂ)) z) ↔
      IsPacketParameter wt lam := by
  obtain ⟨ν, rfl⟩ : ∃ ν, lam = cartanForm ν := ⟨_, eq_cartanForm lam⟩
  rw [infinitesimalCharacter_eq_weight_iff hwt (re_injective_of_isRegularParameter hreg) h]
  exact exists_congr fun π => cartanForm_injective.eq_iff.symm

/-! ## The central character -/

/-- **A character of `B` at a scalar.** If `ξ` has differential `cartanForm ν` with
`∑_j ν_j = k`, then `ξ` takes the value `t ^ k` at an element of `B` whose matrix is the scalar
`t · 1` with `t` on the unit circle. -/
theorem character_eq_zpow_of_scalar
    {ξ : (clozelNoncompactZero n).compactCartanSubgroup (clozelCartan n) →* ℂˣ}
    {ν : Fin n → ℂ}
    (hξ : (clozelNoncompactZero n).IsCharacterDifferential (clozelCartan n) ξ (cartanForm ν))
    {k : ℤ} (hk : ∑ j, ν j = k)
    (b : (clozelNoncompactZero n).compactCartanSubgroup (clozelCartan n)) (t : Circle)
    (hb : clozelMatrix (b : (clozelNoncompactUnitary n).zeroGroup) = (t : ℂ) • 1) :
    ξ b = Circle.toUnits t ^ k := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective t
  have hexp : (b : (clozelNoncompactUnitary n).zeroGroup) = (clozelNoncompactZero n).exp
      ((clozelCartanElem fun _ => θ : clozelCartan n) : (clozelNoncompactZero n).lieAlgebra) := by
    apply clozelMatrix_injective
    rw [hb, clozelMatrix_exp, Matrix.smul_one_eq_diagonal]
    rfl
  apply Units.ext
  rw [hξ _ b hexp, Units.val_zpow_eq_zpow_val, Circle.toUnits_apply, Units.val_mk0,
    Circle.coe_exp, ← Complex.exp_int_mul, cartanForm_clozelCartanElem, ← Finset.sum_mul, hk]
  congr 1
  ring

/-- `λ - ρ_λ` for `λ = cartanForm ((wt + ρ_std) ∘ π)`, with `ρ_λ` the half sum of the roots
pairing positively with `λ`, is the integral form `cartanForm (wt ∘ π)`. -/
theorem cartanForm_weightParameter_sub_rho {wt : Fin n → ℤ} (hwt : Antitone wt)
    (π : Equiv.Perm (Fin n)) :
    cartanForm (weightParameter wt ∘ π) -
        RealReductiveGroup.rho ((clozelNoncompactZero n).positiveRootsOfForm (clozelCartan n)
          (cartanForm (weightParameter wt ∘ π))) =
      cartanForm fun j => (wt (π j) : ℂ) := by
  rw [rho_positiveRootsOfForm_cartanForm, ← cartanForm_sub]
  congr 1
  funext j
  rw [Pi.sub_apply, rhoCoeff_comp, Function.comp_apply, weightParameter_sub_rhoCoeff hwt]

/-- **The central character of the packet.** Let `wt` be antitone and let `ξ` be a character of
`B` with differential `λ - ρ_λ` for `λ = cartanForm ((wt + ρ_std) ∘ π)` and `ρ_λ` the half sum
of the roots pairing positively with `λ`. At an element of `B` with scalar matrix `t · 1`, `ξ`
takes the value `t ^ ∑_p wt_p`. -/
theorem character_weightParameter_of_scalar {wt : Fin n → ℤ} (hwt : Antitone wt)
    (π : Equiv.Perm (Fin n))
    {ξ : (clozelNoncompactZero n).compactCartanSubgroup (clozelCartan n) →* ℂˣ}
    (hξ : (clozelNoncompactZero n).IsCharacterDifferential (clozelCartan n) ξ
      (cartanForm (weightParameter wt ∘ π) -
        RealReductiveGroup.rho ((clozelNoncompactZero n).positiveRootsOfForm (clozelCartan n)
          (cartanForm (weightParameter wt ∘ π)))))
    (b : (clozelNoncompactZero n).compactCartanSubgroup (clozelCartan n)) (t : Circle)
    (hb : clozelMatrix (b : (clozelNoncompactUnitary n).zeroGroup) = (t : ℂ) • 1) :
    ξ b = Circle.toUnits t ^ ∑ p, wt p := by
  rw [cartanForm_weightParameter_sub_rho hwt π] at hξ
  refine character_eq_zpow_of_scalar hξ ?_ b t hb
  push_cast
  exact Equiv.sum_comp π fun j => (wt j : ℂ)

/-- The central character of the packet, for a packet parameter `lam`: a character of `B` with
differential `lam - ρ_lam` (`ρ_lam` the half sum of the roots pairing positively with `lam`)
takes the value `t ^ ∑_p wt_p` at every element of `B` with scalar matrix `t · 1`. -/
theorem IsPacketParameter.character_of_scalar {wt : Fin n → ℤ} (hwt : Antitone wt)
    {lam : clozelCartan n →ₗ[ℝ] ℂ} (h : IsPacketParameter wt lam)
    {ξ : (clozelNoncompactZero n).compactCartanSubgroup (clozelCartan n) →* ℂˣ}
    (hξ : (clozelNoncompactZero n).IsCharacterDifferential (clozelCartan n) ξ
      (lam - RealReductiveGroup.rho ((clozelNoncompactZero n).positiveRootsOfForm
        (clozelCartan n) lam)))
    (b : (clozelNoncompactZero n).compactCartanSubgroup (clozelCartan n)) (t : Circle)
    (hb : clozelMatrix (b : (clozelNoncompactUnitary n).zeroGroup) = (t : ℂ) • 1) :
    ξ b = Circle.toUnits t ^ ∑ p, wt p := by
  obtain ⟨π, rfl⟩ := h
  exact character_weightParameter_of_scalar hwt π hξ b t hb

end Langlands.RealReductive
