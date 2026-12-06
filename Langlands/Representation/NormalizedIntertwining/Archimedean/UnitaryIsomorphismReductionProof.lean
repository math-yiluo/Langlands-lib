import Langlands.Representation.NormalizedIntertwining.Archimedean.IdentityPresentation
import Langlands.Representation.NormalizedIntertwining.Archimedean.UnitaryIsomorphismReduction

/-!
# Proof of the reduction of the archimedean unitary isomorphism statement

The identity permutation has a normalized presentation by identity maps. By the cocycle
relation for `σ` and `σ⁻¹`, the value of `N(σ⁻¹, σπ, ·)` at `σs` composed with that of
`N(σ, π, ·)` at `s` is the identity, and symmetrically. With holomorphy at unitary inversion
differences for `σ⁻¹` and `σs`, this makes every value of `N(σ, π, ·)` at `s` bijective. See
the paired Markdown.
-/

noncomputable section

open MeasureTheory

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis

-- As in `Langlands.Representation.NormalizedIntertwining.Archimedean.Basic`.
attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

/-! ### The identity permutation -/

theorem identityPresentation_value_apply (π : Blocks F B) (t : Fin B.length → ℂ)
    (f : inducedKFinite π t) :
    (((identityPresentation π).value t).1 f : Langlands.GeneralLinear N F → ℂ) = f := by
  simp only [MeromorphicFamily.value, identityPresentation, inv_one]
  exact one_smul ℂ (f : Langlands.GeneralLinear N F → ℂ)

/-- A permutation equal to `1` has a normalized presentation that is regular and bijective at
every parameter. -/
theorem exists_identity_presentation [MeasurableSpace F] (S : ParameterSystem F) (a : Fˣ)
    {π : Blocks F B} {ds : Fin B.length → List S.Param} (hds : IsBlockParameters S π ds)
    (τ : Equiv.Perm (Fin B.length)) (hτ : τ = 1) :
    ∃ P : MeromorphicFamily π (permutedBlocks τ π) id (permutedParameter τ),
      IsNormalizedPresentation S a τ π P ∧
        ∀ t, P.IsRegularAt t ∧ Function.Bijective (P.value t).1 := by
  subst hτ
  refine ⟨identityPresentation π, identityPresentation_isNormalized S a π hds,
    fun t => ⟨show (1 : ℂ) ≠ 0 from one_ne_zero, ?_⟩⟩
  have hv (f : inducedKFinite π t) : ((identityPresentation π).value t).1 f = f :=
    Subtype.ext (identityPresentation_value_apply π t f)
  exact ⟨fun f g hfg => (hv f).symm.trans (hfg.trans (hv g)), fun f => ⟨f, hv f⟩⟩

/-! ### Composites of mutually inverse permutations -/

private theorem inversionDifference_zero_inv {m : ℕ} (σ : Equiv.Perm (Fin m))
    (s : Fin m → ℂ) (hs : ∀ ij ∈ permutationInversions m σ, (s ij.1 - s ij.2).re = 0) :
    ∀ ij ∈ permutationInversions m σ⁻¹, (s (σ⁻¹ ij.1) - s (σ⁻¹ ij.2)).re = 0 := by
  intro ij hij
  obtain ⟨hlt, hinv⟩ := (mem_permutationInversions_iff m _ _).1 hij
  have h : (σ⁻¹ ij.2, σ⁻¹ ij.1) ∈ permutationInversions m σ := by
    apply (mem_permutationInversions_iff m _ _).2
    refine ⟨hinv, ?_⟩
    simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using hlt
  have he := hs _ h
  simp only [Complex.sub_re] at he ⊢
  linarith

/-- Clearing denominators: if `r • (A' ∘ A) = (p q) • C` with `p, q, r ≠ 0`, then
`(q⁻¹ A') ∘ (p⁻¹ A) = r⁻¹ C`. -/
private theorem comp_eq_of_scaled {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module ℂ M₁]
    [AddCommGroup M₂] [Module ℂ M₂] [AddCommGroup M₃] [Module ℂ M₃]
    {p q r : ℂ} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    {A : M₁ →ₗ[ℂ] M₂} {A' : M₂ →ₗ[ℂ] M₃} {C : M₁ →ₗ[ℂ] M₃}
    (h : r • A'.comp A = (p * q) • C) :
    (q⁻¹ • A').comp (p⁻¹ • A) = r⁻¹ • C := by
  have hAC : A'.comp A = (r⁻¹ * (p * q)) • C := by
    rw [mul_smul, ← h, inv_smul_smul₀ hr]
  rw [LinearMap.smul_comp, LinearMap.comp_smul, hAC, smul_smul, smul_smul]
  congr 1
  field_simp

variable [MeasurableSpace F] {S : ParameterSystem F} {a : Fˣ}

/-- If `σ' σ = 1`, the composite of values of `N(σ, π, ·)` at `s` and of `N(σ', σπ, ·)` at `σs`
is bijective: by the cocycle relation it is the value of the identity presentation. -/
theorem bijective_comp_of_mul_eq_one (hcoc : NormalizedCocycleFor F S) {π : Blocks F B}
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible) {σ σ' : Equiv.Perm (Fin B.length)}
    (hone : σ' * σ = 1)
    {P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    {Q : MeromorphicFamily (permutedBlocks σ π)
      (permutedBlocks (B := permutedShape B σ) σ' (permutedBlocks σ π)) id
      (permutedParameter (B := permutedShape B σ) σ')}
    (hP : IsNormalizedPresentation S a σ π P)
    (hQ : IsNormalizedPresentation S a (B := permutedShape B σ) σ' (permutedBlocks σ π) Q)
    {s : Fin B.length → ℂ} (hPs : P.IsRegularAt s)
    (hQs : Q.IsRegularAt (permutedParameter σ s)) :
    Function.Bijective
      (⇑(Q.value (permutedParameter σ s)).1 ∘ ⇑(P.value s).1) := by
  have ⟨ds, _, hds, _⟩ := hP
  obtain ⟨R, hR, hRs⟩ := exists_identity_presentation S a hds (σ' * σ) hone
  have hc := hcoc a N B π hπ σ σ' P Q R hP hQ hR s
  have hRd : R.den s ≠ 0 := (hRs s).1
  have hPd : P.den s ≠ 0 := hPs
  have hQd : Q.den (permutedParameter σ s) ≠ 0 := hQs
  have heq : (Q.value (permutedParameter σ s)).1.comp (P.value s).1 = (R.value s).1 :=
    comp_eq_of_scaled hPd hQd hRd hc
  rw [← LinearMap.coe_comp, heq]
  exact (hRs s).2

/-- If `g ∘ f` and `h ∘ g` are bijective, so is `f`. -/
private theorem bijective_of_comp_bijective {α β γ δ : Type*} {f : α → β} {g : β → γ}
    {h : γ → δ} (hgf : Function.Bijective (g ∘ f)) (hhg : Function.Bijective (h ∘ g)) :
    Function.Bijective f := by
  have hg : Function.Injective g := hhg.1.of_comp
  refine ⟨hgf.1.of_comp, fun b => ?_⟩
  obtain ⟨a, ha⟩ := hgf.2 (g b)
  exact ⟨a, hg ha⟩

/-! ### The reduction -/

theorem unitaryIsomorphismFor_of_cocycle_holomorphy (hcoc : NormalizedCocycleFor F S)
    (hhol : UnitaryInversionHolomorphyFor F S) : UnitaryIsomorphismFor F S := by
  intro a N B π hπ σ s hs
  refine ⟨hhol a N B π hπ σ s hs, ?_⟩
  intro A hA
  obtain ⟨P, hP, hPs, rfl⟩ := hA
  have hirr (i : Fin B.length) : (π i).IsIrreducibleAdmissible := (hπ i).1
  have hπ' (i : Fin (permutedShape B σ).length) :
      (permutedBlocks σ π i).IsIrreducibleAdmissible ∧
        S.IsUnitarizable (permutedBlocks σ π i) :=
    hπ (σ⁻¹ i)
  have hs' := inversionDifference_zero_inv σ s hs
  obtain ⟨Q, hQ, hQs⟩ :=
    hhol a N (permutedShape B σ) (permutedBlocks σ π) hπ' σ⁻¹ (permutedParameter σ s) hs'
  have hcomp := bijective_comp_of_mul_eq_one hcoc hirr (inv_mul_cancel σ) hP hQ hPs hQs
  have hπ'' (i : Fin (permutedShape (permutedShape B σ) σ⁻¹).length) :
      (permutedBlocks (B := permutedShape B σ) σ⁻¹ (permutedBlocks σ π) i).IsIrreducibleAdmissible ∧
        S.IsUnitarizable (permutedBlocks (B := permutedShape B σ) σ⁻¹ (permutedBlocks σ π) i) :=
    hπ' ((σ⁻¹)⁻¹ i)
  have hs'' := inversionDifference_zero_inv σ⁻¹ (permutedParameter σ s) hs'
  obtain ⟨R, hR, hRs⟩ :=
    hhol a N (permutedShape (permutedShape B σ) σ⁻¹)
      (permutedBlocks (B := permutedShape B σ) σ⁻¹ (permutedBlocks σ π)) hπ'' (σ⁻¹)⁻¹
      (permutedParameter (B := permutedShape B σ) σ⁻¹ (permutedParameter σ s)) hs''
  have hirr' (i : Fin (permutedShape B σ).length) :
      (permutedBlocks σ π i).IsIrreducibleAdmissible :=
    (hπ' i).1
  have hcomp' := bijective_comp_of_mul_eq_one hcoc hirr' (inv_mul_cancel σ⁻¹) hQ hR hQs hRs
  exact bijective_of_comp_bijective hcomp hcomp'

/-- The archimedean cocycle relation and holomorphy at unitary inversion differences imply
MW §I.1 (3) for `GL_N(ℝ)` and `GL_N(ℂ)`. -/
theorem unitaryIsomorphismReduction : UnitaryIsomorphismReductionStatement :=
  fun hcoc hhol =>
    ⟨unitaryIsomorphismFor_of_cocycle_holomorphy hcoc.1 hhol.1,
      unitaryIsomorphismFor_of_cocycle_holomorphy hcoc.2 hhol.2⟩

end Langlands.NormalizedIntertwining.Archimedean
