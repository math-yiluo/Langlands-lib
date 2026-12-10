import Langlands.Representation.NormalizedIntertwining.Archimedean.IdentityPresentation
import Langlands.Representation.NormalizedIntertwining.Archimedean.RestrictionRegular
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedStrictTransfer
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointCocycle

/-! # Values of normalized presentations and their restrictions -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}
  {N : ℕ} {B : BlockShape N} {π : Blocks F B} {a : Fˣ} {σ : Equiv.Perm (Fin B.length)}

set_option backward.isDefEq.respectTransparency false in
/-- The cocycle with the identity permutation gives the cleared equality of any two
presentations of the same normalized family. -/
theorem normalizedPresentations_cleared_eq_of_identity_cocycle
    (hcoc : NormalizedCocycleAt S a σ 1 π)
    {P Q : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    (hP : IsNormalizedPresentation S a σ π P) (hQ : IsNormalizedPresentation S a σ π Q) :
    ∀ t, Q.den t • P.num t = P.den t • Q.num t := by
  have hdata := hP
  obtain ⟨ds, _, hds, _⟩ := hdata
  let pπ := permutedBlocks σ π
  have hpds : IsBlockParameters S pπ (fun i => ds (σ⁻¹ i)) := fun i => hds (σ⁻¹ i)
  let I := identityPresentation pπ
  have hI : IsNormalizedPresentation S a 1 pπ I := identityPresentation_isNormalized S a pπ hpds
  intro t
  have h := hcoc P I Q hP hI hQ t
  change Q.den t • LinearMap.id.comp (P.num t).1 = (P.den t * 1) • (Q.num t).1 at h
  exact Subtype.ext (by simpa only [Submodule.coe_smul, LinearMap.id_comp, mul_one] using h)

/-- The full normalized cocycle implies uniqueness of normalized presentations. -/
theorem normalizedPresentations_cleared_eq (hcoc : NormalizedCocycleFor F S)
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible)
    {P Q : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    (hP : IsNormalizedPresentation S a σ π P) (hQ : IsNormalizedPresentation S a σ π Q) :
    ∀ t, Q.den t • P.num t = P.den t • Q.num t :=
  normalizedPresentations_cleared_eq_of_identity_cocycle (hcoc a N B π hπ σ 1) hP hQ

set_option backward.isDefEq.respectTransparency false in
/-- When the full normalized family is regular at the image of the parameter, any value of
the restricted family there is a value of the full family. The identity composition
gives the cleared equality of the full presentations used in the comparison. -/
theorem isNormalizedValue_of_restricted_of_identity_cocycle
    (hcoc : NormalizedCocycleAt S a σ 1 π) {κ : Type} [Fintype κ]
    {θ : (κ → ℂ) → Fin B.length → ℂ} (hθ : Differentiable ℂ θ) (s : κ → ℂ)
    {A : InducedMap π (θ s) (permutedBlocks σ π) (permutedParameter σ (θ s))}
    (hA : IsValueAt (IsRestrictedPresentation (IsNormalizedPresentation S a σ π) θ) s A)
    (hreg : IsNormalizedHolomorphicAt S a σ π (θ s)) :
    IsNormalizedValue S a σ π (θ s) A := by
  obtain ⟨Q, ⟨P₀, hP₀, _, hdense, hnum⟩, hQs, rfl⟩ := hA
  obtain ⟨P, hP, hPs⟩ := hreg
  obtain ⟨u, hu⟩ := hdense.nonempty
  let Q₀ := P₀.pullback θ hθ ⟨u, hu⟩
  let R := P.pullback θ hθ ⟨s, hPs⟩
  have heq : ∀ t, R.den t • Q.num t = Q.den t • R.num t := by
    apply Q.weighted_num_eq_of_den_smul_eq R Q₀ R.den_differentiable Q.den_differentiable
    intro t
    calc
      Q₀.den t • (R.den t • Q.num t) = R.den t • (Q₀.den t • Q.num t) := smul_comm _ _ _
      _ = R.den t • (Q.den t • Q₀.num t) := congrArg (fun x => R.den t • x) (hnum t)
      _ = Q.den t • (R.den t • Q₀.num t) := smul_comm _ _ _
      _ = Q.den t • (Q₀.den t • R.num t) :=
        congrArg (fun x => Q.den t • x)
          (normalizedPresentations_cleared_eq_of_identity_cocycle hcoc hP₀ hP (θ t))
      _ = Q₀.den t • (Q.den t • R.num t) := smul_comm _ _ _
  refine ⟨P, hP, hPs, ?_⟩
  change (Q.den s)⁻¹ • Q.num s = (R.den s)⁻¹ • R.num s
  have hRs : R.den s ≠ 0 := hPs
  have hQs' : Q.den s ≠ 0 := hQs
  apply smul_right_injective _ (mul_ne_zero hRs hQs')
  change (R.den s * Q.den s) • ((Q.den s)⁻¹ • Q.num s) =
    (R.den s * Q.den s) • ((R.den s)⁻¹ • R.num s)
  rw [mul_smul (R.den s) (Q.den s) ((Q.den s)⁻¹ • Q.num s), smul_inv_smul₀ hQs',
    mul_comm (R.den s) (Q.den s), mul_smul, smul_inv_smul₀ hRs, heq]

/-- The full normalized cocycle identifies restricted values with regular full values. -/
theorem isNormalizedValue_of_restricted (hcoc : NormalizedCocycleFor F S)
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible) {κ : Type} [Fintype κ]
    {θ : (κ → ℂ) → Fin B.length → ℂ} (hθ : Differentiable ℂ θ) (s : κ → ℂ)
    {A : InducedMap π (θ s) (permutedBlocks σ π) (permutedParameter σ (θ s))}
    (hA : IsValueAt (IsRestrictedPresentation (IsNormalizedPresentation S a σ π) θ) s A)
    (hreg : IsNormalizedHolomorphicAt S a σ π (θ s)) :
    IsNormalizedValue S a σ π (θ s) A :=
  isNormalizedValue_of_restricted_of_identity_cocycle (hcoc a N B π hπ σ 1) hθ s hA hreg

end Langlands.NormalizedIntertwining.Archimedean
