# Proof: the factor (5.10) is invariant under conjugation and isomorphisms of rigid inner twists

This module proves the Library statement
`Langlands.Endoscopy.Rigid.RigidWhittakerInvarianceStatement` of
`Langlands/Endoscopy/Rigid/WhittakerFactorStatement.lean`, in an arbitrary universe `u`:

```lean
theorem Langlands.Endoscopy.Rigid.rigidWhittakerInvariance :
    RigidWhittakerInvarianceStatement.{u}
```

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016)
(source id `kaletha-rigid-inner-forms-2016`), Proposition 5.6, invariance part, printed
p. 602 (PDF p. 45), for the factor (5.10) of §5.4, printed pp. 608–609 (PDF pp. 51–52):
`Δ'[ė, 𝔴, ψ, z](γ, δ') = Δ'_λ(γ, δ) · ⟨inv(δ, δ'), ṡ_{γ,δ}⟩`.

The statement: for every rigid inner twist `t = (ψ, z)` realized by `Z`, a value `w` of (5.10)
at `(γ, δ')` (`IsRigidFactorValue'`) is a value at `(γ, x δ' x⁻¹)` for every `x ∈ G'(F)`; and
for an isomorphism `e = (f, g) : (ψ₁, z₁) → (ψ₂, z₂)` (`RigidInnerTwist.Iso`), a value for
`(ψ₁, z₁)` at `(γ, δ')` is a value for `(ψ₂, z₂)` at `(γ, f(δ'))`, where `f(δ')` is the image of
`δ'` under `e.hom.hom` on `F`-points. No hypothesis on `Δ` is made. The statement module is
imported unchanged and the proof adds no hypothesis. It uses only the axioms `propext`,
`Classical.choice` and `Quot.sound`.

## Argument

A value of (5.10) is `w = a · b` for terms `a`, `b` satisfying `IsRigidFactorTerms` at
`(γ, δ')`; (5.10) and (5.1) share these terms and differ only in how `a` and `b` are combined.
The module `Langlands.Endoscopy.Rigid.TransferFactorInvarianceProof` (which also proves the
invariance statement `RigidFactorInvarianceStatement` for (5.1), as `rigidFactorInvariance`)
proves that the same `a`, `b` are terms at `(γ, x δ' x⁻¹)` (`isRigidFactorTerms_conj_rational`)
and, for `(ψ₂, z₂)`, at `(γ, f(δ'))` (`isRigidFactorTerms_iso`): Kaletha's observation that
`inv(δ, δ')` depends only on the isomorphism class of `δ'` in `𝒞_Z(δ)`. So `w = a · b` is
again a value.

## Declarations

- `rigidWhittakerInvariance` (namespace `Langlands.Endoscopy.Rigid`): introduces the binders of
  the statement; for each part it unpacks `IsRigidFactorValue'` into `a`, `b`, the terms `h`
  and the equation `w = a · b`, and returns the same `a`, `b` and equation with
  `isRigidFactorTerms_conj_rational … δ' x a b h`, respectively
  `isRigidFactorTerms_iso … t₁ t₂ e Δ gH δ' a b h` (all arguments explicit). The instance
  `IsGalois F K` needed by these lemmas is a binder of the statement.
