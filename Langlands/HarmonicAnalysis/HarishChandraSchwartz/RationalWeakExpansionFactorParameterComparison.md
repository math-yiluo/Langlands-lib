# The characters of two auxiliary c-integrals agree on their common Levi

The module `RationalWeakExpansionFactorParameters` transports an unramified parameter `z` of
the original standard Levi scheme `M = M_I` to the parameter scheme of one auxiliary
cocharacter `ψ_α = aux(α, n·ζ)` (`factorParameterIso`, `rationalUnramifiedCharacterTransport`),
and `factorParameterTransport_apply` evaluates the resulting character of the Levi subgroup of
`ψ_α` as `m ↦ z(n⁻¹ m n)`. This module compares the characters obtained from two outer
cocharacters `α` and `α'` with the same Levi subgroup `M'`: both auxiliary Levi subgroups are
`n M n⁻¹` (as subgroups of `G(F)`), but they are different subtypes, carried by different
parameter schemes, so the comparison is stated at points with the same image in `G(F)`.

## Source

Waldspurger, *La formule de Plancherel pour les groupes p-adiques d'après Harish-Chandra*
(2003), `waldspurger-2003-plancherel`, SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`.

- V.1, printed pp. 288–289 (one-based PDF pp. 54–55), defines the two factors of
  `c_{P'|P}(s, ω)` using `J_{P_s|s·P}(sω)` and `J_{P̃_s|s·P}(sω̌)` on the common Levi `s·M`.
- IV.1 (12), printed p. 283 (one-based PDF p. 49), gives the length-additive composition
  used in `negativeBase_pairFamily_comp` (module `RationalWeakExpansionFactorBaseChange`)
  for `P_s`, `s·P` and `P̃_s`.
- In the nested case of V.1.1 (4), printed p. 292 (one-based PDF p. 58), Waldspurger uses
  `J_{P̄'|P'}` on the induction-in-stages model.

In the Library the integrals towards `P_s = P(aux(α, β))` and `P̃_s = P(aux(-α, β))`
use the parameter schemes of two auxiliary centralizers, with `P(α) = P'` and `P(β) = s·P`
(module `RationalWeakExpansionAuxiliaryOuterCell`). The derived comparison lemmas below
identify the two transports of `z` with the character `m ↦ z(n⁻¹ m n)` of `s·M`.
The inverse parameter `z⁻¹` gives the inverse character. The application takes `α' = -α`.

## Setting

As in `RationalWeakExpansionFactorParameters`:

- `F` is a nonarchimedean local field, `G` a connected reductive group over `F` (`hG`), affine
  and locally of finite type, with a maximal split torus `i : T → G` (`hi`) and a cocharacter
  `ν` of `T` that pairs nontrivially with every relative root (`hν`); the positive roots and
  simple roots are those positive on `ν`.
- `I` and `I'` are finite sets of simple roots; `M = M_I` and `M' = M_{I'}` are the standard
  Levi subgroups, `M₀ = Standard.leviScheme i ν (rootSet i ν I)` is the scheme of `M`, and
  `ζ` is a standard cocharacter for `I` (`hζ`).
- `n` is a point of the normalizer of the torus with `n M n⁻¹ ⊆ M'` (`hn`), and
  `n·ζ = conjugatedCocharacter i ζ n`.
- `α` and `α'` are cocharacters of `T` whose Levi subgroups (dynamic centralizers) both equal
  `M'` (`hα`, `hα'`), and `ψ_α = aux(α, n·ζ)`, `ψ_{α'} = aux(α', n·ζ)`.
- `z` is an unramified character of `M₀(F)` (an element of
  `unramifiedCharacters (fun a => (rationalNormCharacters M₀ a).toMul)`), and
  `par_α z = rationalUnramifiedCharacterTransport (factorParameterIso … α hα).symm z` its
  transport to the parameter scheme of `ψ_α`; `parameterTransport ψ_α (par_α z)` is the
  resulting character of the Levi subgroup `levi ψ_α` of `G(F)`.

## Statements

Let `m ∈ levi ψ_α` and `m' ∈ levi ψ_{α'}` have the same image in `G(F)`.

- `factorParameterTransport_apply_eq_of_coe`:
  `parameterTransport ψ_α (par_α z) m = parameterTransport ψ_{α'} (par_{α'} z) m'`.
- `factorParameterTransport_inv_apply_eq_of_coe`:
  `parameterTransport ψ_α ((par_α z)⁻¹) m = parameterTransport ψ_{α'} (par_{α'} (z⁻¹)) m'`.
  The inverse on the left is in the parameter group of `ψ_α`.

## Proof

By `factorParameterTransport_apply`, the two sides of the first statement are the values of
`z` (read on `M(F)` through `leviRationalPointHomeomorph`) at the conjugates
`conjugationEquiv n … m` and `conjugationEquiv n … m'`, whose images in `G(F)` are `n⁻¹ m n`
and `n⁻¹ m' n` (`conjugationEquiv_apply`). These agree because `m` and `m'` have the same
image. For the second statement, `parameterTransport` is a group homomorphism (`map_inv`), so
both sides are inverses of values of `z` at the same two conjugates.
