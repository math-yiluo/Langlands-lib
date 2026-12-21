# Test functions compactly supported modulo the central torus

Module `Langlands.Stabilization.Conventions.AuxiliaryData`. It defines the space of test
functions on an auxiliary space as both Arthur and Mœglin–Waldspurger define it, so that it can
be compared with the Library's `Langlands.Endoscopy.SimultaneousTransfer.Auxiliary.testSpace`.
The comparison is stated in `Langlands.Stabilization.Conventions.AuxiliaryDataStatement`.

Sources: Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, 2016
(`moeglin-waldspurger-2016-twisted-stabilization-1`), I.2.1, p. 27, and I.2.4, p. 34; Arthur,
*The endoscopic classification of representations*, 2013
(`arthur-2013-endoscopic-classification`), §2.1, p. 53, §3.1, p. 123, and §3.2, pp. 131–133.

## Origin

For an endoscopic datum `G'`, Mœglin–Waldspurger (I.2.1, p. 27) choose auxiliary data
`G'_1, G̃'_1, C_1, ξ̂_1`: a central extension `1 → C_1 → G'_1 → G' → 1` of quasi-split groups
by an induced torus `C_1`, a twisted space `G̃'_1` over `G'_1` à torsion intérieure lying over
`G̃'`, and an `L`-embedding `ξ̂_1`, which determines a character `λ_1` of `C_1(F)`. On p. 34
(I.2.4) they write `C^∞_{c,λ_1}(G̃'_1(F))` for the smooth functions `f_1` on `G̃'_1(F)` with

`f_1(c_1 δ_1) = λ_1(c_1)⁻¹ f_1(δ_1)` for `c_1 ∈ C_1(F)`,

that are compactly supported modulo `C_1(F)`.

Arthur (§3.2, p. 131) attaches to `G'` an auxiliary datum `(G̃', ξ̃')` of the same kind: a
central extension of `G'` by an induced torus `C̃'` and an `L`-embedding `ξ̃'`, which give a
character `η̃'` of `C̃'(F)` (p. 53; in the global setting of p. 131 an automorphic character of
`C̃'(A)/C̃'(F)`). On p. 53 (§2.1) the transferred functions satisfy
`f'(z' δ') = η̃'(z')⁻¹ f'(δ')` for `z' ∈ C̃'(F)`. On p. 123 (§3.1) the equivariant Hecke algebra
`H(G, χ)` consists of the functions with `f(x z) = f(x) χ(z)⁻¹` for `z` in a central subgroup
`X_G` that are compactly supported modulo `X_G`, and on p. 133 (§3.2) Arthur uses it for the
auxiliary group, with a central subgroup `X̃'` and the character `χ̃' = χ η̃'` combining
`η̃'` with the central character `χ` of `G`. Since the subgroup is central,
multiplying by `z` on the left or on the right is the same.

The Library's `Langlands.Endoscopy.SimultaneousTransfer.Auxiliary` records an auxiliary datum
by group schemes `C`, `J` (for `G'_1`) and `H` (for `G'`) over `F`, the inclusion `i : C → J` of
an induced central torus and the projection `π : J → H`, with charts that write a point of
`G̃'_1(F)` as `p · δ` for a fixed upstairs origin `δ` and `p ∈ J(F)`. Its test space
`Auxiliary.testSpace χ` asks for the support to lie over a compact subset of `H(F)`, a
different form of the support condition. The definition below uses the form of both sources.

## Definition

`moduloCenterTestSpace E χ`, for an auxiliary datum `E : Auxiliary θ φ` and a character
`χ : C(F) → ℂˣ`, is the complex subspace of functions `f : J(F) → ℂ` such that

- `f` is locally constant (smooth, `F` being nonarchimedean);
- `f (E.includeCenter c * p) = χ(c)⁻¹ f(p)` for all `c ∈ C(F)` and `p ∈ J(F)`;
- there is a compact set `K ⊆ J(F)` such that for each `p` with `f(p) ≠ 0` some `c ∈ C(F)`
  has `E.includeCenter c * p ∈ K`, that is, the support of `f` lies in `C(F) K`.

The proofs that this set contains `0` and is closed under sums and scalar multiples are part of
the definition and follow those of `Auxiliary.testSpace`.
