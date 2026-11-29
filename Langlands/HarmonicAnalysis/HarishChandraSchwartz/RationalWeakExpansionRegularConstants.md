# The constants of the regular-point weak expansion on pure tensors

This module states the second of two steps into which the pure-tensor form of Waldspurger's
Proposition V.1.1, `UnweightedRegularPureTensorIdentityStatement`, splits. The first step is
`WeakJacquetRegularDecompositionStatement` (module `RationalWeakExpansionRegularDecomposition`).
The module also proves that the two steps together imply the pure-tensor form. The source is the proof of Proposition V.1.1 in J.-L. Waldspurger, *La formule
de Plancherel pour les groupes p-adiques, d'après Harish-Chandra*, J. Inst. Math. Jussieu 2
(2003), printed pp. 289–292.

Both declarations use the setting of `UnweightedRegularPureTensorIdentityStatement`:
a discrete series `π` of the standard Levi `M(F)`, square integrable modulo the split centre
for the Haar measure `mu`, a proper outer standard parabolic `P' = M'U'` (some simple root lies
outside `I'`), a special vertex compact `K` in which the Weyl representatives lie, the common
source normalization of the lower density packages `PM s`, a regular unitary unramified twist
`χ`, and for every Weyl index `s` a regular rational extension `C s` of `c_{P'|P}(s, ·)` at
`χ`. For an adapted compact-open normal basis, `D` is `standardCasselmanPairingData`; its
`D.Nbar` is the radical of `P'` and `D.N` the opposite radical. The two normalized Jacquet
actions of the induced representation `I_P^G(π ⊗ χ)` are twisted by
`standardRadicalModulus`, and their unitary parts are taken along the split component
`standardComponentHom hA`. Write `L_s(v ⊗ ℓ)(m')` for
`lowerCompactCoefficient … (PM s) χ ((C s).value ((compactTensor χ).symm (v ⊗ ℓ))) m'`, the
coefficient `E^{M'}_{M' ∩ s·P}(c_{P'|P}(s, ω)(v ⊗ ℓ))` of the source, evaluated at `m'`, and `γ(G|M')` for
the real constant `RationalDynamicSource.gammaReal` of the cocharacter of `P'` and `K`.

## `WeakExpansionRegularConstantsStatement`

This statement collects the equalities `γ(P, s, ω) = γ(G|M')^{-1}` of the proof (printed
pp. 290–292). Let `b` be a stable Casselman pairing and `c` a family of complex numbers indexed
by the Weyl indices. Suppose that for all `v`, `ℓ` and `m'`

`weakCasselmanTensorValue … b m' (v ⊗ ℓ) = Σ_s c_s · L_s(v ⊗ ℓ)(m')`.

Then every `c_s` equals `1`. In the source, formula (2) and the coefficient identity
`ϕ_s(m') = γ(G|M')^{-1} ⟨π_s(m') v_s, v̌_s⟩` of p. 290 give such an expansion with `c_s = γ(P, s, ω) γ(G|M')`. Formula (3) (the transport to another
parabolic `P_1`) and formula (4) (the computation on `Ū' ∩ K` when `P ⊂ P'`) show that
`γ(P, s, ω) = γ(G|M')^{-1}`, so these `c_s` equal `1`. The statement is uniqueness of the
constants as well. By assertion (1) (`WeakJacquetRegularDecompositionStatement`), each `L_s` is
a nonzero matrix coefficient that can be
isolated by choosing `v` with vanishing components away from `s`, so any family `c` with the
displayed property equals this one.

## `unweightedRegularPureTensorIdentity_of_steps`

`WeakJacquetRegularDecompositionStatement` and `WeakExpansionRegularConstantsStatement`
imply `UnweightedRegularPureTensorIdentityStatement`. The proof fixes the
data of that statement and applies `WeakJacquetRegularDecompositionStatement` to obtain the
`τ_s`, `e` and `eDual`. Schur's lemma in the form `StablePairingData.weakJacquetPairingDiagonal`
then gives constants `c_s` with

`weakCasselmanTensorValue … b m' (v ⊗ ℓ) = Σ_s c_s ⟨eDual(ℓ̄)_s, τ_s(m') e(v̄)_s⟩`;

`weakCasselmanTensorValue` unfolds by definition to the unitary coefficient
`unitaryCoefficientTensorConstantTerm` at `leviRationalPointHomeomorph m'`. The coefficient identity of
`WeakJacquetRegularDecompositionStatement` turns the right side into `Σ_s (c_s γ(G|M')) L_s(v ⊗ ℓ)(m')`.
`WeakExpansionRegularConstantsStatement`, applied to the constants `c_s γ(G|M')`, shows that
they all equal `1`, which is the pure-tensor identity.

Combined with `unweightedRegularPointIdentity_of_pureTensors`, the two statements therefore
give `UnweightedRegularPointIdentityStatement`. This file states the second step and does not
prove it.
