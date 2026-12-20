# Spectral arguments of the classical reflection

For a finite extension $E/F$ in the common closure let $d_F$ denote the
base geometric Weil degree and $q_F$ the base residue cardinality. The
spectral character `CommonClosureSpectral.character F E s` on $W_E$ is

$$
 c_{E,s}(a)=\exp(-s\log q_F)^{d_F(a)}.
$$

The parameter uses **arithmetic** Frobenius. Accordingly `Tower.artinPower`
is $c_{E,s}^{-1}$ and `spectralL s X` is the twist of $X$ by this inverse.
At $s=1$, `artinPower_one` identifies it with the positive `artinNorm`.
The same $q_F$ and $d_F$ enter the construction over the base and over $E$,
so restriction from the base recovers the extension character. Additivity
of the spectral parameter gives `artinPower_double`.

For arbitrary nonarchimedean GL parameters $X,Y$, twisting just $X$ gives

| Operation | Shift of the output | Parameter identity |
| --- | --- | --- |
| $X\otimes Y^\vee$ over $E$ | $s$ | `mixedL_spectral` |
| signed square over $F$ | $2s$ | `squareL_spectral` |
| signed Asai for quadratic $E/F$ | $2s$ | `asaiL_spectral` |

The mixed identity follows entrywise from the tensor matrix. The square
and Asai identities use their character twist formulas. For Asai, the
restriction just proved is essential to applying the formula on both cosets.

`spectralFactorEquiv` is the identity on the dual vector space of the
geometric pair. The contragredient evaluates the parameter at $a^{-1}$,
so the actual twist on `artinFactorPair` is by $c_{E,s}(a)$. The nilpotent
operator is preserved since the twist is trivial on the Deligne factor.
`squareSpectralEquiv` and `asaiSpectralEquiv` give the pure factor pair
equivalences with the base character at $2s$.

`mixedSpectralEquiv` gives the equivalence after induction to $F$ with
the base character at $s$. First restrict the preceding equivalence to the
nested Weil subgroup and induce it. On the resulting equivariant functions
the final isomorphism multiplies the value at $g$ by $c_{F,s}(g)^{-1}$.
This commutes with the induced monodromy $f(g)\mapsto\nu(g)N(f(g))$
by linearity and commutation of the two scalars. In particular both the
trivial and quadratic extensions use the same shift for the mixed grade.

## Source

These are representation-level derivations of the arguments of the two
factors in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
§1.7 p. 25 and §2.2 pp. 39–40, with the Frobenius convention of §1.1
p. 16. The calculation uses the Library's geometric spectral character and
its dual convention for Artin factors. It requires no gamma factor identity.
