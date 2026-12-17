# The unitary example in degree four

## Embedding character

For the quadratic extension $E/F$ with nonidentity automorphism $c$, `Datum` carries $\kappa\in\{1,-1\}$ and an actual unitary Hecke character $\chi_\kappa$ of $E$ with $c^*\chi_\kappa=\chi_\kappa^{-1}$. The restriction to the idèle classes of $F$ is trivial for the positive sign. For the negative sign its kernel must be the image of the idèle class norm. This is the norm subgroup description of the quadratic restriction $\omega_{E/F}$ by global class field theory. Lean uses the kernel condition directly. See Mok §2.1 pp. 8–9, (2.1.4)–(2.1.9). `principal` realizes the choice $(1,1)$. A choice of $\chi_-$ is an input for the example below.

Take the [degree-four sum](Examples.md) $1[1]\boxplus 1[3]$ on $\mathrm{GL}_4$ over $E$. The trivial line has orthogonal sign, so the block signs to compare are $(-1)^{n-1}$ for $n=1,3$. Mok §2.4 pp. 26–27 prescribes the sign $\kappa(-1)^{4-1}$ for the image under $\xi_{\chi_\kappa}$. Enumerating the two indices in `four_parity` gives agreement for $\kappa=-1$, and `four_requires_negative` proves that a positive total parity forces this choice. This is a calculation of signs on the GL side. The factorization through the embedding and the classification of the associated representations are separate inputs.

## Interchanging the two primes

`Split p w` requires $w$ and its conjugate to be distinct and to lie over $p$. Evaluate both characters on corresponding units using the equivalence of completions induced by $c$. The finite component formula for pullback and the conjugation law give `finite_opposite`. Removing the embedding character from a trivial seed gives

$$
(\chi_w(cx)^{-1},\chi_{\bar w}(x)^{-1})
 = (\chi_{\bar w}(x),\chi_{\bar w}(x)^{-1}).
$$

Thus the swap is componentwise inversion (`seed_swap`). This scalar calculation uses both actual completions. At the level of GL parameter sums, `four_split` takes two component assignments satisfying the duality law after identification of the local fields. It proves that interchanging them swaps the ordered localization and that the two localized sums are dual by the [block localization identity](Blocks.md). See Mok §2.4 p. 31, (2.4.21)–(2.4.24). The assignments and their compatibility with local correspondence have to be supplied in applications.

## Selection

Mok §2.5 pp. 33–35, (2.5.1)–(2.5.2) and Theorem 2.5.2 use a singleton packet with trivial pairing at split places. `splitLocalization` presents the trivial component by an empty good family and `splitPacket` uses a specified GL label. In fact `empty_character` lifts through the quotient to show that **every** character on this component is trivial. The only vector on the empty type is zero.

For any restricted occurrence, assume `SplitFibers`, meaning that the good families at the indicated split finite places have empty index types. By `split_contribution`, the change of seed above leaves the local factor equal to one. `selected_four_nonsplit` uses the finite support $S$ of the local characters. It excludes every such split place from $S$ and proves that selection for the full component quotient is equivalent to

$$
\prod_{v\in S}\langle \operatorname{loc}_v(e_{\rm short}),\pi_v\rangle
 = r_{\rm short,long}.
$$

The proof restricts `selected_full_four` to $S$ since the support of a character evaluation is contained in that of the characters. The [pair factors and their sign laws](Epsilon.md) remain explicit hypotheses. The product runs over places of $F$, while the root number on the right is formed over $E$.
