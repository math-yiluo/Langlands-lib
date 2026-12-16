# Sign changes in the four reductions

`SignData` retains the numerical data in the reductions for [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Proposition 5.1.2, §5.2](https://arxiv.org/abs/2410.13504v3). A row records a good base class, its length and one character value. Write $q$ for the length of one half of the paired part as a Weil representation. The weight is $2q+\sum d_i$, counting irreducible constituents with multiplicity. The exponent is

$$
q+\sum_i\lfloor d_i/2\rfloor + r_{\mathrm{id}}(\{\rho_i\mid d_i\text{ odd}\}),
$$

using the multiset of odd middle positions with identity duality, since the good bases are fixed. The distinguished value is the product of the character values at even lengths. `Star` equates it to $(-1)$ raised to this exponent times the representation sign.

`Step` models the following changes to the data. The sign of the larger representation is required to be $(-1)^k$ times that of the smaller representation. This is the representation-theoretic sign input to the numerical comparison.

* Removing a paired part of half-length $r>0$ removes $k=r$ from the exponent.
* Removing two positive lengths $m,n$ of the same parity over one base, with equal values squaring to one, removes $k=(m+n)/2$. For odd lengths the two middle entries form one extra pair, by `pairCount_add`. For even lengths the two generator values multiply to one. This includes repeated equal lengths.
* Removing an even positive length $n$ of value one removes $k=n/2$.
* Shortening $n+2$ to $n>0$ with unchanged value removes $k=1$. The parity and all middle positions are unchanged.

`Step.effect` proves in each case that the weight drops by $2k$, the exponent drops by $k$ and the distinguished value stays fixed. Thus `Step.weight_lt` gives strict descent, and `Step.star_iff` cancels the two copies of $(-1)^k$. The relation retains only the data needed for these identities. Conditions for realizing the reductions by embeddings of representations, such as adjacency or an available gap, must be established separately.
