# Valuation parity and the unramified splitting

`Langlands.Endoscopy.Cover.unramifiedChi` proves
[`UnramifiedChiStatement`](Unramified.md). The argument uses the assumed
algebraic χ-data, character descent and topological exactness. It works in
both characteristics allowed by the statement.

## Recovering the pair-field sign from the absolute value

Fix a symmetric index $a$ and a shared uniformizer $\pi$. Write $E=F_a$
and $L=F_{\pm a}$. The given absolute value on $K$ is invariant under
$\operatorname{Gal}(K/F)$. Indeed, local compactness makes $F$ proper and
hence complete, so the absolute value on the finite extension $K$ coincides
with the spectral norm. The latter is invariant under $F$-automorphisms.

If $y\in E^\times$ and $|y|=|\pi|^n$, then a norm $y\sigma(y)$ in the
sense of `CoverDatum.IsNorm` has absolute value $|\pi|^{2n}$. Since
$0<|\pi|<1$, equality to $|\pi|$ would give $2n=1$ in $\mathbb Z$.
This proves `SharedUniformizer.not_isNorm`.

For $x,y\in L^\times$ of equal absolute value, put $u=x/y$. Both $\pi$
and $u\pi$ have absolute value $|\pi|$, so the quadratic restriction of
any given algebraic χ-data $\chi^0$ takes the value $-1$ on both.
Multiplicativity gives $\chi^0_a(u)=1$ and hence
$\chi^0_a(x)=\chi^0_a(y)$ (`IsChi.pair_eq_of_norm_eq`).

## Existence and uniqueness on the index fields

`IsChi.exists_unramified` assigns to $x\in E^\times$ the value
$\chi^0_a(y)$ of any $y\in L^\times$ with $|y|=|x|$. Such a $y$ exists
by `SharedUniformizer.exists_pair`, since a power of $\pi$ suffices.
The pair-field calculation proves independence of the representative and
preserves the quadratic restriction. Products of representatives represent
products. Conjugating a representative gives a representative at the
conjugate index, by conjugation of the pair stabilizer and invariance of
the absolute value. The same representative works at $-a$. The three
character laws thus follow from those for $\chi^0$.

At asymmetric indices the construction uses the constant $1$. It also uses
$1$ for absolute values absent from a symmetric pair field, to define the
ambient function on $K^\times$. Every such function of the absolute value
is locally constant there, since $|w-z|<|z|$ implies $|w|=|z|$. On the
unit sphere the representative $1$ gives the required triviality.

For any unramified χ-data and **every** shared uniformizer, $|x|=|\pi|^n$
implies $|x/\pi^n|=1$. Thus `IsUnramifiedChi.parity` gives

$$
\chi_a(x)=\chi_a(\pi^n)=\chi_a(\pi)^n=(-1)^n.
$$

The middle equality uses the homomorphism on $E^\times$ for all integer
powers. Together with triviality at asymmetric indices, this proves
`eq_on_field` and `sq_eq_one`. Uniqueness only concerns the index fields.

## The genuine character and its kernel

The first clause of `CharacterFormulas` gives a unique genuine character
$\theta$ for the constructed family. Every orbit coordinate of a signed
lift lies in its index field, so `eq_on_field` gives the same product
for every unramified family. Each factor and the extra central sign square
to one. Passing through the surjective quotient proves
`IsUnramifiedChi.genuine_sq_eq_one`, including the empty product case.

`GenuineCharacter.splitting_of_sq_eq_one` uses the topologically short exact
sequence with kernel map $i$ and projection $p$. For a base point $t$ and
a sign $z$, take any lift $y$ of $t$ and correct it by $i(z/\theta(y))$.
The ratio is a sign, and genuineness gives the corrected lift character
value $z$. The lemmas `exists_in_fibre` and `joint_injective` of
[`GenuineComparison`](../GenuineComparison.md) give existence and uniqueness
of this lift. Its dependence on $(t,z)$ is continuous by
`continuous_of_coordinates`, since its projection and character value are
the two continuous coordinates.

Consequently $y\mapsto(p(y),\theta(y))$ is a continuous group isomorphism
with continuous inverse, carrying $i(z)$ to $(1,z)$. The coordinates force
uniqueness. Restricting the inverse to $(t,1)$ gives the unique continuous
homomorphic section on which $\theta$ is trivial.

This is the point-cover splitting of Kaletha, *On L-embeddings and double
covers of tori over local fields*, Amer. J. Math. 148 (2026), Remarks
3.4.10 (p. 1247), 3.6.1(1) (p. 1249), 3.6.3(3) and 3.6.5 (p. 1250).
The shared uniformizer is taken in the pair field, which suffices even
when that field is ramified over $F$. Triviality on the section is the
normalization used for the internal roots in Fintzen–Kaletha,
*Supercuspidal representations and types via double covers and the
Fourier–Weil representation*, arXiv:2611.31396v1, proof of Theorem 4.7.1,
p. 66. The conclusion concerns the cover of rational points only.
