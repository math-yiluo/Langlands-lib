# CM Hecke characters with exact prescribed angular exponents

`ProductCMCharacter` constructs a unitary Hecke character for the orthogonal
plane using one finite sign. The two-element diagonal subgroup is motivated
by Arthur, *The Endoscopic Classification of Representations. Orthogonal and
Symplectic Groups*, §6.3, pp. 328–329
(`arthur-2013-endoscopic-classification`, SHA-256
`a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`).
The construction is a variant for arbitrary prescribed nonnegative
exponents, using the open subgroup of `ProductCMExtension`.

## Inputs and result

Let $E$ be a CM field whose roots of unity have order two as a group.
Write $c$ for conjugation and $r(x)=x/c(x)$. `Axis` specifies a finite
place $w$ fixed by conjugation and $b\in E^\times$ with $r(b)=-1$.
It requires the normalized order at $w$ to be odd on $b$ and even on
the $w$-coordinate of every conjugation-fixed idele. These order
conditions express the needed arithmetic at the chosen place.

For any $m_v\in\mathbb N$ indexed by the infinite places of $E$,
`globalize` produces a Hecke character satisfying `Realized`.
It is unitary, trivial on the ideles of the maximal real subfield,
inverted by conjugation, and unramified at every finite place of $E$.
Its infinity character `angular` is

$$
\prod_{v\mid\infty}(z_v/\overline{z_v})^{m_v}
$$

in the chosen complex coordinates. Its component at $w$ sends $x$ to
$a^{\operatorname{ord}_w(x)}$, where $a=(-1)^{\sum_v m_v}$. At every
other finite place fixed by conjugation the entire local character is
trivial. At split finite places only unramifiedness and the global
conjugation relation are prescribed.

## Proof

Multiply `angular` on the infinity projection by the order character at
$w$ to obtain `prescription` on ideles. The infinity factor is the product
of powers of the coordinates of $r(x)$ by `angular_ratio`. It is one on
fixed ideles and equals $a$ on $b$. The order hypotheses and $a^2=1$
give exactly the same two values for the finite factor. Thus the product
is trivial on fixed ideles and on $b$, so `CM.extend` applies.

On integral ideles the order character is trivial on account of
`unramified_orderCharacter`. The infinity factors have absolute value one.
The unitarity and unramifiedness results of `CM.Agrees` now apply, as do
its restriction results for the real subfield, the infinite part and
the finite places fixed by conjugation. Evaluating each single-place
inclusion gives the asserted local formulas.

The construction leaves the choice of CM field and `Axis` as hypotheses.
It does not identify the automorphic induction or prove the local transfer
from a quadratic field to the two standard coordinates over the base.
