# A pinning value on a regular fibre

Use the torus identification $f:U\simeq T$ of `DifferenceCoverStatement`.
Let $S$ be the roots of $G$ outside $H$, and put $\delta=f(\gamma_H)$.
Suppose that $\alpha(\delta)\ne1$ for $\alpha\in S$, and fix χ-data for $G$.
Write $D$ for the cover datum associated with $S$.

For $a$-data and a unit $v\in\mathbb C^\times$, `D.HasRootPinning` specifies
a genuine function $P$ on the double cover, extended by zero off the fibre
of $\delta$. On each unsigned representative with tuple differences
$x_\alpha-x_{-\alpha}=a_\alpha$ for the **symmetric** roots of $S$ its value
must be $v^{-1}$. This description involves no χ-data.

`RootPinningStatement` asserts existence and uniqueness of $P$. For any
other $a$-data $b$ the same function satisfies the prescription for $(b,w)$
if and only if
$$
w=v\prod_{O\text{ symmetric in }S/\Gamma}\chi_{\alpha_O}(b_{\alpha_O}/a_{\alpha_O}).
$$
The product is `TransferFactor.aDataChangeFactor`. For the unique algebraic
χ-character $\theta$ on the cover and every lift $y$ of $\delta$, $P(y)$
is nonzero and
$$
P(y)^{-1}\theta(y)=v\,\Delta_{II}(a,\chi,\gamma_H).
$$
The premises `ComparisonRootsStatement`, `DifferenceCoverStatement` and
`VerticalCharacterStatement` supply the tuple comparison, the lift and
the character on the sign torsor.

This is a fibrewise calculation for Kaletha, *Covers of reductive groups
and functoriality*, §4.1 (4.1.3), Lemma 4.1.6 and the proof of Proposition
4.5.1, p. 66. It isolates the change law needed for the splitting value.
In the prime normalization the intended $v$ is the classical splitting
factor for the inverse datum, so $P$ uses its inverse as in (4.3.2)–(4.3.3).
Here $v$ is arbitrary and the statement does not assert a splitting
invariant formula or compare different stable conjugates.
