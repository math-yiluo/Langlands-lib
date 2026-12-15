# Normalizing the extension on the smooth Whittaker line

Let $G$ be a real Lie group and let a finite discrete group $A$ act on
$G$ by smooth automorphisms preserving a subgroup $N$ and a complex
character $\chi$ of $N$. Suppose $\pi$ is an irreducible unitary Hilbert
representation of $G$. For each $a\in A$ assume that a unitary equivalence
implementing the automorphism exists. No compatibility between these
individual equivalences is assumed. Let $\ell$ span the one-dimensional
space of continuous $(N,\chi)$-Whittaker functionals on the smooth vectors,
with continuity in the derivative seminorms of `Archimedean.SmoothVectors`.

`WhittakerNormalizedExtensionStatement` asserts the existence of a jointly
continuous unitary action $W$ of $G\rtimes A$ on the given Hilbert space,
restricting to $\pi$, with every component operator $W(1,a)$ fixing the
Whittaker functionals by precomposition. For any bounded-operator action
$P$ extending $\pi$ and any character $\varepsilon$ of $A$, it gives the
equivalence
$$
 \ell(P(1,a)v)=\varepsilon(a)\ell(v)\quad\text{for all }a,v
 \quad\Longleftrightarrow\quad
 P(g,a)=\varepsilon(a) W(g,a)\quad\text{for all }g,a.
$$
The left side, `ActsOnWhittakerLine`, includes that every smooth vector $v$
is taken to a smooth vector. The right side is equality on the entire
Hilbert space. In particular $\varepsilon=1$ gives uniqueness for a single
nonzero functional.

This is the extension construction preceding Theorem 4.6.3 in Kaletha–Mezo
(arXiv:2605.06922v1), §4.6, pp. 28–29, under explicit stability and
multiplicity one assumptions. Smooth transport makes the functional line
available for rescaling the individual equivalences. Schur's lemma then
forces the group law and finiteness of $A$ gives unitarity of the normalized
operators. In the application of Lemma 5.2.5, checking the sign on this line
would identify the twist relating the Duflo and Whittaker extensions. The
sign on the Duflo representation remains a separate input.
