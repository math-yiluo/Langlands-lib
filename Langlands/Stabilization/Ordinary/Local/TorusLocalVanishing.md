# Vanishing of a local function on a torus

`TorusLocalVanishingStatement` is a version of the three-place argument
in Arthur, *A stable trace formula III*, §8, Lemma 8.1, pp. 118–124.
It states a sufficient condition on local functions, using the matching
of places motivated by Lemma 7.2(iv), p. 98. It assumes the sum identity
and inversion relation of (8.2)–(8.3). The construction of the global
data and the verification of these relations for trace formula terms
are separate questions.

Let $T/F$ be a torus over a number field split by a finite Galois
extension $E/F$. Write $\Gamma=\operatorname{Gal}(E/F)$ and
$D=X_*(T_E)$. Fix a common $\Gamma$-module $M$. A `FullPlace M` is a
finite place $v_H$ of $F$ with a unique place $w_H$ above it and a
choice of equivariant coordinates on $E_{w_H}^{\times}$ using $M$.
The statement provides identifications
$$
t_H:(M\otimes D)^\Gamma\simeq T(F_{v_H})
$$
whose extensions to $E_{w_H}$ agree with cocharacter evaluation in
the chosen coordinates. Lean uses additive notation on both sides
of this identification.

Take $P,Q,U$ with distinct upper places, with `P.Matches Q` and
`P.Matches U` expressing compatibility of the local fields, Galois
actions and multiplicative coordinates. Let $V$ be a finite set of
finite places of $F$ containing their lower places. Let $W$ be a finite
set of places above $V$ omitting $w_P,w_Q,w_U$. Choose finitely many
nonzero characters $\chi_i$ of $T_E$. A point is regular when each
$\chi_i$ has value different from $1$ after extension to the splitting
field or the specified completion of it.

Suppose $e:T(F_{v_P})\to\mathbb C$ is continuous on the regular locus
for the affine point topology and satisfies $e(x)+e(x^{-1})=0$ there.
Let $f_j$ be finitely many functions on $T(F)$, each given on regular
rational points by restriction from a local function at an infinite
place or a place under $W$, continuous on its local regular locus
(`IsRetainedTerm`). Write $y_H$ for the image of $y$ at $v_H$. Assume
$$
e(y_P)+e(t_Pt_Q^{-1}y_Q)+e(t_Pt_U^{-1}y_U)+\sum_j f_j(y)=0
$$
for every regular $y\in T(F)$ satisfying the following boundedness
condition. At each finite place of $E$ over a place outside $V$ that
does not split completely in $E$, **every** character of $T_E$ takes
$y$ to a unit of the local valuation ring.

Then $e$ vanishes on the regular locus of $T(F_{v_P})$. The character
family determines this locus. Applying the result to strong regularity
requires identifying the relevant characters for the given datum.
