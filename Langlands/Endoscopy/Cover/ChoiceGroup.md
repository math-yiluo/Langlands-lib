# Comparing a classical choice on the endoscopic group

`Langlands.Endoscopy.Cover.ChoiceGroupStatement` is a conditional, single-choice
version of the comparison in Kaletha, *Covers of reductive groups and functoriality*
(arXiv:2209.14357v2, §4.3, Proposition 4.5.1 and Remark 4.5.2, pp. 63–68).
It combines the torus calculation in `ChoicePositionStatement` with the
restriction and descent properties `HasGroupParameter` and `ComparesOnGroup`.
It uses the pinned factor without the discriminant term.

Work over a nonarchimedean local field of characteristic zero with the matrix
L-group and quasi-split transfer data for the inverse datum $D'$. Fix a
strongly regular point $\gamma_G$ and a classical choice $c$ for
$(\gamma_H,\gamma_G)$. The torus map in $c$ must be an isomorphism and the
image of the given torus point $s$ in $G$ must be $\gamma_G$ itself. The
complementary roots must be nontrivial at $s$, and the Weil characters
must be continuous on the indicated stabilizers. The normalized torus
correspondence has to agree with the classical pairing on this torus.
The statement assumes bounded cochain lifting for tori, the torus comparison
statement and its six general premises.

On the group side take a z-extension, a central label of square one with
parameter $u$, a double cover $C$, torus maps, and a genuine character
$\psi$ with that parameter. The input `ComparesOnGroup` specifies how the
given linear descent $T$ to the auxiliary extension $P$ acts for any torus
position satisfying `ComparesAtPosition`. The statement constructs such a
position for the given choice. It does not identify the central label with a
canonical endoscopic cocycle or assert independence of $c$.

The conclusion gives a maximal inclusion of the torus of $c$ into $H$
compatible with the original embedding and carrying $s$ to $\gamma_H$.
It gives the complementary root cover, its algebraic χ-character and pinning,
Tits labels, and two torus L-maps. Write $\Delta$ for `pinnedWithoutIV` at $c$.
For every scalar $\varepsilon$ it gives an anti-genuine function $f$ on $C$
supported over $\gamma_H$. `RealizesGroupPrime` records its construction
using the cartesian lift $a$, a character-preserving identification $e$
with the root cover and a relative character $I$ satisfying the section
ratio condition. On every pair $(v_R,v_X)$ of lifts of $s$ it requires

$$
f(a(v_X))=\varepsilon\,\mathrm{pin}(e(v_R))^{-1} I(v_R,v_X).
$$

For every lift $y$ of $\gamma_H$ in $C$ and every lift $z$ in $P$ one has

$$
f(y)\psi(y)=\varepsilon\Delta,\qquad
(Tf)(z)=\varepsilon\Delta\,\nu(z).
$$

The descended function vanishes off the indicated fibre. The scalar is
free, allowing a common normalization on both sides. These are identities
of functions with prescribed central transformation laws, with no smoothness
or transfer of orbital integrals asserted.
