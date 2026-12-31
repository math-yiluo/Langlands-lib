# The prime cover function from the root formula

This is a quasi-split comparison in the setting of Kaletha, *Covers of
reductive groups and functoriality*, arXiv:2209.14357v2, §§4.3 and 4.5,
(4.3.3)–(4.3.4) and the proof of Proposition 4.5.1. Work over a
nonarchimedean local field of characteristic zero with its algebraic
closure. Fix the Weil transfer data for the inverse datum and a strongly
regular ambient point $\delta$. Choose admissible data $c$ for
$(\gamma,\delta)$ with an isomorphism of tori and continuous Weil
characters on the indicated stabilizers. The image point $t$ of $c$ in
its torus need only map to a stable conjugate of $\delta$.

Use a normalized family of torus correspondences with bounded cochain
lifting, agreeing with the ordinary pairing on this torus. Supply an
endoscopic double extension $C$, a two-torsion label with a parameter,
torus lifts and a genuine character $\psi$ satisfying `HasGroupParameter`.
The assertion applies whenever these data are given. It does not require
a comparison identity, an auxiliary extension or a descent map.

`StableComparisonStatement` gives a maximal inclusion of the common torus
in the endoscopic group carrying $t$ to $\gamma$. It constructs the
signed root extension for the difference of root sets, its $\chi$-data
character and the pinning function $P$ at $t$. It gives both Tits labels,
a parameter for their quotient, and torus L-maps into the matrix group
with common dual torus. The endoscopic source includes the restricted
cover label.

For these data consider `RealizesGroupPrime` with the pinning function
$$
  P_\delta=\Delta_{III_1}(\delta,t,c.sT^{-1})\,P.
$$
The character `c.sT` is for the inverse datum. The extra factor thus uses
the original dual element. The predicate requires a character-preserving
identification of the root extension, a relative character evaluated by
the section ratios, and the formula at every root lift.

For every scalar $\varepsilon$ this predicate holds for a function $f$
**if and only if** $f$ is zero away from the fibre of $\gamma$ and there
has value
$$
  f(y)=\varepsilon\,\mathrm{classicalPrime}(\gamma,\delta)/\psi(y).
$$
In particular the values agree for all such choices and realizations
with the same splitting data and $\psi$. This computes the cover side of
the comparison in splitting coordinates. Relating a given endoscopic
subgroup to these parameters and specifying the auxiliary twist for a
z-pair are separate constructions.
