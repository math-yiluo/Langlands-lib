# Standard base change for the quasi-split real unitary group

The names below are in `Langlands.Endoscopy.Real.Unitary`. The datum is the
single unitary group of positive rank $N$ in the standard case of AGIKMS,
Appendix E.3, p. 199. Simplicity refers to this datum. The restricted
parameter can have many constituents. No variation of embedding as in E.4.1
is involved.

## Real points and Weil actions

Use $\Phi=\Phi_N$ with antidiagonal entries $1,-1,\ldots$ from the top.
`twistGL` is `glTwist` for complex conjugation, so
$\theta(g)=\Phi\,{}^t\bar g^{-1}\Phi^{-1}$ on $GL_N(\mathbb C)$.
`groupU` is the subgroup of fixed points. This realizes the quasi-split
form since its equation is $g^*\Phi^{-1}g=\Phi^{-1}$. For even $N$, multiply
the form by $i$ to make it Hermitian. For odd $N$, choose its overall sign
so the middle entry is positive. In each reversed pair the two off-diagonal
entries are conjugate units of modulus one. A diagonal change of phases
makes both one, giving a hyperbolic plane. This explains the relation with
the unsigned antidiagonal model on p. 5 of Mok. The identification of
signatures here is explanatory. Lean uses the fixed subgroup directly.

`H` is the image of $W_{\mathbb C}=\mathbb C^\times$ in the actual
`Weil.Archimedean.RealWeil`. `mem_H` identifies it with the even component,
so `jLift` has index two by the parity multiplication law. For `inc` into
this subgroup, `j_action` and `j_square` check
$j^{-1}zj=\bar z$ and $j^2=-1$. The dual action in `UL` is trivial on
this subgroup and given on $j$ by
$\alpha(g)=\Phi\,{}^tg^{-1}\Phi^{-1}$, with no field conjugation.
`ResL` has two dual factors, exchanged on the other component.

## The standard choice

Take $\kappa=+1$ and $\chi_\kappa=1$, in particular
$\chi_\kappa(j^2)=+1$. The graph $g\mapsto(g,\alpha(g))$ is equivariant
by involutivity. `std` conjugates this homomorphism by $(1,\Phi^{-1})$
in the target. `std_injective` recovers both coordinates from the graph.
The resulting formulas `std_complex` and `std_j` are Mok (2.1.9) on the
generators, in the indicated order of the factors,

$$
(g,z)\longmapsto ((g,{}^tg^{-1}),z),\qquad
(g,j)\longmapsto ((g\Phi,{}^tg^{-1}\Phi^{-1}),j).
$$

`std_restriction` therefore identifies the first dual projection over
$W_{\mathbb C}$ with `restriction` of the section, with no character twist.
For this representation $r$, write $C$ for the dual coordinate at $j$.
`std_parity` specializes `Section.relations` and `UnitaryExtension.gram`
using the two identities for $j$. With $A=\Phi C^{-1}$ it proves

$$
 C\alpha(C)=r(-1),\qquad {}^tr(\bar z) A r(z)=A,\qquad
 {}^t A=(-1)^{N-1} A r(-1).
$$

Thus the parity in Mok (2.2.6) is $(-1)^{N-1}\kappa=(-1)^{N-1}$.
The algebraic homomorphisms here are given on representatives. Continuity
is imposed on parameters. No bijectivity on classes is needed.

## Discrete series input

`Discrete` uses a section with continuous dual coordinate having compact
image closure, semisimple restriction, and finite centralizer in the dual
$GL_N$. The Weil-fixed dual centre is $\{\pm I\}$, so quotienting by it
would give the same finiteness condition. There is no Arthur factor in this
input. `Discrete.image` constructs an archimedean `LRep` from the restriction.
Continuity follows by composition and the Deligne variable is trivial.
`Discrete.tempered` uses closedness and containment of image closures.

`DiscreteRestrictionStatement` is a **statement** for realizing the image
by normalized principal series. `HasWeights` asks for a simultaneous basis
in which the characters are $(z/|z|)^{m_i}$ for strictly decreasing integers
$m_i\equiv N-1\pmod 2$. Here is the mathematical derivation motivating the
statement. A bounded semisimple representation of the abelian subgroup
decomposes into unitary characters. The bilinear form pairs a character
with its conjugate dual. Two different paired characters allow reciprocal
scalar rescalings, giving an infinite centralizer. A self-paired character
is trivial on the positive reals and hence angular. Its multiplicity space
has a nondegenerate symmetric or alternating form by the transpose equation.
In dimension greater than one its isometry group is infinite. These
centralizer tests use that a matrix commuting with the restriction commutes
also with the lift exactly when it preserves $A$, by $gC=C\alpha(g)$.
On each remaining line the transpose equation gives
$(-1)^{m_i}=(-1)^{N-1}$. This is the regular elliptic description in the
coordinates $\mu_i=-\nu_i=m_i/2$ of Clozel, with the central radial part
also zero for the unitary group. The decomposition and regularity argument
are left for a proof of the statement. See [UnitaryLine](UnitaryLine.md)
for a checked family of sections.

## Sources

* `mok-1206-0882-v5`, pp. 5–9, (1.0.1)–(1.0.2), (2.1.1)–(2.1.9), pp. 10–13, especially (2.2.6) and Lemma 2.2.1, and p. 15 on centralizers. SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.
* `clozel-1982-changement-base-temperees-reels`, Ch. 1 §3, pp. 50–51 and Ch. 7, pp. 104–105. SHA-256 `6d138d17889eb39fd8f5fbdd37f08d6dd58c8cfd36780711a68b37de613810f4`.
* `agikms-2410-13504-v3-pdf`, Appendix E.2–E.3, pp. 197 and 199. SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
