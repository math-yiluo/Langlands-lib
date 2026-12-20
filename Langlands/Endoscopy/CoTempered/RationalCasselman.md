# Nonnegative twist parameters from rational temperedness

`Langlands.Endoscopy.CoTempered.RationalCasselmanStatement` gives the part of
Casselman's criterion used for a supercuspidal factor of a normalized Jacquet
module in the proof of Lemma 7.2.3.

## Statement

Let $F$ be a nonarchimedean local field and let $E/F$ be a finite extension
with its module topology. The local field data $T$ used to normalize the
absolute value on $E$ must have this same topology. Let $G$ be a Hausdorff,
locally compact, totally disconnected topological group, with classical
parabolic system $C$ over $E$ and $D$ a `C.RationalRealization F`. The fields
and group lie in a common universe. The representation space can lie in an
independent universe.

For a smooth complex representation $\sigma$ of $G$, suppose that its pullback
`D.rep σ` along the topological group isomorphism from the rational points of
the connected reductive chart satisfies `IsNormalizedExponentTempered`.
Then `C.CasselmanNonnegative T σ` holds. Explicitly, suppose that for one of
the maximal proper parabolics in $C$ with Levi coordinates
$\mathrm{GL}_k(E)\times H$, an irreducible tensor
$$
 (\rho_0\otimes |\det|_E^s)\boxtimes\tau
$$
occurs as a subquotient of the normalized Jacquet module of $\sigma$, with
$\rho_0$ irreducible, unitarizable and supercuspidal. Then $s\geq 0$.
`OccursTwist` allows a linear isomorphism realizing the twist. Its auxiliary
predicate on $\rho_0$ is identically true here. This is the `casselman` field
of `FirstWitnessRealization` at the representation `rep := σ`.

The realization identifies the parabolic, Levi and radical with actual point
images. A cocharacter $c$ of the full Levi split component gives the scalar
$(x I_k,1)$ for $x\in F^\times$, with the specified radical as its dynamic
unipotent subgroup. This fixes which sign of the scalar direction contracts
the radical. There is no dimension-one hypothesis on the split component and
no condition here forcing the residual group to have anisotropic center.

## Relation to the source

The reference is AGIKMS, *Local intertwining relations and co-tempered
A-packets of classical groups*, arXiv:2410.13504v3, §1.1 p. 16, Lemma 7.2.3
p. 125 and Appendix C pp. 164–167, especially Theorem C.1.3 p. 167
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The local setting here corresponds to the nonarchimedean case of the paper's
characteristic-zero convention. In the paper $E=F$ or $E/F$ is quadratic.
Appendix C treats quasi-split odd special orthogonal, symplectic, even
orthogonal and unitary groups under the packet hypothesis C.0.1.

For irreducible tempered representations, Theorem C.1.3 tests the real
exponent of the general linear central character on constituents of the
proper terms of $\mu^*$. For the twist above that exponent in the paper's
$|\cdot|_E$ convention is $ks$. Its restriction to $F^\times$ in the
$|\cdot|_F$ convention has exponent $[E:F]ks$. Both multipliers of $s$ are
positive. In Lemma 7.2.3 the sign on the tempered representation rules out a
negative reflected twist.

This formulation derives the one implication directly from the rational
normalized exponent condition, which includes admissibility and the
nonnegative root cone condition. It requires neither packet data nor
irreducibility of $\sigma$, and allows arbitrary finite degree and local
characteristic. Its scope is limited to systems equipped with the indicated
connected realization. Constructing such realizations for particular families
and passing from connected rational points to the disconnected even
orthogonal group are separate issues. The converse criterion and the strict
discrete-series bound are outside the statement.
