# The stable Lie parameter and the rational diagram locus

`DiagramMatchingParameterStatement` states the geometric step in the
parametrization of Waldspurger, *À propos du lemme fondamental pondéré
tordu*, §5.4 p. 152. It combines the matching equation of §§2.5–2.6
pp. 124–125, the compact decomposition of §5.1 p. 147 and the inverse
isogeny of §5.3 p. 151. It does not prove this step.

The rational integral origin $o=x\delta$ identifies the geometric twisted
space with its acting group by $r\mapsto ro$. `DiagramOrigin.galois`
transports the Galois action through this bijection. Both translations
are equivariant, since the adjoint action of $o$ is defined over $F$.
The statement identifies the fixed set both with the rational coset
through $o$ and with the central cocycle equation in the $\delta$ chart.
Indeed the coordinate relative to $o$ of $a\delta$ is $ax^{-1}$, and
$\sigma(x)x^{-1}$ is central.

Suppose the compact decomposition `DiagramJordan` and an unramified
diagram at its torsion part are given. The hypotheses include the original
group bound, the invariant pinning and fixed regular direction, torality
and twisted rationality of $\gamma$, the aligned pinned groups and their
comparison differential, and quasi-splitness of the barred simply connected
group. `DiagramUnramifiedAlignment.Regular` requires the centralizer root
formula at $\epsilon$ and avoidance of the twisted root hyperplanes for
every torus coordinate representing $\gamma$. The statement also requires
commutative geometric centralizers on the twisted side of the matching
equation. These tests are explicit hypotheses.

The resulting `DiagramMatchingParameter` includes the compact exponential
product, the unique parameter $q$ of its rational logarithm and the
`Descent` property. In particular the barred stable class has rational
members and the inverse differential gives a geometric Lie vector $Z_0$
whose orbit under $N=M_\eta(\bar F)$ is Galois stable. The product
$\delta_0=\exp(Z_0)\eta$ has centralizer in $I_\eta$. Its geometric torus
part is $\operatorname{Stab}(Z_0)\cap N$, identified with the image of the
neutral fixed torus. Finally

$$
 \operatorname{diagramLocus}(\gamma)=
 \{d\mid \sigma d=d\text{ for all }\sigma,\quad
               d=r^{-1}\delta_0r\text{ for some }r\in M(\bar F)\}.
$$

Here $\eta$ and $o$ are rational. The equality allows an empty set of
rational matches. It does not assert the rationality of $\delta_0$.

For the derivation, `DiagramCompactTorusStatement` and
`DiagramExponentialProductStatement` give simultaneous coordinates.
The two root tests and the character identity give `RegularProduct`, so
`DiagramUnramifiedParameterStatement` supplies the parameter and the
stable orbit. The graph in `DiagramGeometricExpStatement` identifies the
translated point. `DiagramTorusComponentsStatement` computes its stabilizer.
`DiagramGeometricClassStatement` identifies the geometric matches, and
`DiagramRemovalStatement` and `DiagramExistenceStatement` give the two
directions of the rational diagram criterion on this class.
