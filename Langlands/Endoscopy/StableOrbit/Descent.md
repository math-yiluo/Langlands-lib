# Descent pairs in a geometric orbit

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS **111** (2010), §1.5.2, printed pp. 14–15, allows the underlying torsor of a regular semisimple point to vary. `Langlands.Endoscopy.StableOrbit.DescentStatement` is the group action calculation in a trivialization over the splitting field. The file states this classification for cocycles. The identification with geometric torsors and the regular semisimple fibre requires separate descent and orbit results.

Use the compatible actions and locally constant orbit maps of `Langlands.Endoscopy.StableOrbit`, with $x\in X^\Gamma$ and $I=\operatorname{Stab}_G(x)$. A `DescentPair` consists of a locally constant cocycle $a$ in $G$ and a point $y\in Gx$ satisfying
$$a_\sigma\,\sigma(y)=y.$$
`descentSetoid` identifies pairs under simultaneous changes by $b\in G$,
$$ (a_\sigma,y)\longmapsto(b^{-1}a_\sigma\sigma(b),b^{-1}y). $$
`forgetPoint` takes a class of pairs to its locally constant ambient cohomology class.

The statement asks for a bijection of `DescentClasses G x` with `LocallyConstantH1 Γ (isotropy G x)`. For every $g$ such that $y=gx$, the stabilizer class must have the locally constant representative
$$z_\sigma=g^{-1}a_\sigma\sigma(g).$$
Indeed, changing by $g$ moves the point to $x$, so the new cocycle fixes $x$. Further changes preserving $x$ are exactly changes by $I$. This explains why all stabilizer classes enter. The statement requires that the image under the inclusion of $I$ into $G$ agree with `forgetPoint` and that the trivial cocycle give the transporter class of §1.5.1.
