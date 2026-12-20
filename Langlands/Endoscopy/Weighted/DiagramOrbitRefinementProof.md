# Refining the rational orbits in the shifted diagram class

`Langlands.Endoscopy.Weighted.diagramOrbitRefinement` proves
[`DiagramOrbitRefinementStatement`](DiagramOrbitRefinement.md). Write
$P$ for the preimage of the Levi $R$ in the simply connected cover of the
ambient derived group, $f:P\to R$ for the given map and $\pi=f(F)$.
Let $U$ be the nonempty barred class and $C$ the inner class `I.classOf U`.
Write $V$ for the rational locus of the shifted toral class in $\mathfrak r(F)$.

## The action and the inverse shift

For the given transport $Z$, [`diagramLeviShift`](DiagramLeviShiftProof.md)
gives regularity of the shifted toral point and a bijection
$$
 s : C \longrightarrow V, \qquad s(Y)=df(Y)+Z.
$$
If $P$ is quasi-split, [`diagramInnerClass`](DiagramInnerClassProof.md)
gives a point of $C$, whose shift lies in $V$. For every $x\in V$ the
shift theorem identifies $V$ with the rational vectors geometrically
conjugate to $x$. In particular $V$ is invariant under $R(F)$, since
[`GeometricLie.extend_smul`](GeometricLieProof.md) gives a geometric
conjugator from $x$ to $r\cdot x$ by extending $r$ to $K$.

The shift theorem supplies a homomorphism from the affine points of $R$
over $F$ to the linear endomorphisms of $\mathfrak p(F)$. Composing it
with `AffineWeil.sectionsCoeffEquiv` gives the action $\rho$ of $R(F)$
for which $s$ is equivariant. The differential is injective by
[`diagramLeviCover`](DiagramLeviCoverProof.md), so $s$ is injective on
all of $\mathfrak p(F)$. For $t\in P(F)$, `adjoint_central` fixes $Z$
under rational conjugation and [`GeometricLie.target_smul`](GeometricLie.md)
intertwines the adjoint actions via $df$. Consequently
$$
 s(\rho(\pi(t))Y) = \operatorname{Ad}(\pi(t))(df(Y)+Z)
 = df(\operatorname{Ad}(t)Y)+Z = s(\operatorname{Ad}(t)Y).
$$
Injectivity gives the required restriction of $\rho$.

`equivariant_inverse` uses `Function.extend` to put $\mathrm{pr}(s(Y))=Y$
and to set $\mathrm{pr}$ equal to zero outside the full image of $s$.
On the image, equivariance follows from that of $s$. If $r\cdot x=s(Y)$,
then $x=s(\rho(r^{-1})Y)$, so the complement is invariant too. Linearity
of $\rho(r)$ makes zero a fixed point. Since $V=s(C)$, the left inverse
is injective on $V$ and $\mathrm{pr}(V)=C$. This construction also works
when $V$ is empty.

## Two successive choices of representatives

Fix any $x\in V$. By [`regularToralStabilizer`](RegularToralStabilizerProof.md)
its full Lie-element centralizer is represented by a maximal torus.
Thus [`regularLieRepresentatives`](RegularLieRepresentativesProof.md)
gives the finite family $X_i=$ `lieClassPoint K n.group x i` meeting
every $R(F)$-orbit in $V$ exactly once.

Put $H=\pi(P(F))$. By [`leviCoverIndex`](LeviCoverIndexProof.md), the
rational points of the scheme centre fix every Lie vector. Together
with $H$ they generate a subgroup of finite index in $R(F)$.
Here `rationalCoeffEquiv` and `sectionsCoeffEquiv` use the same map on
rational points. Applying [`simplyConnectedOrbits`](SimplyConnectedOrbitsProof.md)
with this centre and $\mathrm{pr}$ gives a finite family indexed by pairs
$(i,c)$ with $c$ an $H$-orbit in $R(F)\cdot X_i$. For fixed $i$ the
transporters $a_{i,c}$ are distinct. The points
$$
 \rho(a_{i,c}^{-1})\,\mathrm{pr}(X_i)
$$
represent the $H$-orbits on $C$. By the restriction of $\rho$, any
$P(F)$-conjugator acts by its image in $H$, and any element of $H$ has a
preimage in $P(F)$. The lemma `representatives_of_range` uses these two
implications to transfer coverage and separation to the adjoint action
of $P(F)$.

This is the choice of representatives in J.-L. Waldspurger, *À propos du
lemme fondamental pondéré tordu* (`waldspurger-2009-twisted-weighted-fl`,
SHA-256 `dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`),
§4.4, p. 144 and §5.4 (3), (5)–(6), pp. 153–154. The inverse on the
left follows §4.4 and the integral in (5). The prose after (5) reverses
the conjugation. The theorem concerns the orbit families only. The
comparison with a larger Levi in (4) and the transfer-factor identity
are separate assertions.
