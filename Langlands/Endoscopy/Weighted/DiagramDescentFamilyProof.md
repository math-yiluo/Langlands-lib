# Descent from the diagrams of the centralizers

`Langlands.Endoscopy.Weighted.diagramDescentFamily` proves
[`DiagramDescentFamilyStatement`](DiagramDescentFamily.md). The two parts
have different quantifiers. First we construct a family of cocharacter
identifications. Then we prove descent for **every** family realizing the
torus transports and every choice of rational orbit representatives in the
resulting stable toral classes.

## Transport at each twist

Write $G=M(K)$, $N=h(D(K))$, $O=N\cdot Z_0$ and $H_y=$ `(n y).group`.
The lemma `diagramDescentFamily_of` takes the torus conjugacy and transport
statements as inputs. The final theorem supplies their proofs
[`diagramTorusConjugacy`](DiagramTorusConjugacyProof.md) and
[`diagramDescentTransport`](DiagramDescentTransportProof.md).

For each $y$, the closed embeddings $h$ and $f_y$ satisfy
$f_y(H_y(K))=t(y)Nt(y)^{-1}$. Apply the second conclusion of torus
conjugacy to the given maximal torus $k$ of $D_K$. This gives an integral
cocharacter isomorphism $e_y$ satisfying `IsDiagramTorusTransport` for
$i=h_K\circ k$. Choosing one such isomorphism for each $y$ proves the
existence assertion.

Now fix an arbitrary family $e$ of transports and sets $S_y$ representing
the $H_y(F)$-orbits in the stable toral classes $W_y$ at the coordinates
transported by $e_y$. Put $j=$ `GaloisPoint.extend F K M`,
$\Phi_y=$ `leviLieTransport K (f y)` and $N_y=$ `rationalConjugate j N (t y)`.
Applying diagram descent transport to the given toral image $Z_0$ gives
$$
  \Phi_y: W_y \xrightarrow{\sim} (t(y)\cdot O)^\Gamma,
  \qquad N_y=j(f_y(H_y(F))).
$$
The target of the bijection is `transportedClass Γ O (t y)`.
The same application gives the three properties collected in `hrep`.
The image $T_y=\Phi_y(S_y)$ lies in this target, meets every $N_y$-orbit
there and contains at most one point of each orbit. These properties also
hold when $W_y$ and the target are empty.

## Descent on the geometric class

The helper `range_extend_eq_fixedGroup` identifies $j(M(F))$ with
$G^\Gamma$ for $\Gamma=\operatorname{Aut}(K/F)$. The total space of $M$ is
affine by `isAffine_of_isAffineHom`. In characteristic zero the algebraic
closure is Galois by `IsAlgClosure.isGalois`. Thus
[`GaloisPoint.mem_range_extend_iff_algebraic`](../../GroupScheme/AlgebraicGaloisPointDescent.md)
applies pointwise, since `fixedGroup` uses the same coefficient action.

Apply [`descentStableClassStatement_holds`](DescentStableClassProof.md)
with ambient subgroup $\top$ of $G$ and representative sets $T_y$. The
whole group is Galois-stable and contains $I$. Intersecting the centralizer
of $\exp(Z_0)\eta_0$ with $\top$ preserves its inclusion in $I$ by
`inf_le_left`. The instance `GeometricLie.compatible` supplies
$\sigma\cdot(a\cdot Z)=(\sigma\cdot a)\cdot(\sigma\cdot Z)$.
The twisted space, subgroup, twist representative, exponential and orbit
hypotheses pass directly to the theorem, with `hrep` providing its last
three premises.

This characterizes the rational locus using all $u\in Y_\eta$ and
$Z\in(u\cdot O)^\Gamma$. For the chosen twists the family consists of
$$
   \phi(y,Z)=\exp(Z)\,t(y)\eta_0t(y)^{-1},\qquad Z\in T_y.
$$
Inside $N_y$ the centralizer of this point equals the stabilizer of $Z$.
Rewriting `(⊤.comap j).map j` as `j.range` with `Subgroup.comap_top` and
`MonoidHom.range_eq_map` gives the required ambient group in `DescentFamily`
and in the coverage assertion. Every member lies in the locus and every
point of the locus is $M(F)$-conjugate to a member. For a fixed twist $y$,
$N_y$-conjugate members have the same index. Distinct members may still
be $M(F)$-conjugate.

## Relation to Waldspurger

In J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*,
§§5.3–5.4, pp. 151–152 (`waldspurger-2009-twisted-weighted-fl`, SHA-256
`dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`),
$\Xi[y]$ represents rational orbits in the $\mathrm{sc}$ Lie algebra.
The vector in the exponential is $\bar\psi[y]^{-1}(X_Z^*+X)$ for
$X\in\Xi[y]$. The theorem works with the full Lie vector in the exponential.
It assumes the diagrams, toral data and representatives, leaving the
construction of the central shift and the endoscopic matching of classes
to the application.
