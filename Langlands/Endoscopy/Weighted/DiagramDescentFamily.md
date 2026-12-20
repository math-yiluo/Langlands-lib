# The descent family of the matching locus, built from centralizer diagrams

`Langlands.Endoscopy.Weighted.DiagramDescentFamilyStatement` states the
parametrization of the rational classes of the matching locus in W4 §5.4,
p. 152 (Waldspurger, *À propos du lemme fondamental pondéré tordu*) on the
geometric points of an actual group scheme, with the representatives $\Xi[y]$
taken from the diagrams at the centralizers $M_{y\eta y^{-1}}$ (§§5.2–5.3).
It combines three statements of the Library:

- `DescentStableClassStatement`
  (`Langlands.Endoscopy.Weighted.DescentStableClass`): the abstract form of
  the lemma of [9] §3.8 for the rational points of the geometric class of
  $\exp(Z_0)\eta$, for a group with an action of a Galois group;
- `DiagramTorusConjugacyStatement`
  (`Langlands.Endoscopy.Weighted.DiagramTorusConjugacy`): if conjugation by
  $y$ carries the geometric points of a closed connected reductive subgroup
  $D$ onto those of a closed subgroup carrying a diagram `n`, then a maximal
  torus of $D$ coming from a diagram `g` is related to `n` by a torus
  transport (`IsDiagramTorusTransport`) for some identification `e` of the
  cocharacter lattices;
- `DiagramDescentTransportStatement`
  (`Langlands.Endoscopy.Weighted.DiagramDescentTransport`): for such a torus
  transport, the differential of the inclusion of the centralizer carries the
  stable toral class of `n` bijectively onto `transportedClass (N · Z₀) y`,
  and carries representatives of its rational classes to representatives of
  the classes of `rationalConjugate j N y`.

The file states the result and does not prove it.

## Setting

$F$ is a field of characteristic zero and $K$ an algebraic closure of $F$
(`IsAlgClosure F K`); $\Gamma=$ `K ≃ₐ[F] K`. $M$ is an affine group scheme of
finite type over $F$ (`IsAffineHom M.X.hom`, `LocallyOfFiniteType M.X.hom`),
the Levi of W4. $G=M(K)$ is the group `GeometricLie.Points K M`, with the
Galois action `GaloisPoint.coefficientAction`; its Lie algebra
$\mathfrak g=$ `Additive (lieKernel M K)` carries the adjoint action of $G$
and the Galois action (scoped instances of `GeometricLie`). The rational
points enter through $j=$ `GaloisPoint.extend F K M`.

- `B : TwistedSpace G X` is a twisted space over $M(K)$, with an action of
  $\Gamma$ on `X`, and `η₀ : X` is the base point $\eta$ of W4.
- `h : D ⟶ M` is a closed subgroup; $N$ is the image of $D(K)$ in $M(K)$
  (`(D.affinePointsTarget h (CommAlgCat.of F K)).range`). In the
  application, $D=M_\eta$.
- `I` and `C` are subgroups of $M(K)$. In the application, $I=I_\eta=Z_M^\theta
  M_\eta$ and $C=Z_M^\theta$.
- `t : Y → G` represents $M(F)\backslash Y_\eta/I_\eta$
  (`TwistRepresentatives Γ ⊤ I t`).
- `exp : 𝔤 → G` is an exponential on a domain `V`.
- `g : DiagramPinned F K` is a diagram vertex with a maximal torus
  `k : g.pin.toSplitPinning.torus.toGrp ⟶ baseChanged F K D` of $D_K$ and
  toral coordinates `x : K ⊗[ℤ] g.datum.Y`; $i$ is `k` followed by $h_K$.
  `Z₀ ∈ 𝔤` lies in `diagramTorusImages g i (diagramToralPoint g.datum K x)`:
  it is the image in $\mathrm{Lie}(M)(K)$ of the toral tangent vector with
  character values given by $x$.
- For each `y : Y`, `n y : DiagramPinned F K` is a diagram vertex on the group
  scheme `(n y).group`, with a homomorphism `f y : (n y).group ⟶ M`. In the
  application, `(n y).group` is the connected centralizer $M_{y\eta y^{-1}}$
  and `f y` its inclusion.

## Hypotheses

1. The Galois action on `X` is compatible with both translations of `B`, and
   fixes `η₀`.
2. $D$ is connected reductive and `h` is a closed subgroup.
3. $N\le I$ and $N$ is normal in $I$; $I$ centralizes $\eta$; $I\le C\sqcup N$
   (the join), and $C$ acts trivially on $\mathfrak g$.
4. `t` represents $M(F)\backslash Y_\eta/I_\eta$, with $Y_\eta$ the set of
   $y\in M(K)$ with $\sigma(y)^{-1}y\in I$ for all $\sigma\in\Gamma$
   (`twistLocus Γ ⊤ I`).
5. `V` is stable under $M(K)$; on `V`, `exp` satisfies
   $\exp(\mathrm{Ad}(a)Z)=a\exp(Z)a^{-1}$ and
   $\sigma(\exp Z)=\exp(\sigma Z)$, and it is injective.
6. `k` is a maximal torus (`IsMaximalTorus k`), and $Z_0$ is as above.
7. $Z_0\in V$; the geometric class $N\cdot Z_0$ is $\Gamma$-stable (for every
   $\sigma$ there is $a\in N$ with $\sigma Z_0=a\cdot Z_0$); and
   $\exp(Z_0)\eta$ is strongly regular in the sense that its centralizer in
   $M(K)$ lies in $I$.
8. Each `f y` is a closed subgroup, and the image of `(n y).group(K)` in
   $M(K)$ is $t(y)\,N\,t(y)^{-1}$.

## Conclusion

The conclusion has two parts.

- There are isomorphisms `e y : g.datum.Y ≃ₗ[ℤ] (n y).datum.Y` such that
  `IsDiagramTorusTransport g (n y) i (f y) (e y) N (t y)` holds for every
  `y`.
- For every family `e` of such isomorphisms (not only the one of the first
  part; for instance one given by a shift datum), the following holds.

Let $W_y$ be the stable toral class
`stableToralClass (n y).pin (diagramToralPoint (n y).datum K ((e y) ⊗ K) x)`
of `n y` at the transported coordinates (possibly empty). For any sets
$S_y\subseteq W_y$ of representatives of the `(n y).group(F)`-classes in
$W_y$ (every element of $W_y$ is conjugate to one in $S_y$, and conjugate
elements of $S_y$ are equal), write $O=N\cdot Z_0$ (`lieOrbit N Z₀`),
$T_y$ for the image of $S_y$ under `leviLieTransport K (f y)`, the locus for
`rationalGeometricClass B Γ ⊤ (B.left (exp Z₀) η₀)` (the $\Gamma$-fixed points
of the $M(K)$-class of $\exp(Z_0)\eta$), and
$\phi(y,Z)=\exp(Z)\cdot t(y)\,\eta\,t(y)^{-1}$
(`descentPoint B exp η₀ (t y) Z`) for $Z\in T_y$. Then:

1. `leviLieTransport K (f y)` is a bijection from $W_y$ onto
   `transportedClass Γ O (t y)`;
2. `rationalConjugate j N (t y)`, the rational points of
   $t(y)\,N\,t(y)^{-1}$, is the image under $j$ of `f y` on
   `(n y).group(F)`;
3. a point $\delta$ lies in the locus exactly when
   $\delta=\exp(Z)\cdot y\eta y^{-1}$ for some $y\in Y_\eta$ and some
   $Z$ in `transportedClass Γ O y`;
4. the members $\phi(y,Z)$ form a `DescentFamily` for the rational points of
   $M$ (`j.range`), of $t(y)\,I\,t(y)^{-1}$ and of $t(y)\,N\,t(y)^{-1}$;
5. within the rational points of $t(y)\,N\,t(y)^{-1}$, the centralizer of
   $\phi(y,Z)$ is the stabilizer of $Z$;
6. every member lies in the locus;
7. every point of the locus is $M(F)$-conjugate to a member.

## Source

W4 §5.4, p. 152 writes the rational classes of the matching locus as the
family $\phi(y,X)=\exp(X)\,y\eta y^{-1}$, for $y$ in a set of representatives
of $M(F)\backslash Y_\eta/I_\eta$ and $X\in\Xi[y]$, a set of representatives
of the $M_{y\eta y^{-1}}(F)$-conjugacy classes in the rational points of
$y\cdot\mathcal O$, citing the lemma of [9] §3.8 (pp. 35–38); $\mathcal O$ is
the class given by the Lie parameter of the diagram of §§5.2–5.3
(pp. 147–151). Here $\Xi[y]$ is the image of a set of representatives of the
rational classes of the stable toral class of the diagram at
$M_{y\eta y^{-1}}$, and the identification of that class with the rational
points of $y\cdot\mathcal O$ is part of the conclusion.

The hypotheses on the representatives `t`, on the closed subgroups `f y`
(with geometric points $t(y)\,N\,t(y)^{-1}$) and on the diagrams are inputs:
the statement does not construct the centralizers $M_{y\eta y^{-1}}$, their
diagrams or the representatives of $M(F)\backslash Y_\eta/I_\eta$. The
$\Gamma$-stability of $N\cdot Z_0$ expresses that the geometric class of
$\exp(Z_0)\eta$ is defined over $F$.
