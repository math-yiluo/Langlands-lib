# The descent family along moved shift data

`Langlands.Endoscopy.Weighted.DiagramShiftDescentFamilyStatement` states the
parametrization of the rational classes of the matching locus in W4 §5.4,
pp. 152–153 (Waldspurger, *À propos du lemme fondamental pondéré tordu*) in
the case where every centralizer $M_{y\eta y^{-1}}$ is obtained from the
centralizer $M_\eta$ by a rational isomorphism induced by conjugation by
$y\,d$ with $d\in M_\eta(K)$. This is the situation of W4 p. 153, where $y$
is multiplied on the right by an element of $M_\eta$ so that the inner
torsor $\bar\psi[y]$ becomes defined over $F$; in the Library such a
corrected transporter and the rational isomorphism of centralizers are
provided for integral twists by `UnramifiedTwistComparisonStatement`
(`Langlands.Endoscopy.Weighted.UnramifiedTwistComparison`).

In this case the diagram on $M_\eta$ and its shift datum move to
$M_{y\eta y^{-1}}$ (`DiagramPinned.moved`), and the cocharacter
identification of the shift datum realizes the torus transport at every
$y$. The statement has the same setting, hypotheses and conclusion as the
descent family of the matching locus
(`Langlands.Endoscopy.Weighted.DiagramDescentFamily`), with the diagrams at
the centralizers taken to be the moved diagrams and the identification of
cocharacters taken to be that of the shift datum. Two Library statements
enter:

- `DiagramShiftTransportStatement`
  (`Langlands.Endoscopy.Weighted.DiagramShiftTransport`): a shift datum on a
  diagram `n` moves along a rational isomorphism `q : n.group ≅ H` to a shift
  datum on `n.moved q` with the same cocharacter identification, and if
  `q` is induced by conjugation by $y\,d$ ($d\in N$), the identification
  realizes the torus transport at $y$ and the geometric points of `H` are
  $y\,N\,y^{-1}$;
- `DiagramDescentFamilyStatement`
  (`Langlands.Endoscopy.Weighted.DiagramDescentFamily`): the descent family
  of the matching locus for any family of torus transports.

The file states the result and does not prove it.

## Setting

$F$ is a field of characteristic zero and $K$ an algebraic closure of $F$
(`IsAlgClosure F K`); $\Gamma=$ `K ≃ₐ[F] K`. $M$ is an affine group scheme of
finite type over $F$ (`IsAffineHom M.X.hom`, `LocallyOfFiniteType M.X.hom`),
the Levi of W4. $G=M(K)$ is the group `GeometricLie.Points K M`, with its
Galois action; its Lie algebra $\mathfrak g=$ `Additive (lieKernel M K)`
carries the adjoint action of $G$ and the Galois action (scoped instances of
`GeometricLie`). The rational points enter through
$j=$ `GaloisPoint.extend F K M`.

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
- `R : DiagramShiftData J n` is a shift datum on a diagram vertex
  `n : DiagramPinned F K`, relative to inner data `J` of diagram Lie data
  `L : DiagramLieData m a l b g`; `g` is the vertex of the toral parameter
  and `R.inner : g.datum.Y ≃ₗ[ℤ] n.datum.Y` is its cocharacter
  identification.
- `k : g.pin.toSplitPinning.torus.toGrp ⟶ baseChanged F K D` is a maximal
  torus of $D_K$, `x : K ⊗[ℤ] g.datum.Y` are toral coordinates, and $i$ is
  `k` followed by $h_K$. `Z₀ ∈ 𝔤` lies in
  `diagramTorusImages g i (diagramToralPoint g.datum K x)`: it is the image in
  $\mathrm{Lie}(M)(K)$ of the toral tangent vector with character values
  given by $x$.
- `u : n.group ⟶ M` is a homomorphism; in the application, `n.group` is the
  centralizer $M_\eta$ with its inclusion.
- For each `y : Y`, `H y` is an affine group scheme of finite type over $F$,
  `q y : n.group ≅ H y` an isomorphism, `w y : H y ⟶ M` a homomorphism,
  `c y : M ≅ M` an automorphism and `d y ∈ G`. In the application, `H y` is
  the centralizer $M_{y\eta y^{-1}}$ with its inclusion `w y`.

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
8. `u` is a closed subgroup whose image on $K$-points is $N$, and
   `R.inner` realizes the torus transport from `g` to `n` at the base point:
   `IsDiagramTorusTransport g n i u R.inner N 1`.
9. For every `y`: $d(y)\in N$; `q y ≫ w y = u ≫ c y`; and `c y` acts on
   $M(K)$ by conjugation by $t(y)\,d(y)$.

## Conclusion

1. For every `y`,
   `IsDiagramTorusTransport g (n.moved (q y)) i (w y) R.inner N (t y)`: the
   identification `R.inner` realizes the torus transport from `g` to the
   moved diagram at $t(y)$.
2. For every `y`, the image of `(H y)(K)` under `w y` is
   $t(y)\,N\,t(y)^{-1}$.
3. Let $W_y$ be the stable toral class
   `stableToralClass (n.moved (q y)).pin (diagramToralPoint (n.moved (q y)).datum K (R.inner ⊗ K) x)`
   of the moved diagram at the transported coordinates (possibly empty). For
   any sets $S_y\subseteq W_y$ of representatives of the `(H y)(F)`-classes in
   $W_y$ (every element of $W_y$ is conjugate to one in $S_y$, and conjugate
   elements of $S_y$ are equal), write $O=N\cdot Z_0$ (`lieOrbit N Z₀`), $T_y$
   for the image of $S_y$ under `leviLieTransport K (w y)`, the locus for
   `rationalGeometricClass B Γ ⊤ (B.left (exp Z₀) η₀)` (the $\Gamma$-fixed
   points of the $M(K)$-class of $\exp(Z_0)\eta$), and
   $\phi(y,Z)=\exp(Z)\cdot t(y)\,\eta\,t(y)^{-1}$
   (`descentPoint B exp η₀ (t y) Z`) for $Z\in T_y$. Then:
   1. `leviLieTransport K (w y)` is a bijection from $W_y$ onto
      `transportedClass Γ O (t y)`;
   2. `rationalConjugate j N (t y)`, the rational points of
      $t(y)\,N\,t(y)^{-1}$, is the image under $j$ of `w y` on `(H y)(F)`;
   3. a point $\delta$ lies in the locus exactly when
      $\delta=\exp(Z)\cdot y\eta y^{-1}$ for some $y\in Y_\eta$ and some $Z$ in
      `transportedClass Γ O y`;
   4. the members $\phi(y,Z)$ form a `DescentFamily` for the rational points
      of $M$ (`j.range`), of $t(y)\,I\,t(y)^{-1}$ and of
      $t(y)\,N\,t(y)^{-1}$;
   5. within the rational points of $t(y)\,N\,t(y)^{-1}$, the centralizer of
      $\phi(y,Z)$ is the stabilizer of $Z$;
   6. every member lies in the locus;
   7. every point of the locus is $M(F)$-conjugate to a member.

## Source

W4 §5.4, p. 152 writes the rational classes of the matching locus as the
family $\phi(y,X)=\exp(X)\,y\eta y^{-1}$, for $y$ in a set of representatives
of $M(F)\backslash Y_\eta/I_\eta$ and $X\in\Xi[y]$, a set of representatives
of the $M_{y\eta y^{-1}}(F)$-conjugacy classes in the stable class at
$M_{y\eta y^{-1}}$ corresponding to that of $\bar Y$, citing [9] §§3.8 and
5.9. On p. 153, for $y$ with $y\eta y^{-1}$ in the hyperspecial twisted
subgroup, W4 multiplies $y$ on the right by an element of $M_\eta$ so that
$\bar\psi[y]$ is defined over $F$. The statement treats this case: the
corrected transporter is $t(y)\,d(y)$, and the rational isomorphism `q y`
plays the role of the rational identification of $M_\eta$ with
$M_{y\eta y^{-1}}$ given by conjugation by the corrected transporter. The
later comparison of $\Xi[y]$ with representatives taken in a standard Levi
of $M_{y\eta y^{-1}}$ (W4 p. 153, claim (3)) is not part of the statement.
Here the rational
isomorphism of the centralizers, the automorphism `c y` and the correction
`d y` are inputs; with them, the diagram at $M_{y\eta y^{-1}}$ is the moved
diagram and the torus transport is that of the shift datum.

The hypotheses on the representatives `t`, on the closed subgroup `u`, on the
isomorphisms `q y` and the automorphisms `c y`, and on the diagrams are
inputs: the statement does not construct the centralizers, their rational
identifications or the representatives of $M(F)\backslash Y_\eta/I_\eta$. The
$\Gamma$-stability of $N\cdot Z_0$ expresses that the geometric class of
$\exp(Z_0)\eta$ is defined over $F$.
