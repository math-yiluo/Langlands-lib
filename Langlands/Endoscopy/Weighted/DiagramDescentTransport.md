# Rational classes of a diagram's toral class, transported into the Levi

`Langlands.Endoscopy.Weighted.DiagramDescentTransportStatement` describes the
rational Lie vectors that parametrize the matching locus at one element
$y\in Y_\eta$ in W4 §5.4, p. 152 (Waldspurger, *À propos du lemme fondamental
pondéré tordu*), in terms of the diagrams of §§5.2–5.3. It combines two
statements of the Library:

- `DiagramToralTransportStatement`
  (`Langlands.Endoscopy.Weighted.DiagramToralTransport`): a diagram `g` with a
  torus map `i` into the Levi $M$ and toral coordinates $x$ determines one
  geometric Lie vector $Z_0$ of $M$, and for every diagram `n` related to `g`
  by a torus transport (`IsDiagramTorusTransport g n i f e N y`) the stable
  toral class of `n` at the transported coordinates is the set of rational
  points of a geometric class whose image in $\mathrm{Lie}(M)$ lies in
  $y\cdot(N\cdot Z_0)$;
- `DescentLeviTransportStatement`
  (`Langlands.Endoscopy.Weighted.DescentLeviTransport`): the differential of
  a closed subgroup $f:H\to M$ with $H(\bar F)=yNy^{-1}$ maps such a set of
  rational points bijectively onto `transportedClass (N · Z₀) y`, compatibly
  with the rational conjugation actions and with sets of representatives.

The composite has hypotheses only about the diagrams, the closed subgroup and
the representatives; the auxiliary set of geometric Lie vectors of
`DescentLeviTransportStatement` no longer appears. The file states the result
and does not prove it.

## Setting

$F$ is a field of characteristic zero and $K$ an algebraic closure of $F$
(`IsAlgClosure F K`). $M$ is an affine group scheme of finite type over $F$
(`IsAffineHom M.X.hom`, `LocallyOfFiniteType M.X.hom`).

- `g n : DiagramPinned F K` are vertices of diagrams
  (`Langlands.Endoscopy.Weighted.DiagramLieParameter`): a group scheme of
  finite type over $F$ with a pinning over $K$. Its cocharacter lattice is
  `g.datum.Y`.
- `i : g.pin.toSplitPinning.torus.toGrp ⟶ baseChanged F K M` is a map of the
  split torus of `g` into $M_K$, and `x : K ⊗[ℤ] g.datum.Y` are toral
  coordinates. `diagramTorusImages g i (diagramToralPoint g.datum K x)` is the
  set of images in $\mathrm{Lie}(M)(K)$ of the toral tangent vectors with
  character values given by $x$.
- `f : n.group ⟶ M` is a homomorphism, `e : g.datum.Y ≃ₗ[ℤ] n.datum.Y` an
  isomorphism of cocharacter lattices, `N` a subgroup of $M(K)$ (the group
  `GeometricLie.Points K M`) and `y ∈ M(K)`.
- The transported toral class is
  `V = stableToralClass n.pin X` with
  `X = diagramToralPoint n.datum K (e.toLinearMap.baseChange K x)`: the
  rational Lie vectors of `n.group` that are geometrically conjugate to a
  toral vector with character values $X$. It may be empty.
- `leviLieTransport K f` is the differential of $f$ on rational Lie vectors,
  followed by extension of scalars to $K$; $j=$ `GaloisPoint.extend F K M`
  is the extension of rational points; `rationalConjugate j N y` is the group
  of rational points of $yNy^{-1}$; `transportedClass (K ≃ₐ[F] K) O y` is the
  set of Galois-fixed $Z\in\mathrm{Lie}(M)(K)$ with $y^{-1}\cdot Z\in O$.
  These are defined in `Langlands.Endoscopy.Weighted.DescentLeviTransport`
  and `Langlands.Endoscopy.Weighted.DescentParametrization`.

## Hypotheses

1. $Z_0$ lies in `diagramTorusImages g i (diagramToralPoint g.datum K x)`.
2. `IsDiagramTorusTransport g n i f e N y`: there is an isomorphism $d$ of
   the split torus of `g` onto that of `n` that induces `e` on
   cocharacters, and some $a\in N$ such that $d$ followed by the inclusion of
   the torus of `n` and by $f_K$ equals `i` followed by the inner
   automorphism of $M_K$ given by $ya$.
3. `IsClosedSubgroup f`.
4. The image of $n(K)$ in $M(K)$ under $f$ is $yNy^{-1}$.
5. $S\subseteq V$, every element of $V$ is $n(F)$-conjugate to an element of
   $S$, and two $n(F)$-conjugate elements of $S$ are equal.

## Conclusion

With $C=$ `transportedClass (K ≃ₐ[F] K) {Z | ∃ a ∈ N, a • Z₀ = Z} y` and
$T$ the image of $S$ under `leviLieTransport K f`:

1. `leviLieTransport K f` is a bijection from $V$ onto $C$;
2. for $r\in n(F)$ and every rational $Y$, the transport of
   $\mathrm{Ad}(r)Y$ is $j(f(r))$ applied to the transport of $Y$;
3. `rationalConjugate j N y` is the image under $j$ of $f(n(F))$;
4. $T\subseteq C$, every element of $C$ is conjugate under
   `rationalConjugate j N y` to an element of $T$, and two elements of $T$
   conjugate under that group are equal.

In W4 §5.4 the set $S$ plays the role of $\Xi[y]$. Its image $T$ has the
properties that `DescentStableClassStatement`
(`Langlands.Endoscopy.Weighted.DescentStableClass`) requires of its set of
representatives at $y$, with $\Gamma=$ `K ≃ₐ[F] K`.

## Source

W4 §5.4, p. 152 defines, for $y\in Y_\eta$, the set $\Xi[y]$ of
representatives of the $M_{y\eta y^{-1}}(F)$-conjugacy classes in the rational
points of $y\cdot\mathcal O$, where $\mathcal O$ is the class obtained from
the Lie parameter of the diagram of §§5.2–5.3. In the application `n` is the
diagram vertex at the connected centralizer $M_{y\eta y^{-1}}$, $f$ its
inclusion in $M$ and $N=M_\eta(K)$. The statement is the composite of the two
statements listed above: the first supplies the geometric class and its
relation to $Z_0$, the second the Galois descent along $f$.
