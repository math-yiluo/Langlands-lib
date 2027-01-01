# The full fixed datum occurs at exactly one index

`Langlands.Stabilization.Descent.particularInclusion` proves
`ParticularInclusionStatement` for the specified system, input index $i$,
set of places $V$ and global datum $D$. The four theorem hypotheses are
`ParticularTargetStatement`, `MatrixRootsStatement`, `NormGaloisStatement`
and `DiagramApproximationStatement`. The proof keeps the given family and
uses the assumed equality of relevance predicates only at $i$.

## A diagram on the induced space

Write $X=(S.\mathrm{input}\ i).X$. For the global source chart, apply
`ParticularTargetStatement` using readiness, density of the Weil projection
and `FixedExtension`. The same argument applies at each place $v$. Indeed,
localization preserves the endoscopic element and the twist. Membership of
$(g,w)$ in the localized extension means membership of $(g,\mathrm{loc}_v(w))$
in the global extension, and the ambient group pulls back by the same map.
Thus the equation defining the full fixed extension still holds.

In either field, write $N$ for the resulting norm chart, $a,b$ for its
torus inclusions and $\xi$ for its torus map. Strictness carries every pair
$(a(t),b(\xi(t)))$ to another such pair under Galois conjugation. This gives
`GaloisSquare` with all three conjugators equal to $1$, since the pinning
admits correction by $1$ and identity conjugation fixes the chart origin.
Applying strictness also to $\sigma^{-1}$ gives the reverse implication for
membership in the graph. Hence `GraphDescends N 1 1` holds.

In `realize`, the second part of `MatrixRootsStatement` applies to the
actual matrix norm because the target representation has range equal to
the endoscopic dual. Its root lattice condition and the Galois squares
supply the hypotheses for the existence part of `NormGaloisStatement`.
This gives a restriction to the centres and a space $U$ induced by that
restriction, together with a criterion for the existence of the rational
twisted space structure on `U.Fixed`.

Let $e$ be the marked pinned origin extending the rational point $p$ of
the source chart. In `marked`, coefficient conjugation fixes $e$ because
it extends $p$. The `ActsOnCentre` clause of `U.IsInduced`, applied with
correction $1$, then fixes its class $[e]$ in the twisted centre. The
induced descent formula on pairs shows that
$$
  \delta=U.\mathrm{pair}(1,[e])
$$
is fixed. With origin $e$, torus coordinate $1$ and both conjugators $1$,
the two simultaneous equations give $p$ and $\delta$ since the torus
homomorphisms preserve $1$. Combining these equations with graph descent
gives `Diagram N U δ p`. Nonemptiness of `U.Fixed` now also yields a
rational twisted space structure $R$ with `U.Restricts R`.

## Global and local relevance

Globally the fixed point suffices. At each completion $F_v$, `local_order`
transports the inner power supplied by `X.outerOrder`. It uses the embedding
of algebraic closures in the given localization. As in `EndoscopicClassesProof`,
base change commutes with iteration, and pulling back an inner automorphism
pulls back its conjugating point. The comparison of successive pullbacks with
the pullback by the composite intertwines the endomorphisms, so transports
innerness in both directions. The two paths from the local geometric point
to $\operatorname{Spec} F$ agree. Thus the same positive power of the local
twist is geometrically inner.

`completion_norm` supplies the nontrivial norm on the given field at each
infinite or finite place. Use the left chart of $R$ based at $\delta$.
Its value at $1$ is $\delta$, so `DiagramApproximationStatement` puts
$(1,p)$ in the closure of
$$
  \{(h,g)\in H(F_v)\times G(F_v)\mid
        (R.\mathrm{chart}(\delta)(h),g)\in \mathrm{SpaceNorm.D}(N,U)\}.
$$
A set with nonempty closure is nonempty. Taking any member gives a rational
matching pair with strongly regular source. This proves `Relevant N U`
without requiring $p$ to be strongly regular. These witnesses may vary
independently with $v$.

## Inclusion and the representative

An element $g$ of the identity component in `IsElliptic` belongs to the
endoscopic dual, hence also the ambient dual. Its image $(g,1)$ commutes
with the whole extension. Testing against $(x,1)$ for every $x$ in the
endoscopic dual and projecting to the matrix coordinate gives $gx=xg$.
By `Rigid`, $g=1$, which belongs to the ambient centre.

For inertia at any finite place outside $V$, `Normalized` supplies the
ambient element with first coordinate $1$. This coordinate commutes with
the twist, so `FixedExtension` gives the required membership after
localization. Finally `QuasiSplitInner` would give geometric innerness,
which `descentOuter` excludes under `X.Particular`. This discharges the
last implication in `Included`.

By `Family.exhaustive` there is an index $j$ with datum equivalent to $D$.
For any second such index $k$, compose its equivalence to $D$ with the
inverse of the first. `Family.distinct` gives $k=j$. The uniqueness concerns
the index of a global equivalence class. It leaves the choice of equivalence
and the choices of local matches unrestricted.

## Source correspondence

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue* (2016).

* Volume 1, I.1.7–10, pp. 11–14, gives the contracted product, the regular
  matching set and the diagram criterion. The proof uses the direction from
  a diagram to the closure in I.1.10, lemma (ii). III.6.2, pp. 381–382,
  describes the maximal datum and the diagram from the marked origin.
  `moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256
  `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.
* Volume 2, VI.3.1, pp. 644–645, separates the global point and local
  relevance conditions and specifies the inertia test. VII.9.6–7,
  pp. 930–931, places the maximal datum in the exceptional comparison.
  The implication here handles inclusion for the given $V$ and the index
  of that datum, leaving the other uniqueness assertions of VII.9.7 separate.
  `moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
  `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.
