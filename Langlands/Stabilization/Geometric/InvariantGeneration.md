# Invariant generation on one stable semisimple part

Arthur, *A stable trace formula I. General expansions*, §1, pp. 22–23,
§2, pp. 30–32, writes the ordinary expansion (2.8) one coordinate at a
time. For induction of distributions as in §7 one needs a simultaneous
identity inside the subspace of the test dual belonging to one part $p$.
`InvariantGenerationStatement` makes this passage in two steps.

At a single $S$ suppose the restrictions satisfy `RestrictionLaws`, the
ordinary domain $\Gamma(G,V,\zeta)$ has only finitely many indices in
$p$, and the enlarged data have `EllipticInputs` for the group and its
proper Levis. Then the rows of the full group in $p$ and the projected
weighted vectors for each proper Levi have finite support. The sum
`block` lies in the span of the projected ordinary generators. Its
$j$-coordinate equals `fullRow` plus `properRow` at $\langle p,j\rangle$.
This conclusion is independent of the validity of (2.8) at that $S$.

Now assume the finiteness on every part, the elliptic inputs for all
sufficiently large $S$, and `InvariantFormula`. Then $a^G$ is supported
on $\Gamma(G,V,\zeta)$, the invariant distribution on each part lies in
the indicated span, and for each $p$ it equals `block` for all sufficiently
large $S\supseteq V$. The threshold may depend on $p$. The local finiteness
hypothesis concerns only the ordinary domain inside the orbital basis
(§1, p. 23). No finiteness of the ambient space of distributions with
derivatives is required. This is a consequence of the ordinary expansion
and local and elliptic inputs alone, without a smaller-group comparison.
