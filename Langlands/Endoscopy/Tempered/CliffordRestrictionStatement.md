# Restriction and averaging at index two

AGIKMS, *Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, Remark 1.6.2 (1) and (3), pp. 22–23, relates
the packet for the full even orthogonal group to the packet of orbits for
the special orthogonal group. Remark D.2.2, p. 182, uses connected tests
and takes the normalizer element with respect to the connected group.
`CliffordRestrictionStatement` gives two representation-theoretic calculations
for that comparison, allowing different universes for the representation
spaces of the two groups.

Let $G$ be a Hausdorff totally disconnected topological group, $H$ a locally
compact subgroup with Borel Haar measure $\nu$, and
$G=H\sqcup\epsilon H$ with $\epsilon^2=1$. Let $c$ be the continuous group
automorphism of $H$ given by $h\epsilon=\epsilon c(h)$ and assume it preserves
$\nu$. For any Schwartz–Bruhat test $f$ on $H$, `outerAverage` is

$$f^+=\tfrac12(f+f\circ c^{-1}).$$

Here $c^{-1}=c$. Write $\Theta_{\sigma,S}$ for the trace distribution of an
admissible $H$-representation $\sigma$ with endomorphism $S$ of its space,
and $\Theta_\sigma$ for the ordinary character. All the traces below use
$\nu$ on $H$.

* Let $\rho$ be a representation of $G$ whose restriction is admissible.
  For an $H$-intertwiner $j:\sigma\to\rho|_H$, `ConjugatePieces` means that
  $(x,y)\mapsto jx+\rho(\epsilon)jy$ is bijective. If $T$ commutes with
  $\rho(\epsilon)$ and $Tj=jS$, then
  $\Theta_{\rho|_H,T}(f)=2\Theta_{\sigma,S}(f^+)$.
  This also applies to reducible representations, as needed for the
  induction from a parabolic contained in $H$.
* Suppose $\sigma$ is irreducible. Take any nonempty finite family of
  pairwise inequivalent irreducible representations $\pi_a$ of $G$ with
  admissible restrictions, each admitting a nonzero $H$-map from $\sigma$.
  Assume closure under the sign twist. This is expressed by requiring, for
  each $a$, an $H$-equivalence to some $\pi_b|_H$ that anticommutes with the
  two actions of $\epsilon$. Then

  $$\sum_a\Theta_{\pi_a|_H}(f)=2\Theta_\sigma(f^+).$$

For a tempered packet without repetitions, the second formula computes
one fibre of `Generic.RestrictsAt` in the outer-orbit convention. The
connected label is represented by $\sigma$. In using either formula with
the ambient trace, one takes $H$ open and $\nu$ the restriction of the
ambient Haar measure, as in `CosetRestrictionStatement` with representative
$1$. The factor $2$ cancels the ambient index in each of these calculations.
The formula does not construct a packet or a compatible intertwining
operator. It excludes the trivial ambient group, which has index one.
