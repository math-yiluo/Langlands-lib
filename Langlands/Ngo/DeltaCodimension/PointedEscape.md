# Escape of bad indices on the pointed Hitchin base

In §7.8.2, printed p. 133 of *Le lemme fondamental pour les algèbres de
Lie*, Ngô observes that the least bad index, when it exists, tends to
infinity with the degree of the twisting line bundle. The input is
Proposition 5.7.2, printed pp. 103–104. `PointedEscapeStatement` states
the bound simultaneously for all indices up to a prescribed natural
number \(b\). It applies to every open of the pointed base.

Fix a smooth proper geometrically connected curve \(X\) over a finite
field \(k\), a split pinning \(p\) in good characteristic and an
identification \(i\) of its root datum with \(P\). The finite group
\(\Theta\) acts on \(P\) preserving the transported base. The toral
twist \(B\) uses the right torsor \(\rho\) on \(X\). The dilation \(E\)
and twisted Weyl group \(H\) determine the line twists and the Weyl
action in local frames. The universal frame \(s\) on the finite étale
scheme \(R\) represents \(\rho\). The deck sections \(F\) use the
inverse in the right torsor action and the Weyl coordinates specified
by the chart of \(H\) at \(s\).

For each \(b\) there is a single \(N\) such that the following holds for
every line bundle \(D\) with a square root and \(\deg D>N\). Let \(A\)
be a locally finite type representative of sections of the twisted
Chevalley bundle with representing isomorphism \(e\). The action
\(\sigma\) on the twisted toral bundle preserves the twisted cover
\(\pi\) and agrees with the Weyl action of \(H\) in every line frame.
Let \(U\) be the open where the universal parameter is generically
regular semisimple. Write \(\Delta\) for `Hitchin.cameralDelta` on \(U\),
the normalization defect with the deck action on the character
lattice. At a scheme point this is evaluated over an algebraic closure
of the residue field by `deltaAtPoint`.

Choose a mark \(x : A\to X\) over \(k\) and any open \(V\) in the
pointed base over the locus regular semisimple at \(x\). Let
\(q : V\to U\) forget the lift. For \(S_d=q^{-1}\{\Delta=d\}\) the
assertion is

\[
  (\forall d\le b,\quad d\le\operatorname{codim}_V S_d)
  \quad\land\quad
  (\forall d,\quad\operatorname{codim}_V S_d<d\ \Longrightarrow\ b<d).
\]

Here `schemeCodim` is the infimum of the coheights of the points,
with value infinity for the empty set. Taking \(V\) to be
`Hitchin.pointedAnisotropicOpen` for the anisotropic open gives the
case used in §7.8.2. The implication applies to any bad index, so it
also covers the least one whenever such an index exists.

The simultaneous form comes from taking the maximum of the thresholds
of Proposition 5.7.2 for \(0\le d\le b\). The twisted cover is flat
in line frames. Its pullback at the mark, followed by restriction to
opens, gives a flat morphism \(q\), so taking the preimage preserves
the lower bound on codimension. The threshold may depend on \(b\).
