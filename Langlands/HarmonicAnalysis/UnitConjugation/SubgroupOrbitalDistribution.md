# Restricting orbital distributions to a subgroup orbit

The module `Langlands.HarmonicAnalysis.UnitConjugation.SubgroupOrbitalDistribution` constructs
orbital distributions for an open normal subgroup of the unit group. It uses the full orbital
integral of Harish-Chandra, *Admissible invariant distributions on reductive p-adic groups*,
§4, printed pp. 30–31, in the form `orbitalDistribution`. The restriction to a subgroup is
derived by decomposing its quotient domain into orbits for right multiplication.

## The orbit of the identity coset

For subgroups \(H,\Gamma\) of a group \(G\), `subgroupOrbitCell H Γ` is the image of
\(\Gamma\) under \(G \to H\backslash G\). The representative \(g\) belongs to its
preimage exactly when \(g=h\gamma\) with \(h\in H\) and \(\gamma\in\Gamma\).
If \(\Gamma\) is normal, this preimage is \(H\vee\Gamma=H\Gamma\). When
\(\Gamma\) is also open in the topological group \(G\), the subgroup \(H\vee\Gamma\)
is open and closed. The quotient topology then makes the cell open and closed.
Right translation by any \(\gamma\in\Gamma\) preserves the cell, so a measure
invariant under those translations stays invariant after restriction to the cell.

## The subgroup orbital distribution

Take \(G=A^\times\) and \(H=C_G(X)\) for \(X\in A\). Given a measure \(\nu\) on
\(H\backslash G\) for which all the full orbital integrals of \(X\) converge
absolutely, `subgroupOrbitalDistribution X Γ ν hν` sends a test function \(f\) to
\[
  \int_{\operatorname{image}(\Gamma\to H\backslash G)}
     f(g^{-1}Xg)\,d\nu(Hg).
\]
Integrability passes to the restricted measure. Every coset in the domain has a
representative in \(\Gamma\), so the distribution annihilates tests vanishing on
the closure of the \(\Gamma\)-orbit of \(X\). If \(\Gamma\) is open and normal and
\(\nu\) is right \(\Gamma\)-invariant, the distribution is invariant under conjugation
by \(\Gamma\). Pullback of a test by conjugation turns into right translation on
the quotient, which preserves the restricted measure. In particular these
conclusions apply to a compatible full quotient measure with absolute convergence.
If \(C_G(X)\vee\Gamma=G\) and \(\Gamma\) is normal, the cell is the whole
quotient and the two distributions coincide.
