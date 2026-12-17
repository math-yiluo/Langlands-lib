# Changing representatives with a common centralizer measure

`Langlands.Endoscopy.StableOrbit.orbitalTransport` proves
[`OrbitalTransportStatement`](Normalization.md). In Ngô,
[*Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7),
§1.7, p. 16, one Haar measure on \(J_a(F_v)\) supplies the measures on
the centralizers in Definition 1.7.1. The theorem assumes two families
normalized by the same data. It derives the transport of their quotient
measures for a general left action.

Fix a rational class \(c\). Write \(F=G^\Gamma\) for the rational group,
\(g\cdot x\) and \(k\cdot x\) for the two representatives, and \(H,J\) for
their respective stabilizers in \(F\). Equality of the rational classes gives
\(r\in F\) such that \(r\cdot(g\cdot x)=k\cdot x\). Thus
\(z=k^{-1}rg\) belongs to the geometric stabilizer \(G_x\).
The centrality hypothesis makes \(\iota(a)\) commute with \(z\) for every
\(a\in T\). Substituting \(rg=kz\) gives
\[
r(g\iota(a)g^{-1})r^{-1}=k\iota(a)k^{-1}.
\]

Let \(e_g:T\to H\) and \(e_k:T\to J\) be the topological group isomorphisms
in `IsNormalized`. Since \(e_g\) is onto, the displayed identity says that
\(e=e_k\circ e_g^{-1}\) acts on all of \(H\) by conjugation by \(r\).
The identity \(e\circ e_g=e_k\) gives
\(e_*((e_g)_*dt)=(e_k)_*dt\) by `Measure.map_map`. Both subgroup measures
inherit right invariance by `isMulRightInvariant_map`.

Now apply [`Langlands.QuotientIntegration.conjugateMeasure`](../../Analysis/Local/QuotientConjugateProof.md)
using closedness of \(J\) and compatibility of the first quotient measure.
The second measure is compatible with \(dg\) and \((e_k)_*dt\), so the
homeomorphism \(Hu\mapsto Jru\) carries the first measure to the second.
With the given Borel structures it yields the measurable equivalence in
[`IsTransported`](Orbital.md) for \(c\).
