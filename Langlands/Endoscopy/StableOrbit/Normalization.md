# Common normalization in a stable orbit

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.7, p. 16, transports a single Haar measure on \(J_a(F_v)\) to the centralizers of the representatives used in Definition 1.7.1. `Langlands.Endoscopy.StableOrbit.IsNormalized` describes the corresponding condition on `OrbitalFamily` for a left action.

Write \(F=G^\Gamma\) for the rational group, \(x\) for the base point and \(I=G_x\) for its geometric stabilizer. Take a topological group \(T\) with a map \(\iota:T\to I\), an ambient measure \(dg\) on \(F\) and a right invariant measure \(dt\) on \(T\). In the intended application \(T=J_a(F_v)\) and \(\iota\) uses the identification at the base point.

For every chosen geometric transporter \(g\), the rational stabilizer \(H_g=F_{g\cdot x}\) must be closed, the left quotient must carry its Borel measurable space, and there must be a topological group isomorphism
\[
e_g:T\longrightarrow H_g,\qquad e_g(a)=g\,\iota(a)\,g^{-1}.
\]
The family's quotient measure must be compatible with \(dg\) and \((e_g)_*dt\). These are inputs, including the topology on the rational groups.

`OrbitalTransportStatement` assumes \(F\) locally compact, \(dg\) left invariant, \(dt\) also Haar, and \(\iota(T)\) central in \(I\). The centrality holds in particular for a commutative geometric stabilizer. It concludes `IsTransported` for any two such families using the same data. Indeed, if \(r\in F\) takes \(g\cdot x\) to \(g'\cdot x\), then \(g'^{-1}rg\) belongs to \(I\). Centrality makes conjugation by \(r\) intertwine \(e_g\) and \(e_{g'}\). This is the measure condition needed to apply `OrbitalIndependenceStatement` to the stable and weighted sums.
