# An affine bundle associated to an fppf torsor

Let \(P\) be an fppf torsor under \(H\) over \(S\) with left action,
and let \(R\) be an \(S\)-scheme with a left \(H\)-action.
`FppfTorsor.Associated.sections P R` sends a test \(T\) over \(S\)
to equivariant families from \(P\) to \(R\) parametrized by \(T\).
The construction generalizes the families of
`Langlands.GroupScheme.TorsorTwistProof` to a target with an action.
It supplies the associated scheme used to test the extension of a
section in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Proposition 3.2.1, p. 40.

A point \(p\) of \(P\) over a test identifies such a family with its
value at \(p\). The inverse carries a value \(r\) to the rule
\(hp\mapsto hr\), with \(h\) determined by the torsor law.
The sheaf proof glues each value using subcanonicity of the fppf
topology and checks naturality and equivariance by uniqueness.

`Associated.affine` assumes \(S\) affine and \(H\) and \(R\) affine
over \(S\). After base change to \(P\) the tautological point gives
`localModel`, a representation by the pullback of \(R\). Descent
of quasi-affine representability gives a representing scheme on \(S\).
Its pullback to \(P\) is isomorphic to the local model by uniqueness
of representing objects. Affineness of the structure morphism then
descends along the fppf cover \(P\to S\), so the total space is affine.
