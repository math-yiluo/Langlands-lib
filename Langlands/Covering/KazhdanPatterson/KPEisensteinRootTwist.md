# Unramified twists on adelic power coroots

The Borel twist of Kazhdan–Patterson, *Metaplectic forms* (1984), §II.1,
multiplies an inducing character by the product of the idelic norms
of its diagonal coordinates to the corresponding complex powers.
With the local topological group structures, almost-everywhere open
lifted levels and local-homeomorphism projections, continuity follows
by recovering each coordinate and its inverse from matrix entries of
the adelic projection. For a splitting over the rational embedding,
the product formula makes the twist trivial on the split rational
torus. Its value on the central coefficient group is one because the
diagonal projection is the identity matrix there.

The projection of the power coroot at an idele \(a\) has entries
\(a^n\) and \(a^{-n}\) in positions \(i\) and \(j\), with all other
entries equal to \(1\). The two logarithmic height terms therefore
give the multiplier \(|a|^{n(\nu_i-\nu_j)}\), expressed in Lean by
`HeckeCharacter.normPower` on the class of \(a\). Evaluating every
idele class on a representative gives the corresponding equality
of Hecke characters for the number-field Hilbert-symbol cover.
