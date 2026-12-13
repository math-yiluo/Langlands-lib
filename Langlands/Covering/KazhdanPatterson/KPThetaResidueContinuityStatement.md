# Continuity of exceptional residues on smooth sections

`KPThetaResidueContinuityStatement` isolates the continuity conclusion of
`KPExceptionalResidueStatement` in the setting of
`KPThetaSemilocalWhittakerRankOneStatement`. It is stated here without proof.
For the Hilbert-symbol cover of $\mathrm{GL}_{r+1}(\mathbb A_K)$ with its
rational lift and injective coefficient character, take an exceptional
character with Eisenstein exponent, root power Hecke characters and their
completed $L$-functions. Suppose the Eisenstein family agrees with the series
in the dominant chamber and is scalar meromorphic on a common domain for
all smooth inducing sections. If $\theta$ is an exceptional residue in the
sense of `IsKPExceptionalResidue`, then $g\mapsto\theta(f)(g)$ is continuous
in the adelic topology for every such section $f$.

The local predicate `KPThetaResidueContinuityProperties` uses a supplied
rational lift and coefficient character. The outer statement specializes
the lift and includes injectivity as in the semilocal problem. No existence
of a residue is asserted. Continuity on the full group allows the order of
compact averaging and Whittaker integration to be exchanged on a relatively
compact fundamental domain. Continuity only along individual compact orbits,
as in `KPExceptionalResidueCompactAverage`, does not by itself justify that
exchange.
