# Countable dimension of the induced representations of a local packet table

`Langlands.Endoscopy.CoTempered.LocalInductionCountableDimensionStatement` states the
following. Let `R : D.Operators` be the analytic data of a local packet table `B`
(`Langlands.Endoscopy.Classification.PacketTable.Transfers.Operators` in
`Langlands.Endoscopy.Classification.LocalIntertwining`), `x` a key, `p` a presentation of
`x` and `c` a class. If the topology of the group `(B.group x).X` is first countable,
then the space of the normalized parabolic induction `R.ind p c` has at most countable
dimension over $\mathbb C$. The file states this result and does not prove it.

## The space

`R.ind p c` is `(R.model p).ind (R.linear.inducing p c)`, the normalized smooth induction
`Langlands.Induction.normalizedSmoothInduced` from the parabolic subgroup
`(R.model p).P` of the representation `R.linear.inducing p c` of the Levi group,
inflated along `(R.model p).project` and twisted by the normalizing character
`(R.model p).half`. Its space is the type
`Langlands.Induction.SmoothFunctions (R.model p).P σ` of smooth covariant functions, with
$\sigma$ the twisted inflated representation; the statement bounds `Module.rank ℂ` of
exactly this type.

## Hypotheses

The group `(B.group x).X` of a local group
(`Langlands.Endoscopy.Classification.LocalGroup`) is a Hausdorff, locally compact,
totally disconnected topological group; the only added hypothesis is the instance
`[FirstCountableTopology (B.group x).X]`, which holds for the rational points of a
reductive group over a non-archimedean local field. No hypothesis is made on the Levi
representation: the field `R.adm p c` of the packet table makes `R.ind p c` admissible.

## Mathematical content

The statement is the instance of
`Langlands.AdmissibleCountableDimensionStatement`
(`Langlands.Representation.Smooth.AdmissibleCountableDimensionStatement`) for the
admissible representation `R.ind p c`. Countable dimension is the hypothesis of Schur's
lemma in the form `Langlands.countableDimensionalSchur`, which the comparison of
normalized intertwining operators under Aubert duality in Atobe, Gan, Ichino, Kaletha,
Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, Proposition B.3.2 and Corollary B.3.3 (printed
pp. 159–161), uses on these inductions. The restriction of `R.ind p c` to a subgroup,
such as the identity component of an even orthogonal group, has the same space, so the
bound applies to it as well.
